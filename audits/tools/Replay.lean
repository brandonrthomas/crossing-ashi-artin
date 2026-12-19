import Lean
open Lean

/-! Kernel replay of a built library, with a dump of its constant graph.

  1. Read every `.olean` part (exported, server, private) of each listed module directly.
  2. Import only the external (unlisted) imports of those modules as the base environment.
  3. `Kernel.Environment.replay` every constant of the listed modules into that base, so that
     the kernel re-checks each declaration.
  4. Check that every safe constant is present in the replayed environment with the same type.
  5. Dump the constants reachable from the listed modules, with the edges that
     `Lean.CollectAxioms` follows, for an external axiom-closure computation.

  Usage: lean --run Replay.lean <modules.txt> <outPrefix> <buildRoot>
    modules.txt  one module name per line (all submodules and the root module)
    outPrefix    prefix of the three output files (.summary.txt, .inventory.tsv, .graph.tsv)
    buildRoot    directory in which every listed module's `.olean` must be found; a module
                 that the search path resolves elsewhere stops the run, so that no other
                 build of the same modules can be replayed by mistake

  Graph line: name, kind, unsafe, partial, T (listed module) or -, edges joined by U+001F.
-/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Edges exactly as `Lean.CollectAxioms.collect` traverses them. -/
def edgesOf (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _ => #[]
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- Installation directory of the `lean` that runs this file (`<dir>/bin/lean`), so that the
core library always belongs to the running Lean, whatever `lean` is first on `PATH`. -/
def runningSysroot : IO System.FilePath := do
  match (← IO.appPath).parent.bind (·.parent) with
  | some d => return d
  | none => throw (IO.userError "cannot locate the Lean installation")

unsafe def main (args : List String) : IO UInt32 := do
  let [modFile, outPrefix, buildRoot] := args
    | do IO.eprintln "usage: lean --run Replay.lean <modules.txt> <outPrefix> <buildRoot>"; return 2
  initSearchPath (← runningSysroot)
  let rootPrefix := (← IO.FS.realPath buildRoot).toString ++ System.FilePath.pathSeparator.toString
  let mods := (← IO.FS.lines modFile).filter (· ≠ "") |>.map String.toName
  let isTarget (m : Name) : Bool := mods.contains m
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut constMod : Std.HashMap Name Name := {}
  let mut extImports : Array Import := #[]
  let mut dupes : Array Name := #[]
  let out ← IO.FS.Handle.mk (outPrefix ++ ".summary.txt") .write
  for m in mods do
    let mFile ← findOLean m
    unless (← IO.FS.realPath mFile).toString.startsWith rootPrefix do
      IO.eprintln s!"FATAL {m} resolved outside the build root: {mFile}"; return 98
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if ← sFile.pathExists then fnames := fnames.push sFile
    if ← pFile.pathExists then fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    let some (md0, _) := parts[0]? | do IO.eprintln s!"FATAL no parts for {m}"; return 97
    let some (mdP, _) := parts.back? | do IO.eprintln s!"FATAL no parts for {m}"; return 97
    out.putStrLn s!"MODULE {m} parts={parts.size} isModule={md0.isModule} consts(last part)={mdP.constNames.size} consts(exported)={md0.constNames.size}"
    for imp in md0.imports do
      if !isTarget imp.module && !(extImports.any (·.module == imp.module)) then
        extImports := extImports.push { module := imp.module }
    for n in mdP.constNames, ci in mdP.constants do
      if newConsts.contains n then dupes := dupes.push n
      newConsts := newConsts.insert n ci
      constMod := constMod.insert n m
  out.putStrLn s!"EXTERNAL_IMPORTS {extImports.map (·.module)}"
  out.putStrLn s!"TARGET_CONSTANTS {newConsts.size} DUPLICATES {dupes.size} {dupes.toList}"
  -- base environment: only the external imports, at private level so that everything is loaded
  let env ← importModules extImports {} (level := .private)
  let kenv := env.toKernelEnv
  let mut clashes : Array Name := #[]
  for (n, _) in newConsts do
    if (kenv.find? n).isSome then clashes := clashes.push n
  out.putStrLn s!"CLASHES_WITH_BASE {clashes.size} {clashes.toList.take 20}"
  let mut nUnsafe := 0; let mut nPartial := 0; let mut nSafe := 0
  let inv ← IO.FS.Handle.mk (outPrefix ++ ".inventory.tsv") .write
  for (n, ci) in newConsts do
    if ci.isUnsafe then nUnsafe := nUnsafe + 1
    if ci.isPartial then nPartial := nPartial + 1
    if !ci.isUnsafe && !ci.isPartial then nSafe := nSafe + 1
    inv.putStrLn s!"{n}\t{kindOf ci}\t{ci.isUnsafe}\t{ci.isPartial}\t{constMod[n]!}"
  inv.flush
  out.putStrLn s!"SAFE {nSafe} UNSAFE {nUnsafe} PARTIAL {nPartial}"
  out.flush
  let t0 ← IO.monoMsNow
  let kenv' ← try
      kenv.replay newConsts
    catch e =>
      out.putStrLn s!"REPLAY_FAIL {e}"; out.flush
      IO.eprintln s!"REPLAY_FAIL {e}"
      return 1
  let t1 ← IO.monoMsNow
  out.putStrLn s!"REPLAY_OK ms={t1 - t0}"
  let mut missing : Array Name := #[]; let mut mismatched : Array Name := #[]
  for (n, ci) in newConsts do
    if !ci.isUnsafe && !ci.isPartial then
      match kenv'.find? n with
      | none => missing := missing.push n
      | some ci' =>
        if ci'.type != ci.type || ci'.levelParams != ci.levelParams then mismatched := mismatched.push n
  out.putStrLn s!"POST_REPLAY missing={missing.size} {missing.toList.take 10} type_mismatch={mismatched.size} {mismatched.toList.take 10}"
  out.flush
  let lookup (n : Name) : Option ConstantInfo :=
    match newConsts[n]? with
    | some ci => some ci
    | none => kenv'.find? n
  let g ← IO.FS.Handle.mk (outPrefix ++ ".graph.tsv") .write
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[]
  for (n, _) in newConsts do stack := stack.push n
  let mut nNodes := 0; let mut nMissingRef := 0
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    match lookup n with
    | none =>
      nMissingRef := nMissingRef + 1
      g.putStrLn s!"{n}\tMISSING\tfalse\tfalse\t-\t"
    | some ci =>
      let es := edgesOf ci
      let tgt := if newConsts.contains n then "T" else "-"
      g.putStrLn s!"{n}\t{kindOf ci}\t{ci.isUnsafe}\t{ci.isPartial}\t{tgt}\t{"\x1f".intercalate (es.toList.map toString)}"
      nNodes := nNodes + 1
      for e in es do
        if !seen.contains e then stack := stack.push e
  g.flush
  out.putStrLn s!"GRAPH nodes={nNodes} missing_refs={nMissingRef}"
  out.putStrLn "DONE"
  out.flush
  return 0
