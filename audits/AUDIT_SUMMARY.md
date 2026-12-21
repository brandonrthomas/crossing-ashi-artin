# Release Audit Summary (`crossing-ashi-artin`)

This file records the fresh, isolated Lean 4.37 build and kernel-replay verification performed on this exact 99-module public checkout (Stages 1–3g, the 35 Tier-1 modules and the eight Tier-1 positivity modules), the comparison of its 91 earlier modules with the library as it stood before they were renamed for publication, and the scope of the stage axiom transcripts in `audits/`. Section 6 describes a separate record, of a build and kernel replay of modules of OpenAI's Lean library.

## 1. Pinned Release Identity

- **Lean toolchain (`lean/lean-toolchain`):** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib revision (`lean/lakefile.toml` & `lean/lake-manifest.json`):** `9f5e3ee2890d150b4b0cd169c90365256c03287b`
- **Lake options (`lean/lakefile.toml`):** `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`, `weak.linter.mathlibStandardSet = false`
- **SHA-256 (`lean/lakefile.toml`):** `aaac4cfb1f6dc8282a87ec17fec6c6fd7d372285b6a7fd2f0e5657b2be2aa080`
- **SHA-256 (`lean/lake-manifest.json`):** `8cbed19b277918664e13e02d0d5d0093e05e849f130134851f16c75ee85c778e`
- **SHA-256 (`lean/Shtukas.lean`):** `d9f273d2d5473540457f450aeaecd40b4fd2833e3b9abbf8c764259f991b9f65`
- **Module digests:** the SHA-256 digests of all 99 modules are pinned in `paper/verify_standalone.py`.
- **Local module closure:** 99 submodules under `lean/Shtukas/*.lean`, all imported by root `lean/Shtukas.lean`: the 56-module Stages 1–3g closure (exact local transitive closure of the 18 paired Stages 1–3g modules plus `FrontAMinimalV746865Seven`) the 35 Tier-1 modules (`Tier1ShellInterface`, 15 `Stage3h*`, 16 `Stage3i*`, `Tier1`, `Tier1Indicator`, `Tier1Concrete`) and the eight Tier-1 positivity modules (`Tier1PivotOverlap`, `Tier1SlotOverlap`, `Tier1EnergyAssembly`, `Tier1Correlation`, `Tier1GammaComparison`, `Tier1GammaForm`, `Tier1ContactForm`, `Tier1EnergyComparison`), with zero unimported or external local modules.
- **Names:** before publication the 91 modules that existed at that time, their namespaces and three declarations were renamed, and a few comment lines reworded, to remove the labels of the development process. No statement or proof was changed; Section 2 records the comparison that checks this. The eight positivity modules were written afterwards, under their present names.

## 2. Fresh Isolated Cold Build & Kernel Replay (This Exact Checkout)
All 100 modules (99 submodules + root `Shtukas.lean`) were compiled from scratch on 2026-12-19, strictly sequentially, in topological order into a clean private output directory with `LEAN_PATH` restricted strictly to that output directory plus the eight third-party Lake packages (`mathlib`, `batteries`, `aesop`, `Qq`, `proofwidgets`, `plausible`, `importGraph`, `LeanSearchClient`). Each module was compiled from the directory of the Lean sources (`$ROOT`) with:

```bash
lean -j1 --memory=8192 \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=false \
  -R "$ROOT" "$src" -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean"
```

- **Cold build result:** `100/100` modules exited `0` (`486s` sequential wall time), with **`0` diagnostic bytes** (`0` errors, `0` warnings).
- **Kernel replay (`Lean.Kernel.Environment.replay`, driver `audits/tools/Replay.lean`):** Replayed all `6,848` target constants (`5,405` from the 56 Stages 1–3g modules, `1,268` Tier-1 kernel records and `175` from the eight positivity modules), read from the `.olean` parts (`exported`, `server`, `private`) of all 100 modules, into a base environment containing only external imports:
  - Base clashes: `0`
  - Post-replay missing constants: `0`
  - Post-replay type mismatches: `0`
  - Repeated same-name entries across modules: `21` (`6` `congr_simp`, `15` `eq_1`), belonging to `16` generated auxiliary declarations that Lean emits in each module that needs them; all entries of each name are the same declaration (same universe parameters, type and value).
- **Transitive axiom closure (`audits/tools/axiom_closure.py`; reverse reachability from every axiom node over the reachable constant graph: `98,113` nodes, `0` missing references):**
  - Target constant axiom histogram (`6,848` constants; in parentheses the shares of the Tier-1 modules and of the positivity modules):
    - `5,893`: `{Classical.choice, Quot.sound, propext}` (`1,115`; `165`)
    - `569`: `{propext}` (`141`; `3`)
    - `273`: `∅` (axiom-free) (`8`; `0`)
    - `97`: `{Quot.sound, propext}` (`4`; `7`)
    - `16`: `{Quot.sound}` (`0`; `0`)
  - **Non-standard axiom targets:** `0`
  - **All axiom declarations reachable anywhere in the graph:** `{Classical.choice, Quot.sound, propext}`
- **Strict safety:**
  - Target constants of kind `axiom`, `opaque` or `quot`: `0`
  - Unsafe/partial target constants: `2` compiler-generated internals (`Shtukas.ArtinCritical.A5Cls.ctorIdx._impl`; `_private.Shtukas.Option4Stage1Adapter.0.Shtukas.Option4.bit._unsafe_rec`).
  - **Safe target constants reaching any `unsafe` or `partial` constant:** `0`
- **Comparison with the library before the renaming:** the library was built in the same way before the renaming, when it had 91 modules, and that build was compared declaration by declaration with the present one, reading the three `.olean` parts of those 91 modules and of the root in both builds: `18,014` entries on each side, of which the `6,694` in the complete (`private`) parts are `6,673` distinct constants and the `21` repeated generated entries. After the renaming is applied to the constant names of the earlier build, every entry has a counterpart here, and no entry is missing or extra on either side. The eight positivity modules have no counterpart in the earlier build and are not part of this comparison.
  - `18,005` entries agree in kind, universe parameters, type, value, and the structural data of inductive types, constructors and recursors, with expressions compared up to binder names and metadata nodes.
  - `6` entries (the generated `A5Cls.noConfusionType` and `A5Cls.noConfusion`, once in each part) agree in the same way after their universe parameters are matched by position: Lean gives that parameter a generated name which contains the module name.
  - `3` entries (the generated syntax declaration, macro and unexpander of the notation `⊞₂`) agree once the renaming is also applied to the names they quote, namely those of the notation and of `box`.

  The renaming therefore changed names only, and the addition of the positivity modules changed no earlier declaration.
- **Comparison with the build of 2026-12-17:** the library was built in the same way on 2026-12-17, before three theorems on several slots were added to it (`card_common_le_multi` and `pivotOverlap_multi` in `Tier1PivotOverlap`, `slot_overlap_multi` in `Tier1SlotOverlap`). That build and the present one were compared over all 100 modules, with no renaming: each of the `18,506` entries of the earlier build has a counterpart of the same name here and agrees with it in the sense of the first item above, and the present build has `9` further entries, the three theorems once in each part. The addition therefore changed no earlier declaration.

## 3. Stage Axiom Transcripts (`audits/*_axioms.log`)

The eleven transcripts hold the output of `#print axioms`, printed by Lean on 2026-12-19 against the build of Section 2, for the declarations that were probed when each stage was added to the library, in the same order and under their present names. The first ten files are identical, byte for byte, to those printed on 2026-12-17 against the build of that day, and every row of them agrees with the corresponding row of the transcript that preceded the renaming. The eleventh has the `160` rows that were printed on 2026-12-17 and three new rows, for the three theorems on several slots. Every row was matched against the kernel closure above:

| Log file | Stage | Rows | Matches kernel closure | Absent from release |
|---|---|---:|---:|---:|
| `stage1_axioms.log` | 1 | 148 | 148 | 0 |
| `stage2_axioms.log` | 2 | 386 | 386 | 0 |
| `stage3a_axioms.log` | 3a | 276 | 276 | 0 |
| `stage3b_axioms.log` | 3b | 274 | 274 | 0 |
| `stage3c_axioms.log` | 3c | 229 | 229 | 0 |
| `stage3d_axioms.log` | 3d | 129 | 129 | 0 |
| `stage3e_axioms.log` | 3e | 169 | 169 | 0 |
| `stage3f_axioms.log` | 3f | 216 | 216 | 0 |
| `stage3g_axioms.log` | 3g | 244 | 244 | 0 |
| `tier1_axioms.log` | Tier 1 | 1,068 | 1,068 | 0 |
| `tier1_positivity_axioms.log` | Tier 1, positivity | 163 | 163 | 0 |
| **Total** | **1–3g, Tier 1** | **3,302** (`3,296` distinct names) | **3,302** | **0** |

Notes:
- Five generated auxiliary names (`trivialMassTerm.eq_1`, which appears three times, and `finAbv.congr_simp`, `CorrelationReads.{bill,error,net}.eq_1`, each appearing twice) account for the `6` duplicate rows between `3,302` total rows and `3,296` distinct constant names. The `1,068` Tier-1 rows are pairwise distinct, one for each distinct public constant of the 35 Tier-1 modules (a generated name present in two Tier-1 modules is probed once), and disjoint from the nine stage logs. The `163` positivity rows are pairwise distinct, one for each public constant of the eight positivity modules, and disjoint from the ten other logs: `160` report `{Classical.choice, Quot.sound, propext}` and `3` report `{propext}`. One of them, `Shtukas.Stage3b.ashiEnergy.eq_1`, is a generated equation lemma for a definition of an earlier module, which Lean emits in `Tier1EnergyComparison`. The other `12` of the `175` kernel records of these modules are private. The `244` Stage-3g rows are pairwise distinct and disjoint from the eight earlier logs.
- The Stage-3g transcript (`172` rows from `Stage3gArtinEulerFactors`, `72` from `Stage3gArtinHostBridge`, including the generated `Rat.HeightOneSpectrum.primesEquiv.congr_simp` outside the `Shtukas.Stage3g` namespace) probes `244` of the `311` Stage-3g kernel records; every row reports `{Classical.choice, Quot.sound, propext}`. Probe rows count generated auxiliaries, not authored theorems.
- The probes were run with `set_option linter.auxLemma false`, so the transcripts contain axiom rows only.

## 4. Scope Boundary Reminder

Kernel replay certifies that every declaration in all 99 Lean modules type-checks in Lean's kernel using only Lean's standard axioms. It does **not** mean Lean proves Theorem 1.1 for number fields, OpenAI's *ASHI* Theorem 8.4, or an unconditional proof of Artin's conjecture or ERH. In particular, the Stage-3g theorems `regularizedArtinHolomorphy_of_stage3d` and `regularizedArtinGRH_of_stage3d` are kernel-checked **implications**: they reach the exact `RegularizedArtinHolomorphy` / `RegularizedArtinGRH` statements only from the explicit hypotheses `Stage3dRationalHost` (reflected shell bound, GRH-type zero-free fields `ClassLogDerivatives.nonzero` and `BrauerOrderData.Xi_nonzero`, spectral/contour estimates, Brauer/residue data, and full Euler-product matching on Re s > 1), `ArtinInductionToRat` (Euler-product transfer to rational models), and, for the GRH form only, a separate `RiemannHypothesis` (the holomorphy form takes no separate RH argument but is not RH-free in strength, since the host's zero-free fields are already GRH-type). Lean does not construct these inputs or derive either statement from *ASHI* alone. See Section 9 of [`paper/unified_artin_proof.md`](../paper/unified_artin_proof.md) for the complete module-by-module input disclosure and adversarial claim-strength limitations.

The Tier-1 theorems are likewise implications. `Shtukas.Tier1.Concrete.riemannHypothesis` reaches Mathlib's `RiemannHypothesis` only from `Rules`, `SC` and `FullCarry`, and `Concrete.regularizedArtin` reaches the regularized Artin statements only from `FixedAll`, `FullCarry`, `ClassicalArtinMeromorphy` and `ArtinInductionToRat`. `SC` has the full strength of the conclusion: given the classical inputs, `SC` for a totally imaginary Galois field is equivalent to holomorphy and GRH for the Artin L-functions of that field, including RH (paper, Corollary 9.4; in Lean, `Concrete.indicator_nonneg` derives Weil positivity on indicator steps from it, and `Concrete.SC_of_energyE_nonneg` derives `SC` from nonnegativity of the fixed energy on all step profiles, for every number field and with no other hypothesis). That nonnegativity is not proved. Lean constructs none of these inputs. Sections 9.3 and 9.4 of the paper give the premise ledger of the Tier-1 chain and the mathematical status of its hypotheses; the classical hypotheses have written proofs that are not formalized, and the proof of *ASHI* Theorem 8.4 is not verified.

## 5. Rerunning the Replay, the Axiom Closure and the Transcripts

The two tools used above are in `audits/tools/`. After a build, run from `lean/` (the replay loads all of Mathlib and needs about 8 GB of memory; everything is written below the ignored directory `lean/.lake/`):

```bash
mkdir -p .lake/replay
(ls Shtukas | sed 's/\.lean$//; s/^/Shtukas./'; echo Shtukas) > .lake/replay/modules.txt
lake env lean --run ../audits/tools/Replay.lean .lake/replay/modules.txt .lake/replay/r .lake/build/lib/lean
python3 -B ../audits/tools/axiom_closure.py .lake/replay/r.graph.tsv ../audits
```

`Replay.lean` writes `r.summary.txt` (which must contain `REPLAY_OK` and `POST_REPLAY missing=0 [] type_mismatch=0 []` and end with `DONE`), `r.inventory.tsv` and `r.graph.tsv`. `axiom_closure.py` prints the histogram of Section 2, matches every transcript row against the closure, and ends with `PASS`.

Each transcript can be regenerated and compared byte for byte:

```bash
for log in ../audits/*_axioms.log; do
  { echo 'import Shtukas'; echo 'set_option linter.auxLemma false'
    sed -nE "s/^'(.*)' (depends on axioms|does not depend on any axioms).*/#print axioms \1/p" "$log"
  } > .lake/replay/probe.lean
  lake env lean .lake/replay/probe.lean | cmp - "$log" && echo "identical: $log"
done
```

## 6. Separate Record: Modules of OpenAI's Lean Library (`audits/openai_erh_closure/`)

Section 9.4 of the paper refers to a Lean theorem of OpenAI's library, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf`, and Appendix B starts from a consequence of it. For these references, 1,081 modules of that library (`openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`) were compiled unchanged on 2026-12-18 (UTC) with Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, the versions that the library pins, and replayed with `audits/tools/Replay.lean`. The modules are those imported, directly or indirectly, by the module of that theorem and by the solution module of the library's statements of the Riemann hypothesis, of its generalization to primitive Dirichlet characters and of its extension to Dedekind zeta functions.

- **Build:** `Build completed successfully (10004 jobs)`, with no warning and no error.
- **Kernel replay:** 37,485 constants replayed by `Lean.Kernel.Environment.replay`, with `REPLAY_OK` and `POST_REPLAY missing=0 [] type_mismatch=0 []`. A further 129 constants are auxiliary definitions that Lean generates for `partial def`; they were not replayed and no replayed constant refers to them.
- **Axioms:** the only axioms in the dependency graph (166,459 constants) are `propext`, `Classical.choice` and `Quot.sound`. Lean's `#print axioms` reports exactly these three for `ColdPrice.exists_pf` and for the three theorems named above.
- **Product test:** `ProductTest.lean`, a file of this project, compiles against the built modules; its three theorems depend on the same three axioms.

The output of `axiom_closure.py` in that record ends with `FAIL` because the script applies this repository's rule against `opaque` constants and that library has 44 of them. The record's `README.md` explains this line, lists the files and the limits of the check, and gives the commands. The record concerns OpenAI's library. It is not part of the 99-module build of Sections 1 to 5, Mathlib was taken from its prebuilt cache and was not replayed, OpenAI's own comparison tool was not run (the record's `README.md` names an independent check, made by M. O. Rubinstein before this one, that reports a run of that tool on the same source files), and the check does not show that the Lean definitions express the notions of the preprints. The static checker of this repository pins the files of the record and does not run Lean.
