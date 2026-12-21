# Build and kernel replay of OpenAI's Lean modules for the extended Riemann hypothesis

This directory records a check that was made for Section 9.4 and Appendix B of the paper. It concerns OpenAI's Lean library, not the 99 modules of this repository, and it is not part of the pinned build of this repository.

## What was checked

- **Source:** the directory `lean/` of [`openai/math`](https://github.com/openai/math) at commit `d8a83e95f2784780115951f4e26343f0de305676`.
- **Scope:** the 1,081 modules listed in `modules.txt`. They are the modules of that library imported, directly or indirectly, by `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures` and by `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global`. Apart from one another they import only Mathlib. The first module is the solution module of the library's comparator statements for the Riemann hypothesis, for primitive Dirichlet characters and for Dedekind zeta functions; the second contains the theorem `ColdPrice.exists_pf`.
- **Versions:** Lean `v4.34.1` and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`, as the library pins them, with the option `autoImplicit = false` of the library's Lake file.
- **Date:** 18 December 2026 (UTC).

None of OpenAI's files is copied here. The modules were compiled unchanged.

## Files

| File | Content |
| --- | --- |
| `modules.txt` | The 1,081 module names. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The reduced Lake project in which the modules were compiled, and the dependency revisions that Lake resolved. |
| `build.log` | Output of `lake build` for the two modules named above. |
| `AxiomsCheck.lean`, `oai_axioms.log` | `#check` and `#print axioms` for six theorems, and Lean's output. |
| `r.summary.txt` | Summary written by the replay driver `audits/tools/Replay.lean` of this repository. |
| `closure.log` | Output of `audits/tools/axiom_closure.py` on the dependency graph written by the driver. |
| `analysis.py`, `analysis.log` | A reading of the replay output: opaque constants, repeated names, and what eight theorems depend on. |
| `ProductTest.lean`, `ProductTest.log` | The product test of Appendix B of the paper, proved against the library, and Lean's output. |

The dependency graph (165 MB) and the inventory of constants (6 MB) written by the driver are not included. The commands below produce them again.

## Results

1. **Build.** `lake build` ended with `Build completed successfully (10004 jobs)`, with no warning and no error. `build.log` shows 1,073 of the 1,081 modules; the other eight had been compiled a few minutes earlier in a test of the setup.
2. **Axioms.** By `oai_axioms.log`, each of the following depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only: `ColdPrice.exists_pf`, `Price.localProductFormula`, `dedekindZeta_criticalLine` and `riemannHypothesis` (all in the namespace `OAI.NumberTheory.ExtendedRiemannHypothesis`), `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`.
3. **Kernel replay.** The driver read 37,614 constants from the 1,081 modules and passed the 37,485 safe ones to `Lean.Kernel.Environment.replay`. The summary contains `REPLAY_OK` and `POST_REPLAY missing=0 [] type_mismatch=0 []` and ends with `DONE`. No constant is marked unsafe. The remaining 129 constants are marked partial: they are the auxiliary definitions with names ending in `_unsafe_rec` that Lean generates for `partial def`, they were not replayed, and no safe constant refers to them.
4. **Axiom closure.** The graph has 166,459 constants, those of Mathlib and of Lean's core that are reached included, and no missing reference. The only axioms in the graph are the three named above, and the six rows of `oai_axioms.log` agree with the closure.
5. **The last line of `closure.log` is `FAIL`, for one reason.** The script applies the rule of this repository that no constant of the checked modules may be `opaque`, and this library has 44 such constants. Of these, 43 are `partial def`s of tactic code, and none of the eight theorems of `analysis.log` depends on them. The last one, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.evalBundle`, is a function bundled with its defining equation and declared `opaque` so that large powers are not unfolded; all eight theorems depend on it. Lean's kernel checks the value given for an `opaque` constant, and the constant adds no axiom. Every other test of the script passes.
6. **Repeated names.** 134 names of generated lemmas (`eq_1`, `congr_simp`, `eq_def` and the like) occur in more than one module, and the driver keeps one declaration for each. Twelve generated names coincide with lemmas already present in Mathlib; Lean's replay accepts a theorem that is identical to one already present.
7. **Dependencies.** By `analysis.log`, `ColdPrice.exists_pf` depends on constants of 222 of the 1,081 modules, and `riemannHypothesis` on constants of 949. The module `OAI.NumberTheory.ExtendedRiemannHypothesis.Main`, which is among the 1,081, also contains the library's theorems `exists_heckeLFunction` and `exists_artinLFunction` on Hecke and Artin L-functions. They were compiled and replayed with the rest, and in the graph they depend on the same three axioms only. No `#print axioms` output was recorded for these two.
8. **Product test.** `ProductTest.lean` compiles against the built modules, and by `ProductTest.log` its three theorems depend on the same three axioms only. It is a file of this project and was not part of the replay.

## Limits

- This is a check of Lean theorems as the library states them. Whether its definitions of prices express the tensor functionals of the preprints is a separate question, treated in Section 9.4 of the paper; it is not formalized.
- OpenAI's own comparison tool was not run. An independent check by M. O. Rubinstein ([OpenAI ERH Lean Check](https://mrubinst.github.io/openai-erh-lean-check/), last updated 12 December 2026, on the earlier commit `0a7d702ba75db81ba09de7600adeefcd637588c1` of `openai/math`) reports that it ran that tool on both challenge files of this family and that both were accepted. Its 1,083 modules are the 1,081 of `modules.txt` together with the two challenge files, and the SHA-256 digests that it publishes for these 1,083 source files agree with the digests of the same files at the commit used here. That check was made before this record; it was not repeated or examined here.
- Mathlib was taken from its prebuilt cache and was not replayed.
- The proof in Appendix B of the paper that the product test implies the simultaneous comparison is a written proof. Only the product test itself is a Lean theorem.

## Commands

The commands of the recorded run, with paths made relative. `REC` is this directory and `TOOLS` is `audits/tools` of this repository. Lean `v4.34.1` must be the active toolchain, for example through `elan` and the file `lean-toolchain`. The build ran with five threads under a memory limit of 13 GB and took about twelve minutes; the replay took under two minutes.

```bash
git clone https://github.com/openai/math
git -C math checkout d8a83e95f2784780115951f4e26343f0de305676
mkdir closure && cd closure
while read -r m; do
  f="$(printf '%s' "$m" | tr . /).lean"
  mkdir -p "$(dirname "$f")"
  cp "../math/lean/$f" "$f"
done < "$REC/modules.txt"
cp "$REC/lakefile.toml" "$REC/lean-toolchain" "$REC/AxiomsCheck.lean" "$REC/ProductTest.lean" .
lake update
lake exe cache get
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures \
           OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
lake env lean AxiomsCheck.lean | cmp - "$REC/oai_axioms.log"
lake env lean ProductTest.lean | cmp - "$REC/ProductTest.log"
mkdir -p out/transcripts && cp "$REC/oai_axioms.log" out/transcripts/
lake env lean --run "$TOOLS/Replay.lean" "$REC/modules.txt" out/r .lake/build/lib/lean
python3 -B "$TOOLS/axiom_closure.py" out/r.graph.tsv out/transcripts
python3 -I -B "$REC/analysis.py" out
```

After `lake update`, the file `lake-manifest.json` should name the revisions of the recorded one. The steps from `lake update` on were run for this record, the build and the replay without network access. The source files were taken from a local copy of the commit, and the sequence was not repeated as a whole from a fresh clone.
