module

public import Mathlib

@[expose] public section

/-!
# Alpöge Dec 2026 — Stage 3 interface: the global Arakelov–Gaussian continuous-rank space `v746865`

Faithful human-named restatement of the *definitions* (not the 1,219-file construction) of Stage 3,
`project-11/src/P/*` (namespace `w357961`; declaration-identical in `project-zeros`, line numbers differ).

Faithfulness policy.
* Every raw `structure`/`def`/`class` is transcribed field-by-field with identical quantifiers/hypotheses.

* Where the raw definition is stated through a type-class *instance whose existence is a deep theorem of the
  archive* (the complete-lattice structure on `M.Sub Unit`, the metric `dist` on `M.F`, the CAT(0) midpoint
  behind `⊞₂`), we (a) construct the instance ourselves when cheap (complete lattice: proved below) or
  (b) use the *defining formula* (`dist := w823143`, which is `rfl` in raw `P/M53332:22,27`) and a
  `dite`/`Classical.choose` fallback midpoint (returning `x` if uninhabited), together with `geodesicPt_eq_choose`
  showing exact agreement with Alpöge's `Classical.choose` whenever his existence theorem holds (`P/M44585:17`),
  plus `geodesicIneq_half_unique` for uniqueness at `t = 1/2` in a metric space.

Conditional bridges & coverage boundaries (scope boundaries):
- This module does NOT construct `MetricSpace` or CAT(0)/CN instances on `L2Filtration` or `Point`, does NOT
  prove `BoxCuts` (`P/M99878:25-26`), and does NOT prove `Nonempty GlobalArakelovGaussianSpace`.
- `project-zeros` extras (`IntegralExact`, `FrobeniusInvariant`) remain separate predicates, not fields of
  `GlobalArakelovGaussianSpace`.
- Homogeneous `Flat` alone yields the positive binary package (`w525525`), not full signed `w058570`;
  `w994856` is downstream-only via `P/M27339`.
- Omits auxiliary archive declarations outside the advertised targets (`v341837`, `w520108`, alternate rank
  structures at `M03434:34,49`, general `w529494`, `w903466`, `w988133`, and `v827334`).
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false

noncomputable section
namespace Shtukas.AlpogeCore.Stage3
universe u

/-! ## A. Matrix calculus on `W^ι` (`P/M64373`) -/

/-- `v089970` (M64373:13-17): the `R`-linear map `W^ι → W^κ`, `x ↦ (Σ_i t_{ki} x_i)_k`. -/
def matAct {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]

theorem matAct_one {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι : Type} [Fintype ι]
    [DecidableEq ι] : matAct W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matAct, Matrix.one_apply]

theorem matAct_zero {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι] :
    matAct W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matAct]

/-- column-selection matrix `e_i : W → W^ι` (a raw `w996693`-type selection matrix). -/
def colSel {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (i : ι) : Matrix ι Unit R :=
  fun j _ => if j = i then 1 else 0

theorem matAct_colSel {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι : Type}
    [DecidableEq ι] (i : ι) (y : Unit → W) : matAct W (colSel (R := R) i) y = Pi.single i (y ()) := by
  funext j
  by_cases h : j = i
  · subst h; simp [matAct, colSel]
  · simp [matAct, colSel, h]

/-- `w530411` (M64373:18-20): external direct sum `A ⊕ B ⊆ W^{ι ⊕ κ}`. -/
def extSum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

/-- `w837720` (M90956:18): cast of an integer matrix. -/
abbrev intMat (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

/-! ## B. `SubmoduleSystem` = `v747052` (M52415:13-22) -/

/-- `v747052 R`: an `R`-module `W` with, for each finite `ι`, a family `D ι` of submodules of `W^ι` containing `⊥`
and closed under `⊓`, `⊔`, matrix push-forward and matrix pull-back. -/
structure SubmoduleSystem (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [addCommGroup : AddCommGroup W]
  [module : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (matAct W t) ∈ D κ
  comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (matAct W t) ∈ D ι

attribute [instance] SubmoduleSystem.addCommGroup SubmoduleSystem.module

namespace SubmoduleSystem
variable {R : Type} [CommRing R] (M : SubmoduleSystem.{u} R)

/-- `v747052.v857113` (M52415:27-30): `⊤ ∈ D ι` is *derivable* (pull back `⊥` along the zero matrix). -/
theorem top_mem (ι : Type) [Fintype ι] : (⊤ : Submodule R (ι → M.W)) ∈ M.D ι := by
  have h := M.comap_mem (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [matAct_zero]

/-- `v747052.Sub` (M52415:39). -/
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}

variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]

instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)

theorem Sub.le_def {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
omit [Fintype ι] in
@[ext] theorem Sub.ext {A B : M.Sub ι} (h : A.1 = B.1) : A = B := Subtype.ext h

/-- `Sub.map` (M52415:47). -/
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (matAct M.W t), M.map_mem t A.2⟩
/-- `Sub.v663963` (M52415:48): pull-back `t⁻¹ B`. -/
def Sub.comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (matAct M.W t), M.comap_mem t B.2⟩

theorem extSum_mem {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) : extSum A B ∈ M.D (ι ⊕ κ) := by
  classical
  have hl : A.comap (LinearMap.funLeft R M.W Sum.inl) ∈ M.D (ι ⊕ κ) := by
    have := M.comap_mem (fun (i : ι) (j : ι ⊕ κ) => if j = Sum.inl i then (1 : R) else 0) hA
    convert this using 1
    ext x; simp [matAct, LinearMap.funLeft]; rfl
  have hr : B.comap (LinearMap.funLeft R M.W Sum.inr) ∈ M.D (ι ⊕ κ) := by
    have := M.comap_mem (fun (i : κ) (j : ι ⊕ κ) => if j = Sum.inr i then (1 : R) else 0) hB
    convert this using 1
    ext x; simp [matAct, LinearMap.funLeft]; rfl
  exact M.inf_mem hl hr

/-- `Sub.w530411` (M52415:49): direct sum `S ⊕ S'`. -/
def Sub.extSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨AlpogeCore.Stage3.extSum A.1 B.1, extSum_mem A.2 B.2⟩

theorem pow_mem (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι := by
  classical
  have key : ∀ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) ∈ M.D ι := fun i => by
    have := M.comap_mem (fun (_ : Unit) (j : ι) => if j = i then (1 : R) else 0) U.2
    convert this using 1
    ext x; simp [matAct]; rfl
  have : ∀ s : Finset ι, (s.inf fun i => U.1.comap (LinearMap.pi fun _ => LinearMap.proj i)) ∈ M.D ι := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using M.top_mem ι
    | insert a s _ ih => simpa [Finset.inf_insert] using M.inf_mem (key a) ih
  simpa [Finset.inf_univ_eq_iInf] using this Finset.univ

/-- `Sub.pow` (M52415:61-62): `U^ι = {x ∈ W^ι | ∀ i, x_i ∈ U}`. -/
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), pow_mem ι U⟩

/-- `Sub.v345744` (M52415:63): `v·U = {(v_i w)_i : w ∈ U} ⊆ W^ι`. -/
def Sub.colMul (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)

/-- `v747052.Hom` (M52415:64-67): lattice homs commuting with all matrix push-forwards/pull-backs. -/
structure Hom (M N : SubmoduleSystem.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  map_comm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  comap_comm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.comap t) = (app κ B).comap t

/-- `v747052.v968609` (M52415:80-86): the sub-system generated by `𝒰 ⊆ Sub Unit`. -/
inductive Generated (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U : M.Sub Unit} : U ∈ 𝒰 → Generated 𝒰 Unit U
  | bot (ι : Type) [Fintype ι] : Generated 𝒰 ι ⊥
  | inf {ι : Type} [Fintype ι] {A B : M.Sub ι} : Generated 𝒰 ι A → Generated 𝒰 ι B → Generated 𝒰 ι (A ⊓ B)
  | sup {ι : Type} [Fintype ι] {A B : M.Sub ι} : Generated 𝒰 ι A → Generated 𝒰 ι B → Generated 𝒰 ι (A ⊔ B)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : M.Sub ι} :
      Generated 𝒰 ι A → Generated 𝒰 κ (A.map t)
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : M.Sub κ} :
      Generated 𝒰 κ B → Generated 𝒰 ι (B.comap t)

end SubmoduleSystem

/-- `v747052.w696799` (M52415:88-91): a group action by `Hom`s. -/
structure SubmoduleSystem.GroupAction {R : Type} [CommRing R] (G : Type) [Group G] (M : SubmoduleSystem.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)

/-! ## C. Relative rank: `w924590`, `v875870`, `w961244`, `w322504` (M03434) -/

/-- `w924590 R` (M03434:13-19): relative rank `rel A B ∈ [0,∞]` ("rank of A modulo B"). -/
structure RankedSystem (R : Type) [CommRing R] extends SubmoduleSystem.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toSubmoduleSystem.Sub ι → toSubmoduleSystem.Sub ι → ℝ≥0∞
  rel_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : toSubmoduleSystem.Sub ι}, A ≤ B → rel A B = 0
  rel_inf : ∀ {ι} [Fintype ι] (A B : toSubmoduleSystem.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toSubmoduleSystem.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toSubmoduleSystem.Sub ι)
    (B : toSubmoduleSystem.Sub κ), rel (A.map t ⊔ B) B = rel A (B.comap t)

/-- `w924590.v875870` (M03434:21-25): sequential completeness of `rel`. -/
structure RankedSystem.Complete {R : Type} [CommRing R] (M : RankedSystem.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

/-- `w961244 R` (M03434:27-29): strict and complete. -/
structure StrictRankedSystem (R : Type) [CommRing R] extends RankedSystem.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toSubmoduleSystem.Sub ι}, rel A B = 0 → A ≤ B
  complete : toRankedSystem.Complete

/-- `w322504 R` (M03434:31-32): **continuous-rank module space** = strict complete ranked system with finite
total rank of `W` itself (only for `ι = Unit`; finiteness for all `ι` is derivable, raw `w289466.w306537`). -/
structure RankedModuleSpace (R : Type) [CommRing R] extends StrictRankedSystem.{u} R where
  fin : rel (⊤ : toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞

namespace RankedModuleSpace
variable {R : Type} [CommRing R] (M : RankedModuleSpace.{u} R)

/-- `w322504.Sub` (M96269:17). -/
abbrev Sub (ι : Type) := M.toSubmoduleSystem.Sub ι

/-- `w322504.w553964` (M96269:19): the (absolute) continuous rank `val A = rel(A, ⊥)` as a real number. -/
def val {ι : Type} [Fintype ι] (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal

/-- `w322504.v296260` (M96269:43): total mass `val W`. -/
def mass : ℝ := M.val (⊤ : M.Sub Unit)

variable {M}

/-! ### C.1 basic rank calculus on `Sub ι` (new proofs).

The raw structure only asks finiteness `fin` for `ι = Unit`; finiteness for every finite `ι`
(raw `w289466.w306537`, `P/M96151:25`) is *derived* below (`rel_top_ne_top`): this is one of the
"redundancy" reductions requested by the audit. -/

theorem rel_le_rel_bot {ι : Type} [Fintype ι] (A B : M.Sub ι) : M.rel A B ≤ M.rel A ⊥ := by
  rw [← M.rel_inf A B, M.rel_add (bot_le : (⊥ : M.Sub ι) ≤ A ⊓ B) inf_le_left]
  exact le_self_add

theorem rel_bot_mono {ι : Type} [Fintype ι] {A A' : M.Sub ι} (h : A ≤ A') : M.rel A ⊥ ≤ M.rel A' ⊥ := by
  rw [M.rel_add (bot_le : (⊥ : M.Sub ι) ≤ A) h]; exact le_add_self

/-- chain estimate: `rel(⨆_{i∈s} e_i W, 0) ≤ |s| · rel(W, 0)`. -/
theorem rel_finsetSup_le {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    M.rel (s.sup fun i => (⊤ : M.Sub Unit).map (colSel (R := R) i)) ⊥ ≤
      (s.card : ℝ≥0∞) * M.rel (⊤ : M.Sub Unit) ⊥ := by
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le le_rfl]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    set B : M.Sub ι := s.sup fun i => (⊤ : M.Sub Unit).map (colSel (R := R) i)
    have e1 : M.rel ((⊤ : M.Sub Unit).map (colSel (R := R) a) ⊔ B) ⊥ =
        M.rel ((⊤ : M.Sub Unit).map (colSel (R := R) a) ⊔ B) B + M.rel B ⊥ :=
      M.rel_add bot_le le_sup_right
    have e2 : M.rel ((⊤ : M.Sub Unit).map (colSel (R := R) a) ⊔ B) B =
        M.rel (⊤ : M.Sub Unit) (B.comap (colSel (R := R) a)) := M.rel_map _ _ _
    rw [e1, e2]
    calc M.rel (⊤ : M.Sub Unit) (B.comap (colSel (R := R) a)) + M.rel B ⊥
        ≤ M.rel (⊤ : M.Sub Unit) ⊥ + (s.card : ℝ≥0∞) * M.rel (⊤ : M.Sub Unit) ⊥ :=
          add_le_add (rel_le_rel_bot _ _) ih
      _ = ((s.card + 1 : ℕ) : ℝ≥0∞) * M.rel (⊤ : M.Sub Unit) ⊥ := by push_cast; ring

theorem top_le_finsetSup {ι : Type} [Fintype ι] [DecidableEq ι] :
    (⊤ : M.Sub ι) ≤ Finset.univ.sup fun i => (⊤ : M.Sub Unit).map (colSel (R := R) i) := by
  have hcoe : ∀ s : Finset ι, ((s.sup fun i => (⊤ : M.Sub Unit).map (colSel (R := R) i)) : M.Sub ι).1 =
      s.sup fun i => ((⊤ : M.Sub Unit).map (colSel (R := R) i)).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sup_insert, Finset.sup_insert, ← ih]; rfl
  intro x _
  show x ∈ ((Finset.univ.sup fun i => (⊤ : M.Sub Unit).map (colSel (R := R) i)) : M.Sub ι).1
  rw [hcoe]
  have key : ∀ s : Finset ι, ∑ i ∈ s, Pi.single i (x i) ∈
      s.sup fun i => ((⊤ : M.Sub Unit).map (colSel (R := R) i)).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      refine Submodule.add_mem_sup ?_ ih
      exact ⟨fun _ => x a, Submodule.mem_top, by rw [matAct_colSel]⟩
  simpa [Finset.univ_sum_single] using key Finset.univ

/-- **Derived finiteness** (raw `w289466.w451549`): `rel(W^ι, 0) < ∞` for every finite `ι`. -/
theorem rel_top_ne_top (ι : Type) [Fintype ι] : M.rel (⊤ : M.Sub ι) ⊥ ≠ ∞ := by
  classical
  refine ne_top_of_le_ne_top ?_ ((rel_bot_mono (top_le_finsetSup (M := M))).trans (rel_finsetSup_le Finset.univ))
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top {ι : Type} [Fintype ι] (A B : M.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (rel_top_ne_top ι) ((rel_le_rel_bot A B).trans (rel_bot_mono le_top))

theorem map_one {ι : Type} [Fintype ι] [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  apply SubmoduleSystem.Sub.ext
  simp [SubmoduleSystem.Sub.map, matAct_one]

theorem comap_one {ι : Type} [Fintype ι] [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := by
  apply SubmoduleSystem.Sub.ext
  simp [SubmoduleSystem.Sub.comap, matAct_one]

/-- `rel(A ⊔ B, B) = rel(A, B)` (from `rel_map` with the identity matrix). -/
theorem rel_sup_left {ι : Type} [Fintype ι] (A B : M.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [map_one, comap_one] at this

theorem val_sup_add_val_inf {ι : Type} [Fintype ι] (A B : M.Sub ι) :
    M.val (A ⊔ B) + M.val (A ⊓ B) = M.val A + M.val B := by
  have h1 : M.rel (A ⊔ B) ⊥ = M.rel A B + M.rel B ⊥ := by
    rw [M.rel_add (bot_le : (⊥ : M.Sub ι) ≤ B) le_sup_right, rel_sup_left]
  have h2 : M.rel A ⊥ = M.rel A B + M.rel (A ⊓ B) ⊥ := by
    rw [M.rel_add (bot_le : (⊥ : M.Sub ι) ≤ A ⊓ B) inf_le_left, M.rel_inf]
  simp only [val]
  rw [h1, h2, ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _),
    ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]
  ring

theorem val_strictMono {ι : Type} [Fintype ι] : StrictMono (M.val : M.Sub ι → ℝ) := by
  intro A B h
  have e : M.rel B ⊥ = M.rel B A + M.rel A ⊥ := M.rel_add (bot_le : (⊥ : M.Sub ι) ≤ A) h.le
  have hpos : M.rel B A ≠ 0 := fun h0 => h.not_ge (M.strict h0)
  simp only [val]
  rw [e, ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]
  have : 0 < (M.rel B A).toReal := ENNReal.toReal_pos hpos (rel_ne_top _ _)
  linarith

theorem val_nonneg {ι : Type} [Fintype ι] (A : M.Sub ι) : 0 ≤ M.val A := ENNReal.toReal_nonneg

theorem val_bot {ι : Type} [Fintype ι] : M.val (⊥ : M.Sub ι) = 0 := by
  simp [val, M.rel_eq_zero_of_le le_rfl]

theorem val_eq_add_of_le {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) :
    M.val B = (M.rel B A).toReal + M.val A := by
  simp only [val]
  rw [M.rel_add (bot_le : (⊥ : M.Sub ι) ≤ A) h, ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]

theorem val_up {ι : Type} [Fintype ι] (a : ℕ → M.Sub ι) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => M.val (a n)) atTop (𝓝 (M.val b)) := by
  have hfin : (⨆ n, M.rel (a n) (a 0)) ≠ ∞ :=
    ne_top_of_le_ne_top (rel_top_ne_top ι) (iSup_le fun n => (rel_le_rel_bot _ _).trans (rel_bot_mono le_top))
  obtain ⟨B, hB, lim⟩ := M.complete.up a h hfin
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have h1 : Tendsto (fun n => (M.rel B (a n)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rw [ENNReal.toReal_zero] at this; exact this
  have h2 := h1.const_sub (M.val B)
  rw [sub_zero] at h2
  refine h2.congr fun n => ?_
  rw [val_eq_add_of_le (M.strict (hB n))]; ring

theorem val_down {ι : Type} [Fintype ι] (a : ℕ → M.Sub ι) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => M.val (a n)) atTop (𝓝 (M.val b)) := by
  have hfin : (⨆ n, M.rel (a 0) (a n)) ≠ ∞ :=
    ne_top_of_le_ne_top (rel_top_ne_top ι) (iSup_le fun n => (rel_le_rel_bot _ _).trans (rel_bot_mono le_top))
  obtain ⟨B, hB, lim⟩ := M.complete.down a h hfin
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have h1 : Tendsto (fun n => (M.rel (a n) B).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
    rw [ENNReal.toReal_zero] at this; exact this
  have h2 := h1.add_const (M.val B)
  rw [zero_add] at h2
  exact h2.congr fun n => (val_eq_add_of_le (M.strict (hB n))).symm

end RankedModuleSpace

/-! ## D. Valued lattices (`w919496`, `w694147`, M01175) and LUB existence -/

/-- `w919496 L` (M01175:13-20): strictly monotone modular valuation with sequential order-continuity. -/
class ValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  modular : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))

/-- `w919496.rel` (M01175:25): `rel a b = val a − val (a ⊓ b)`. -/
def ValuedLattice.rel {L : Type*} [Lattice L] [ValuedLattice L] (a b : L) : ℝ :=
  ValuedLattice.val a - ValuedLattice.val (a ⊓ b)

/-- `w919496.v560712` (M01175:26): rank metric `val(a ⊔ b) − val(a ⊓ b)`. -/
def ValuedLattice.rankDist {L : Type*} [Lattice L] [ValuedLattice L] (a b : L) : ℝ :=
  ValuedLattice.val (a ⊔ b) - ValuedLattice.val (a ⊓ b)

/-- `w694147 L` (M01175:29-30): complete lattice with valuation and `val ⊥ = 0`. -/
class CompleteValuedLattice (L : Type*) extends CompleteLattice L, ValuedLattice L where
  val_bot : ValuedLattice.val (⊥ : L) = 0

/-- `v296260 L` (M01175:31): total mass. -/
def totalMass (L : Type*) [CompleteValuedLattice L] : ℝ := ValuedLattice.val (⊤ : L)

/-- **LUB existence** (new proof; raw analogue `w919496.w865955` used at M96151:33): in a bounded lattice with a
strictly monotone modular valuation having the `up` property, every set has a least upper bound. -/
theorem exists_isLUB_of_valuation {L : Type*} [Lattice L] [BoundedOrder L] (val : L → ℝ)
    (hmod : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b) (hstrict : StrictMono val)
    (hup : ∀ a : ℕ → L, Monotone a → ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b)))
    (s : Set L) : ∃ b, IsLUB s b := by
  classical
  have hmono : Monotone val := hstrict.monotone
  -- values of finite sups of elements of `s`
  let V : Set ℝ := {r | ∃ t : Finset L, (↑t : Set L) ⊆ s ∧ r = val (t.sup id)}
  have hVne : V.Nonempty := ⟨val ((∅ : Finset L).sup id), ∅, by simp, rfl⟩
  have hVbdd : BddAbove V := ⟨val ⊤, by rintro r ⟨t, -, rfl⟩; exact hmono le_top⟩
  set m := sSup V with hm
  have approx : ∀ n : ℕ, ∃ t : Finset L, (↑t : Set L) ⊆ s ∧ m - 1 / (n + 1) < val (t.sup id) := by
    intro n
    obtain ⟨r, ⟨t, ht, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hVne (show m - 1 / (n + 1) < m by
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith)
    exact ⟨t, ht, hr⟩
  choose t ht hval using approx
  let T : ℕ → Finset L := fun n => (Finset.range (n + 1)).biUnion t
  have hT : ∀ n, (↑(T n) : Set L) ⊆ s := by
    intro n x hx
    simp only [T, Finset.coe_biUnion, Set.mem_iUnion] at hx
    obtain ⟨k, -, hk⟩ := hx
    exact ht k hk
  let y : ℕ → L := fun n => (T n).sup id
  have ymono : Monotone y := by
    intro a b hab
    apply Finset.sup_mono
    intro x hx
    simp only [T, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, by omega, hx⟩
  have yle : ∀ n, val (y n) ≤ m := fun n => le_csSup hVbdd ⟨T n, hT n, rfl⟩
  have yge : ∀ n, m - 1 / (n + 1) < val (y n) := by
    intro n
    refine (hval n).trans_le (hmono (Finset.sup_mono ?_))
    intro x hx
    simp only [T, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨n, by omega, hx⟩
  have ylim : Tendsto (fun n => val (y n)) atTop (𝓝 m) := by
    have h0 : Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub m
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => (yge n).le) yle
  obtain ⟨b, hyb, hb⟩ := hup y ymono
  have hbm : val b = m := tendsto_nhds_unique hb ylim
  refine ⟨b, ?_, ?_⟩
  · -- upper bound
    intro z hz
    have hz' : ∀ n, val (y n ⊔ z) ≤ m := by
      intro n
      refine le_csSup hVbdd ⟨insert z (T n), ?_, ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact hz
        · exact hT n hx
      · simp [Finset.sup_insert, y, sup_comm]
    have key : ∀ n, val (b ⊔ z) - val b ≤ m - val (y n) := by
      intro n
      have e1 := hmod b z
      have e2 := hmod (y n) z
      have e3 : val (y n ⊓ z) ≤ val (b ⊓ z) := hmono (inf_le_inf_right z (hyb n))
      have := hz' n
      linarith
    have hle : val (b ⊔ z) ≤ val b := by
      have hlim : Tendsto (fun n => m - val (y n)) atTop (𝓝 0) := by
        simpa using ylim.const_sub m
      have := ge_of_tendsto' hlim key
      linarith
    by_contra hzb
    have hlt : b < b ⊔ z := lt_of_le_of_ne le_sup_left fun e => hzb (e ▸ le_sup_right)
    exact absurd (hstrict hlt) (not_lt.2 hle)
  · -- least
    intro u hu
    have hyu : ∀ n, y n ≤ u := fun n => Finset.sup_le fun x hx => hu (hT n hx)
    have hge : val b ≤ val (b ⊓ u) := by
      have h1 : ∀ n, val (y n) ≤ val (b ⊓ u) := fun n => hmono (le_inf (hyb n) (hyu n))
      rw [hbm]; exact le_of_tendsto' ylim h1
    by_contra hbu
    have hlt : b ⊓ u < b := lt_of_le_of_ne inf_le_left fun e => hbu (e ▸ inf_le_right)
    exact absurd (hstrict hlt) (not_lt.2 hge)

/-- GLB from LUB of lower bounds. -/
theorem isGLB_of_isLUB_lowerBounds {L : Type*} [PartialOrder L] {s : Set L} {b : L}
    (h : IsLUB (lowerBounds s) b) : IsGLB s b :=
  ⟨fun _ hx => h.2 fun _ hl => hl hx, fun _ hl => h.1 hl⟩

namespace RankedModuleSpace
variable {R : Type} [CommRing R] (M : RankedModuleSpace.{u} R)

theorem exists_isLUB {ι : Type} [Fintype ι] (s : Set (M.Sub ι)) : ∃ b, IsLUB s b :=
  exists_isLUB_of_valuation M.val val_sup_add_val_inf val_strictMono val_up s

/-- the complete valued lattice structure on `M.Sub ι` (raw instance `P/M96269.lean:29-41`, stated there for
every finite `ι`; our `sSup`/`sInf` are choices of the — unique — least upper / greatest lower bounds, exactly as
in the raw file, so all `⨆`/`⨅` agree with the raw ones). -/
instance completeValuedLattice (ι : Type) [Fintype ι] : CompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.Sub ι))
  __ := (inferInstance : BoundedOrder (M.Sub ι))
  sSup s := (M.exists_isLUB s).choose
  sInf s := (M.exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := (M.exists_isLUB s).choose_spec
  isGLB_sInf s := isGLB_of_isLUB_lowerBounds (M.exists_isLUB (lowerBounds s)).choose_spec
  val := M.val
  modular := val_sup_add_val_inf
  strict := val_strictMono
  up a h _ := val_up a h
  down a h _ := val_down a h
  val_bot := val_bot

theorem valuedLattice_val {ι : Type} [Fintype ι] (A : M.Sub ι) : ValuedLattice.val A = M.val A := rfl

/-- raw `w948958`/`v296260`: the total mass of the lattice `M.Sub Unit` is `M.mass`. -/
theorem totalMass_eq : totalMass (M.Sub Unit) = M.mass := rfl

end RankedModuleSpace

/-! ## E. L²-filtrations `w560912` (M81685) and their metric data (M53332, M44585, M59505, M08252, M70436) -/

section ValuedLatticeBasics
variable {L : Type*} [Lattice L] [ValuedLattice L]

theorem ValuedLattice.rel_nonneg (a b : L) : 0 ≤ ValuedLattice.rel a b := by
  have : ValuedLattice.val (a ⊓ b) ≤ ValuedLattice.val a := ValuedLattice.strict.monotone inf_le_left
  simp only [ValuedLattice.rel]; linarith

theorem ValuedLattice.rel_eq_zero_of_le {a b : L} (h : a ≤ b) : ValuedLattice.rel a b = 0 := by
  simp [ValuedLattice.rel, inf_eq_left.2 h]

end ValuedLatticeBasics

/-- `w560912 L` (M81685:13-20): an **L²-filtration** of the complete valued lattice `L`: a decreasing,
left-continuous `step : ℝ → L` from `⊤` (at `-∞`) to `⊥` (at `+∞`) with finite second moment, *measured against
`val ⊤`* on the negative side (not against `1`).  Field names = raw names except the two integrability fields
(`intPos` = `w143785`, `intNeg` = `w394606`). -/
@[ext] structure L2Filtration (L : Type*) [CompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  intPos : IntegrableOn (fun a => a * ValuedLattice.val (step a)) (Set.Ioi 0)
  intNeg : IntegrableOn (fun a => a * (totalMass L - ValuedLattice.val (step a))) (Set.Iio 0)

/-- `w023178` (M81685:22-28): the validity predicate for a step function. -/
structure IsL2Filtration {L : Type*} [CompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  intPos : IntegrableOn (fun a => a * ValuedLattice.val (step a)) (Set.Ioi 0)
  intNeg : IntegrableOn (fun a => a * (totalMass L - ValuedLattice.val (step a))) (Set.Iio 0)

namespace L2Filtration
variable {L : Type*} [CompleteValuedLattice L]

/-- `v376620` (M81685:32). -/
@[reducible] def ofValid (s : ℝ → L) (h : IsL2Filtration s) : L2Filtration L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.intPos, h.intNeg⟩

/-- `w567275` (M81685:33). -/
theorem isValid (x : L2Filtration L) : IsL2Filtration x.step :=
  ⟨x.anti, x.left, x.top, x.bot, x.intPos, x.intNeg⟩

/-- `w282760` (M81685:34): `∫ rel(x_a, y_{a-r}) da`. -/
def crossRank (x y : L2Filtration L) (r : ℝ) : ℝ := ∫ a, ValuedLattice.rel (x.step a) (y.step (a - r))

/-- `w823143` (M81685:35): the **L² distance**; the raw `MetricSpace` instance has `dist := w823143`
definitionally (`P/M53332:22,27`, proof `rfl`). -/
def l2dist (x y : L2Filtration L) : ℝ :=
  √(2 * ∫ r in Set.Ioi (0:ℝ), (crossRank x y r + crossRank y x r))

theorem crossRank_nonneg (x y : L2Filtration L) (r : ℝ) : 0 ≤ crossRank x y r :=
  integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _

theorem crossRank_self_of_pos (x : L2Filtration L) {r : ℝ} (hr : 0 < r) : crossRank x x r = 0 := by
  have : ∀ a, ValuedLattice.rel (x.step a) (x.step (a - r)) = 0 := fun a =>
    ValuedLattice.rel_eq_zero_of_le (x.anti (by linarith))
  simp [crossRank, this]

/-- raw `w878745` (M53332:17), new short proof. -/
theorem l2dist_self (x : L2Filtration L) : l2dist x x = 0 := by
  have h : Set.EqOn (fun r => crossRank x x r + crossRank x x r) (fun _ => (0:ℝ)) (Set.Ioi 0) :=
    fun r hr => by simp [crossRank_self_of_pos x (Set.mem_Ioi.1 hr)]
  simp [l2dist, setIntegral_congr_fun measurableSet_Ioi h]

/-- raw `w379937` (M53332:18), same proof. -/
theorem l2dist_comm (x y : L2Filtration L) : l2dist x y = l2dist y x := by
  simp only [l2dist, add_comm]

theorem l2dist_nonneg (x y : L2Filtration L) : 0 ≤ l2dist x y := Real.sqrt_nonneg _

/-! ### E.1 constant filtrations and `ℝ≥0`-scaling (M59505:18-31) -/

theorem val_le_totalMass (a : L) : ValuedLattice.val a ≤ totalMass L :=
  ValuedLattice.strict.monotone le_top

theorem val_nonneg' (a : L) : 0 ≤ ValuedLattice.val a := by
  have := ValuedLattice.strict.monotone (bot_le : (⊥ : L) ≤ a)
  rwa [CompleteValuedLattice.val_bot] at this

/-- integrability on `(0,∞)` for an antitone step function which is eventually `⊥`. -/
theorem integrableOn_pos_of_eventually_bot {step : ℝ → L} (hanti : Antitone step) (c : ℝ)
    (hc : ∀ a, c < a → step a = ⊥) :
    IntegrableOn (fun a => a * ValuedLattice.val (step a)) (Set.Ioi 0) := by
  set c' := max c 0
  have hmeas : Measurable fun a => a * ValuedLattice.val (step a) :=
    measurable_id.mul ((ValuedLattice.strict.monotone.comp_antitone hanti).measurable)
  have h1 : IntegrableOn (fun a => a * ValuedLattice.val (step a)) (Set.Ioc 0 c') := by
    refine Measure.integrableOn_of_bounded (M := c' * totalMass L) (by simp) hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun a ha => ?_)
    have h0 := val_nonneg' (step a)
    have h1 := val_le_totalMass (step a)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1.le h0)]
    exact mul_le_mul ha.2 h1 h0 (le_max_right _ _)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => ?_
  have hca : c' < a := by
    by_contra h; exact ha.2 ⟨ha.1, not_lt.1 h⟩
  rw [hc a (lt_of_le_of_lt (le_max_left _ _) hca), CompleteValuedLattice.val_bot, mul_zero]

/-- integrability on `(-∞,0)` for an antitone step function which is `⊤` far to the left. -/
theorem integrableOn_neg_of_eventually_top {step : ℝ → L} (hanti : Antitone step) (c : ℝ)
    (hc : ∀ a, a < c → step a = ⊤) :
    IntegrableOn (fun a => a * (totalMass L - ValuedLattice.val (step a))) (Set.Iio 0) := by
  set c' := min c 0
  have hmeas : Measurable fun a => a * (totalMass L - ValuedLattice.val (step a)) :=
    measurable_id.mul (measurable_const.sub ((ValuedLattice.strict.monotone.comp_antitone hanti).measurable))
  have h1 : IntegrableOn (fun a => a * (totalMass L - ValuedLattice.val (step a))) (Set.Ico c' 0) := by
    refine Measure.integrableOn_of_bounded (M := (-c') * totalMass L) (by simp) hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun a ha => ?_)
    have h0 := val_nonneg' (step a)
    have h1 := val_le_totalMass (step a)
    have hm : 0 ≤ totalMass L := le_trans h0 h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha.2, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith [ha.1]) (by linarith) (by linarith) (by linarith [ha.1, min_le_right c 0])
  refine h1.of_forall_sdiff_eq_zero measurableSet_Iio fun a ha => ?_
  have hca : a < c' := by
    by_contra h; exact ha.2 ⟨not_lt.1 h, ha.1⟩
  have : step a = ⊤ := hc a (lt_of_lt_of_le hca (min_le_left _ _))
  rw [this]; simp [totalMass]

/-- `w121640` (M59505:18). -/
theorem isL2Filtration_const (c : ℝ) : IsL2Filtration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  have anti : Antitone fun a : ℝ => (if a ≤ c then ⊤ else ⊥ : L) := by
    intro a b hab
    by_cases hb : b ≤ c
    · simp [hb, hab.trans hb]
    · simp [hb]
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases ha : a ≤ c
    · rw [ite_eq_left ha]
      exact (iInf_eq_top.2 fun b => iInf_eq_top.2 fun hb => ite_eq_left ((le_of_lt hb).trans ha)).symm
    · rw [ite_eq_right ha]
      refine (eq_bot_iff.2 (iInf₂_le_of_le ((c + a) / 2) ?_ ?_)).symm
      · show (c + a) / 2 < a
        linarith [not_le.1 ha]
      · rw [ite_eq_right (by linarith [not_le.1 ha])]
  · exact eq_top_iff.2 (le_iSup_of_le c (by simp))
  · exact eq_bot_iff.2 (iInf_le_of_le (c + 1) (by rw [ite_eq_right (by linarith)]))
  · exact integrableOn_pos_of_eventually_bot anti c fun a ha => ite_eq_right (not_le.2 ha)
  · exact integrableOn_neg_of_eventually_top anti c fun a ha => ite_eq_left ha.le

/-- `const c` (M59505:19): the Dirac filtration at `c`; `const 0` is the zero of `M.F` (M44585:26,33). -/
def const (c : ℝ) : L2Filtration L := ofValid _ (isL2Filtration_const c)

/-- validity of `a ↦ x.step (a / t)` for `t > 0` (raw `w658596.w191469`; new proof). -/
theorem isL2Filtration_comp_div (x : L2Filtration L) {t : ℝ} (ht : 0 < t) :
    IsL2Filtration fun a => x.step (a / t) := by
  have hsurj : Function.Surjective fun a : ℝ => a / t := fun b => ⟨b * t, by field_simp⟩
  refine ⟨fun a b hab => x.anti ((div_le_div_iff_of_pos_right ht).2 hab), fun a => ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact le_iInf₂ fun b hb => x.anti ((div_le_div_iff_of_pos_right ht).2 (le_of_lt hb))
    · rw [x.left (a / t)]
      refine le_iInf₂ fun b' hb' => iInf₂_le_of_le (b' * t) ?_ (le_of_eq ?_)
      · exact (lt_div_iff₀ ht).1 hb'
      · rw [mul_div_cancel_right₀ b' ht.ne']
  · rw [hsurj.iSup_comp x.step]; exact x.top
  · rw [hsurj.iInf_comp x.step]; exact x.bot
  · have h1 : Integrable ((Set.Ioi 0).indicator fun a => a * ValuedLattice.val (x.step a)) :=
      (integrable_indicator_iff measurableSet_Ioi).2 x.intPos
    have h2 := (h1.comp_div ht.ne').const_mul t
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h2.congr (Eventually.of_forall fun a => ?_)
    by_cases ha : 0 < a
    · have hat : 0 < a / t := div_pos ha ht
      simp only [Set.indicator_of_mem (Set.mem_Ioi.2 ha), Set.indicator_of_mem (Set.mem_Ioi.2 hat)]
      field_simp
    · have hat : ¬ 0 < a / t := fun h => ha ((div_pos_iff_of_pos_right ht).1 h)
      simp only [Set.indicator_of_notMem (fun h => ha (Set.mem_Ioi.1 h)),
        Set.indicator_of_notMem (fun h => hat (Set.mem_Ioi.1 h)), mul_zero]
  · have h1 : Integrable ((Set.Iio 0).indicator fun a => a * (totalMass L - ValuedLattice.val (x.step a))) :=
      (integrable_indicator_iff measurableSet_Iio).2 x.intNeg
    have h2 := (h1.comp_div ht.ne').const_mul t
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine h2.congr (Eventually.of_forall fun a => ?_)
    by_cases ha : a < 0
    · have hat : a / t < 0 := div_neg_of_neg_of_pos ha ht
      simp only [Set.indicator_of_mem (Set.mem_Iio.2 ha), Set.indicator_of_mem (Set.mem_Iio.2 hat)]
      field_simp
    · have hat : ¬ a / t < 0 := fun h => ha (by
        have := (div_neg_iff.1 h); rcases this with h' | h'
        · linarith [h'.2]
        · exact h'.1)
      simp only [Set.indicator_of_notMem (fun h => ha (Set.mem_Iio.1 h)),
        Set.indicator_of_notMem (fun h => hat (Set.mem_Iio.1 h)), mul_zero]

/-- `w778089` (M59505:25-29). -/
theorem isL2Filtration_smul (t : ℝ≥0) (x : L2Filtration L) :
    IsL2Filtration fun a => if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : L2Filtration L).isValid
  · simpa only [ht, ite_false] using isL2Filtration_comp_div x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))

/-- `v563462` (M59505:30-31): the `ℝ≥0`-action `t • x` on `M.F` (raw `v050755 : t • x = v563462 t x := rfl`,
M44585:34). -/
def smul (t : ℝ≥0) (x : L2Filtration L) : L2Filtration L :=
  ofValid (fun a => if t = 0 then (const 0 : L2Filtration L).step a else x.step (a / t)) (isL2Filtration_smul t x)

/-- raw `w927538` (M44585:36). -/
theorem smul_step {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (a : ℝ) : (smul t x).step a = x.step (a / t) :=
  ite_eq_right ht

/-- raw `w276333` (M44585:21). -/
theorem smul_zero_eq (x : L2Filtration L) : smul 0 x = const 0 := by
  ext a; simp [smul]

/-- raw `w955736` (M44585:19). -/
theorem one_smul (x : L2Filtration L) : smul 1 x = x := by
  ext a; simp [smul]

end L2Filtration

/-! ### E.2 geodesic points, midpoints, `⊞₂` (M44698, M08252:17-21, M70436:23-24)

The raw `w281695 x y t := (w838677 x y t).choose` where `w838677 : ∃ p, t ∈ [0,1] → ∀ z, dist z p ^ 2 ≤ …` is an
*archive theorem* (CAT(0)-type existence, `w372068.w685202`). We define the same point by a `dite` on the
*identical* predicate; `geodesicPt_eq_choose` shows it **equals** the raw `Classical.choose` term whenever the
existence statement holds (which is the archive's theorem). No metric axiom is needed for this. -/

/-- the semi-parallelogram/geodesic inequality of `w838677` (M08252:17-18). -/
def GeodesicIneq {α : Type*} (d : α → α → ℝ) (x y : α) (t : ℝ) (p : α) : Prop :=
  t ∈ Set.Icc (0:ℝ) 1 → ∀ z, d z p ^ 2 ≤ (1 - t) * d z x ^ 2 + t * d z y ^ 2 - t * (1 - t) * d x y ^ 2

open Classical in
/-- `v767560.w281695` (M08252:20). -/
def geodesicPt {α : Type*} (d : α → α → ℝ) (x y : α) (t : ℝ) : α :=
  if h : ∃ p, GeodesicIneq d x y t p then h.choose else x

theorem geodesicPt_eq_choose {α : Type*} (d : α → α → ℝ) (x y : α) (t : ℝ) (h : ∃ p, GeodesicIneq d x y t p) :
    geodesicPt d x y t = h.choose := dite_eq_left h

/-- in a metric space the `t = 1/2` point is **unique**, so `mid` is choice-independent. -/
theorem geodesicIneq_half_unique {α : Type*} [MetricSpace α] {x y p p' : α}
    (hp : GeodesicIneq dist x y (1/2) p) (hp' : GeodesicIneq dist x y (1/2) p') : p = p' := by
  have ht : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx := hp ht x
  have hy := hp ht y
  have hpp := hp' ht p
  have e1 : dist x p = dist p x := dist_comm _ _
  have e2 : dist y p = dist p y := dist_comm _ _
  have e3 : dist y x = dist x y := dist_comm _ _
  simp only [dist_self, e1, e2, e3] at hx hy hpp
  have h2 : dist p p' ^ 2 ≤ 0 := by nlinarith
  have h0 : dist p p' = 0 := by nlinarith [dist_nonneg (x := p) (y := p')]
  exact dist_eq_zero.1 h0

namespace L2Filtration
variable {L : Type*} [CompleteValuedLattice L]

/-- `v767560.mid` on `M.F` (M08252:21). -/
def mid (x y : L2Filtration L) : L2Filtration L := geodesicPt l2dist x y (1/2)

/-- `w903466.box` = `x ⊞₂ y := (2:ℝ≥0) • mid x y` (M70436:23-24). -/
def box (x y : L2Filtration L) : L2Filtration L := smul 2 (mid x y)

@[inherit_doc] scoped infixl:65 " ⊞₂ " => box

end L2Filtration

/-- `w322504.F` (M96269:50): the L²-filtrations of the rank lattice `M.Sub Unit`. -/
abbrev RankedModuleSpace.F {R : Type} [CommRing R] (M : RankedModuleSpace.{u} R) : Type u :=
  L2Filtration (M.Sub Unit)

/-! ### E.3 metric notions phrased through an explicit distance function

`Continuous`/`IsClosed` for the raw metric instances (`dist := w823143`, resp. `dist := w559117`) are equivalent
(by `Metric.continuous_iff`, `Metric.mem_closure_iff`) to the following ε-δ statements, proved below for an
arbitrary `MetricSpace` (so they are faithful whenever the archive's metric-axiom theorems hold). -/

def MetricContinuous {α β : Type*} (dα : α → α → ℝ) (dβ : β → β → ℝ) (f : α → β) : Prop :=
  ∀ b, ∀ ε > 0, ∃ δ > 0, ∀ a, dα a b < δ → dβ (f a) (f b) < ε

def MetricClosed {α : Type*} (d : α → α → ℝ) (K : Set α) : Prop :=
  ∀ x, (∀ ε > 0, ∃ b ∈ K, d x b < ε) → x ∈ K

theorem metricContinuous_iff {α β : Type*} [MetricSpace α] [MetricSpace β] (f : α → β) :
    MetricContinuous dist dist f ↔ Continuous f := Metric.continuous_iff.symm

theorem metricClosed_iff {α : Type*} [MetricSpace α] (K : Set α) : MetricClosed dist K ↔ IsClosed K := by
  rw [← closure_subset_iff_isClosed]
  exact ⟨fun h x hx => h x (Metric.mem_closure_iff.1 hx), fun h x hx => h (Metric.mem_closure_iff.2 hx)⟩

/-- `w248633` (M08252:28-31): closed, geodesically convex, nonempty. -/
structure MetricConvexBody {α : Type*} (d : α → α → ℝ) (K : Set α) : Prop where
  closed : MetricClosed d K
  convex : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geodesicPt d x y t ∈ K   -- `w258758`
  ne : K.Nonempty

/-- redundancy helper: `Set.univ` is always a convex body (used for `v746865.w174101`). -/
theorem MetricConvexBody.univ {α : Type*} [Nonempty α] (d : α → α → ℝ) : MetricConvexBody d Set.univ :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, Set.univ_nonempty⟩

/-! ## F. Configurations, partitions, partition-filtrations (M64137:13-98, M85227:21-46, M73749:225-263) -/

/-- `w855532` (M64137:13-15): an alphabet-size function with all sizes `≥ 2`. -/
class SizedAlphabet (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

/-- `w656522` (M64137:17-19): the binary alphabet on `ℕ` (sizes `2`). -/
def BinAlphabet : Type := ℕ
instance : DecidableEq BinAlphabet := inferInstanceAs (DecidableEq ℕ)
instance : SizedAlphabet BinAlphabet := ⟨fun _ => 2, fun _ => le_rfl⟩

/-- `v642603` (M64137:21-23): the alphabet `ℕ × ℕ` with `size (k, m) = k + 2`. -/
def GridAlphabet : Type := ℕ × ℕ
instance : DecidableEq GridAlphabet := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : SizedAlphabet GridAlphabet := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

section Configurations
variable (N : Type) [SizedAlphabet N] [DecidableEq N]

/-- `v257026` (M64137:27): configurations `Ω = ∏_n Fin (size n)`. -/
abbrev Config : Type := (n : N) → Fin (SizedAlphabet.size n)

/-- `v973332` (M64137:29): partitions (= setoids) of `Ω`.  Mathlib order: `⊥` = discrete (full information),
`⊤` = trivial (no information), `⊔` = coarser common partition (= σ-algebra intersection). -/
abbrev Partition : Type := Setoid (Config N)

variable {N}

instance (n : N) : NeZero (SizedAlphabet.size n) := ⟨by have := SizedAlphabet.two_le n; omega⟩

/-- `w253013 I` (M64137:35): `ω ~ ω'` iff they agree on the finite block `I`. -/
def blockKer (I : Finset N) : Partition N := Setoid.ker fun (ω : Config N) (n : I) => ω n

/-- `v187697 I` (M64137:37): `ω ~ ω'` iff they agree outside `I`. -/
def outsideKer (I : Finset N) : Partition N := Setoid.ker fun (ω : Config N) (n : {n // n ∉ I}) => ω n

/-- `v973332.w662836` (M64137:39): `Y` is determined by the coordinates in `I`. -/
def Partition.IsDetermined (Y : Partition N) (I : Finset N) : Prop := blockKer I ≤ Y

/-- `Renaming` (M64137:41-42). -/
def Renaming (g : Equiv.Perm (Config N)) (I : Finset N) : Prop :=
  (∀ ω, (outsideKer I) (g ω) ω) ∧ ∀ ω ω', (blockKer I) ω ω' → (blockKer I) (g ω) (g ω')

/-- `w663204` (M64137:44): `g` renames *some* finite block. -/
def IsLocalPerm (g : Equiv.Perm (Config N)) : Prop := ∃ I, Renaming g I

/-- `v973332.move` (M64137:46). -/
def Partition.move (g : Equiv.Perm (Config N)) (Y : Partition N) : Partition N := Setoid.comap g.symm Y

/-- `v973109` (M64137:48-49): extension by zero of a block configuration. -/
def zeroExtend (I : Finset N) (a : (n : I) → Fin (SizedAlphabet.size (n : N))) : Config N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
/-- `w536605` (M64137:51-55): **Shannon entropy in nats** of the partition `Y` restricted to the
zero-extended `I`-slice, `𝔼_a[-log dens{b | Y (0⊕a) (0⊕b)}]`; positive sign, no normalisation. -/
def blockEntropy (I : Finset N) (Y : Partition N) : ℝ :=
  𝔼 a : (n : I) → Fin (SizedAlphabet.size (n : N)),
    -Real.log (Finset.dens (Finset.univ.filter fun b : (n : I) → Fin (SizedAlphabet.size (n : N)) =>
      Y (zeroExtend I a) (zeroExtend I b)) : ℝ)

theorem blockKer_iff {I : Finset N} {ω ω' : Config N} : blockKer I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [blockKer, Setoid.ker_def, funext_iff]
  exact ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩

theorem outsideKer_iff {I : Finset N} {ω ω' : Config N} : outsideKer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [outsideKer, Setoid.ker_def, funext_iff]
  exact ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩

/-- sanity (raw `w482438`, M73749:24): block entropy is nonnegative (new direct proof). -/
theorem blockEntropy_nonneg (I : Finset N) (Y : Partition N) : 0 ≤ blockEntropy I Y := by
  classical
  unfold blockEntropy
  refine Finset.expect_nonneg fun a _ => ?_
  have hle : (Finset.dens (Finset.univ.filter fun b : (n : I) → Fin (SizedAlphabet.size (n : N)) =>
      Y (zeroExtend I a) (zeroExtend I b)) : ℝ) ≤ 1 := by
    exact_mod_cast Finset.dens_le_one
  have hpos : (0 : ℝ) ≤ (Finset.dens (Finset.univ.filter fun b : (n : I) → Fin (SizedAlphabet.size (n : N)) =>
      Y (zeroExtend I a) (zeroExtend I b)) : ℝ) := by positivity
  have := Real.log_nonpos hpos hle
  convert neg_nonneg.2 this using 2

/-! ### F.1 renamings form a subgroup (M85227:21-46; `inv` = raw `w225091.w956492`, new proof) -/

theorem Renaming.one (I : Finset N) : Renaming (1 : Equiv.Perm (Config N)) I :=
  ⟨fun _ => (outsideKer I).refl' _, fun _ _ h => h⟩

theorem Renaming.mul {g h : Equiv.Perm (Config N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (outsideKer I).trans' (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩

theorem Renaming.mono {g : Equiv.Perm (Config N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := by
  refine ⟨fun ω => outsideKer_iff.2 fun n hn => outsideKer_iff.1 (h.1 ω) n (fun hI => hn (le hI)), ?_⟩
  intro ω ω' e
  have eI : blockKer I ω ω' := blockKer_iff.2 fun n hn => blockKer_iff.1 e n (le hn)
  refine blockKer_iff.2 fun n hn => ?_
  by_cases hI : n ∈ I
  · exact blockKer_iff.1 (h.2 ω ω' eI) n hI
  · rw [outsideKer_iff.1 (h.1 ω) n hI, outsideKer_iff.1 (h.1 ω') n hI]
    exact blockKer_iff.1 e n hn

theorem Renaming.inv {g : Equiv.Perm (Config N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I := by
  classical
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (g⁻¹ ω)
    rw [show g (g⁻¹ ω) = ω from (Equiv.eq_symm_apply g).mp rfl] at this
    exact (outsideKer I).symm' this
  · set η := g⁻¹ ω
    set η' := g⁻¹ ω'
    -- patch: `η` on `I`, `η'` outside `I`
    let θ : Config N := fun n => if n ∈ I then η n else η' n
    have hθI : blockKer I θ η := blockKer_iff.2 fun n hn => by simp [θ, hn]
    have hθO : outsideKer I θ η' := outsideKer_iff.2 fun n hn => by simp [θ, hn]
    have hgη : g η = ω := (Equiv.eq_symm_apply g).mp rfl
    have hgη' : g η' = ω' := (Equiv.eq_symm_apply g).mp rfl
    have h1 : blockKer I (g θ) (g η') := by
      have := hg.2 θ η hθI
      rw [hgη] at this
      rw [hgη']
      exact (blockKer I).trans' this e
    have h2 : outsideKer I (g θ) (g η') :=
      (outsideKer I).trans' (hg.1 θ) ((outsideKer I).trans' hθO ((outsideKer I).symm' (hg.1 η')))
    have hθ : θ = η' := by
      apply g.injective
      funext n
      by_cases hn : n ∈ I
      · exact blockKer_iff.1 h1 n hn
      · exact outsideKer_iff.1 h2 n hn
    refine blockKer_iff.2 fun n hn => ?_
    have := congrFun hθ n
    simp only [θ, hn, ite_true] at this
    exact this

theorem IsLocalPerm.mul {g h : Equiv.Perm (Config N)} (hg : IsLocalPerm g) (hh : IsLocalPerm h) :
    IsLocalPerm (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hJ⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJ.mono Finset.subset_union_right)⟩

variable (N) in
/-- `w354531 N` (M85227:42-46): the group of **finitary configuration permutations** (each renames some finite
block `I`: preserves the outside coordinates and maps `I`-cylinders to `I`-cylinders).  These are *not*
coordinate permutations. -/
def localPerms : Subgroup (Equiv.Perm (Config N)) where
  carrier := {g | IsLocalPerm g}
  mul_mem' := IsLocalPerm.mul
  one_mem' := ⟨∅, Renaming.one ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.inv⟩

end Configurations

/-- `w142571 N` (M64137:57): a **partition-filtration** is *just* a function `ℝ → Setoid Ω`; all regularity
(monotone, finitely many values, left-continuity, `⊥`/`⊤` attained, locality) lives in `IsLocal` (`w892331`). -/
abbrev PartitionFiltration (N : Type) [SizedAlphabet N] : Type := ℝ → Setoid ((n : N) → Fin (SizedAlphabet.size n))

namespace PartitionFiltration
variable {N : Type} [SizedAlphabet N] [DecidableEq N]

/-- `v377247` (M64137:61): `x_t ⊔ F_I`. -/
def withBlock (x : PartitionFiltration N) (I : Finset N) (t : ℝ) : Partition N := x t ⊔ blockKer I

/-- `w892331` (M64137:63-70): `x` is an `I`-local admissible partition-filtration. -/
structure IsLocal (x : PartitionFiltration N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → Partition.IsDetermined (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.withBlock I t ⊓ outsideKer I

/-- `v818032` (M64137:72). -/
def IsAdmissible (x : PartitionFiltration N) : Prop := ∃ I, x.IsLocal I

/-- `w142571.v887503` (M64137:73) — *a `Prop`; not the point-type structure `v887503` of M31031*. -/
def IsAdmissiblePos (x : PartitionFiltration N) : Prop := x.IsAdmissible ∧ ∀ t ≤ 0, x t = ⊥

/-- `w142571.F` (M64137:75): the filtration `⊥ | Y on (0,1] | ⊤`. -/
def ofPartition (Y : Partition N) : PartitionFiltration N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤

/-- `w747705` (M64137:76-77). -/
def w747705 (Y : Partition N) (I : Finset N) : PartitionFiltration N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ outsideKer I else ⊤

/-- `v665726` (M64137:78): `F ⊤` (mapped to `0 ∈ M.F`, raw `w646749`). -/
def zeroFiltration : PartitionFiltration N := ofPartition ⊤

/-- `w142571.v563462` (M64137:79): reparametrisation `t ↦ x(t/ξ)` (*real* `ξ`). -/
def rescale (ξ : ℝ) (x : PartitionFiltration N) : PartitionFiltration N := fun t => x (t / ξ)

/-- `w142571.add` (M64137:80-81): `⊔` on `t ≤ 0`, `⊓` on `t > 0`. -/
def add (x x' : PartitionFiltration N) : PartitionFiltration N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t

/-- `w142571.move` (M64137:82). -/
def move (g : Equiv.Perm (Config N)) (x : PartitionFiltration N) : PartitionFiltration N :=
  fun t => Partition.move g (x t)

/-- `w142571.lift` (M64137:83-84). -/
def lift (ϱ : ℝ) (I : Finset N) (x : PartitionFiltration N) : PartitionFiltration N :=
  fun t => if t ≤ 0 then x.withBlock I (t - ϱ) ⊓ outsideKer I else x.withBlock I (t - ϱ)

/-- `w882850` (M64137:86-87): `x, x'` are `I`-local and their `I`-saturations are totally ordered (nested). -/
def Compatible (I : Finset N) (x x' : PartitionFiltration N) : Prop :=
  x.IsLocal I ∧ x'.IsLocal I ∧ ∀ s t, x.withBlock I s ≤ x'.withBlock I t ∨ x'.withBlock I t ≤ x.withBlock I s

/-- `v538031` (M64137:89-90): entropy quantile `sup {t | h ≤ H_I(x_t ⊔ F_I)}`. -/
def quantile (x : PartitionFiltration N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ blockEntropy I (x.withBlock I t)}

/-- `w401833` (M64137:92-93): the **Gram pairing** `∫_0^{H_I(F_I)} q_x q_{x'}`. -/
def gram (I : Finset N) (x x' : PartitionFiltration N) : ℝ :=
  ∫ h in (0 : ℝ)..blockEntropy I (blockKer I), x.quantile I h * x'.quantile I h

/-- `w368385` (M64137:95-96). -/
def gramDist (I : Finset N) (x x' : PartitionFiltration N) : ℝ :=
  √(∫ h in (0 : ℝ)..blockEntropy I (blockKer I), (x.quantile I h - x'.quantile I h) ^ 2)

end PartitionFiltration

namespace PartitionFiltration

/-- `w849374` (M73749:225): `foldr add v665726`. -/
def foldAdd (l : List (PartitionFiltration GridAlphabet)) : PartitionFiltration GridAlphabet :=
  l.foldr PartitionFiltration.add PartitionFiltration.zeroFiltration

end PartitionFiltration

/-- `w895936 m` (M73749:250-259): CLT block data: `m` disjoint blocks `I_j`, multiplicities `q_j > 0`, renamings
`g_{jk} ∈ localPerms` carrying `I_j` onto pairwise disjoint copies `I'_{jk}` (both `F_I` and its complement). -/
structure CLTBlockData (m : ℕ) where
  I : Fin m → Finset GridAlphabet
  disjoint : Pairwise fun j j' => Disjoint (I j) (I j')                                  -- `w821279`
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → localPerms GridAlphabet
  I' : ∀ j, Fin (q j) → Finset GridAlphabet
  moveBlock : ∀ j k, Partition.move (g j k).1 (blockKer (I j)) = blockKer (I' j k)         -- `w727026`
  moveOutside : ∀ j k, Partition.move (g j k).1 (outsideKer (I j)) = outsideKer (I' j k)   -- `w249021`
  disjoint' : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)      -- `w038914`

/-- `w895936.pow` (M73749:261-263): per block `j`, add the `q_j` renamed copies and rescale by `1/√q_j`, then add
over blocks.  (The CLT normalisation is *per block*, across the `κ` variables `x i`.) -/
def CLTBlockData.pow {m : ℕ} (c : CLTBlockData m) (x : Fin m → PartitionFiltration GridAlphabet) :
    PartitionFiltration GridAlphabet :=
  PartitionFiltration.foldAdd (List.ofFn fun j =>
    (PartitionFiltration.foldAdd (List.ofFn fun k => (x j).move (c.g j k).1)).rescale (1 / √(c.q j)))

/-! ### F.2 Gaussian law and transport plans (M64137:136-200) -/

/-- `w585380` (M64137:198-200): `P(a ≤ p Z₁ ∧ b ≤ q Z₁ + r Z₂)` for independent standard Gaussians. -/
def gaussianLaw (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

/-- sanity: the degenerate law `p = q = r = 0` is the indicator of `a ≤ 0 ∧ b ≤ 0`. -/
theorem gaussianLaw_zero (a b : ℝ) : gaussianLaw 0 0 0 a b = if a ≤ 0 ∧ b ≤ 0 then 1 else 0 := by
  unfold gaussianLaw
  by_cases h : a ≤ 0 ∧ b ≤ 0
  · rw [ite_eq_left h]
    have : {z : ℝ × ℝ | a ≤ 0 * z.1 ∧ b ≤ 0 * z.1 + 0 * z.2} = Set.univ := by
      ext z; simp [h.1, h.2]
    rw [this]; simp
  · rw [ite_eq_right h]
    have : {z : ℝ × ℝ | a ≤ 0 * z.1 ∧ b ≤ 0 * z.1 + 0 * z.2} = ∅ := by
      ext z; simp only [zero_mul, add_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact h
    rw [this]; simp

/-- `w492976` (M64137:138-143): `w` is a transport plan supported on `supp v`, rows summing to `1`,
columns to `sh`. -/
structure TransportPlan {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

/-- `w082968` (M64137:145-147): `Σ_{j,i} (w log|v| + negMulLog w)`. -/
def transportEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

/-- sign check: `w082968 = Σ w log|v| − Σ w log w` (the coordinator's sign is right). -/
theorem transportEntropy_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ ℝ) :
    transportEntropy v w = ∑ j, ∑ i, w j i * Real.log |(v j i : ℝ)| - ∑ j, ∑ i, w j i * Real.log (w j i) := by
  unfold transportEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.negMulLog]; ring

/-! ## G. Product sub-systems, Gram law, and the local Gaussian space `w058570` (M52415:50-54, M17294, M35644) -/

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}

/-- raw `v884146`: finite infima stay in `D`. -/
theorem iInf_mem' {ι J : Type} [Fintype ι] [Fintype J] (f : J → Submodule R (ι → M.W)) (h : ∀ j, f j ∈ M.D ι) :
    (⨅ j, f j) ∈ M.D ι := by
  classical
  have : ∀ s : Finset J, s.inf f ∈ M.D ι := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using M.top_mem ι
    | insert a s _ ih => simpa [Finset.inf_insert] using M.inf_mem (h a) ih
  simpa [Finset.inf_univ_eq_iInf] using this Finset.univ

/-- raw `w760036` (M52415:50-52). -/
theorem prodFamily_mem {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) := by
  classical
  refine iInf_mem' _ fun j => ?_
  have := M.comap_mem (fun (i : ι) (p : ι × J) => if p = (i, j) then (1 : R) else 0) (A j).2
  convert this using 1
  ext x; simp [matAct, LinearMap.funLeft]; rfl

/-- `Sub.v361912` (M52415:53-54): `{x ∈ W^{ι×J} | ∀ j, x(·, j) ∈ A_j}`. -/
def Sub.prodFamily {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), prodFamily_mem A⟩

open Classical in
/-- `v747052.Sub.w668941` (M17294:14-18): the **tensor product** `S ⊗ T ⊆ W^{ι×κ}`. -/
def Sub.tensor {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (Sub.prodFamily fun _ : κ => S) ⊓
    (Sub.prodFamily fun _ : ι => T).comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

end SubmoduleSystem

section GaussianLaws
variable {N : Type} [SizedAlphabet N] [DecidableEq N] {K : Type} [Field K]

/-- `w104239` (M17294:22-24): the sub-module presented by an integer matrix `v` and generators `U`:
`⨆_i v_{·i} U_i ⊆ W^ρ`. -/
def presentSub {M : RankedModuleSpace.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, SubmoduleSystem.Sub.colMul (fun j => (v j i : K)) (U i)

/-- `w911996 N ρ κ` (M64137:100-103): a presentation datum `(v, x, β)`.
(`w473935 N` at M64137:136 is the functional type `∀ {ρ κ}, Presentation N ρ κ → ℝ`, used by `degreeFunctional`.) -/
structure Presentation (N : Type) [SizedAlphabet N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → PartitionFiltration N
  β : κ → ℝ

open Classical in
/-- `w445076` (M17294:26-32): the degree functional `J_F(s) = ∫ (val(⨆ v U_b) − |ρ|·1_{b<0}) db`. -/
def degreeFunctional {M : RankedModuleSpace.{u} K} (F : PartitionFiltration N → M.F) :
    ∀ {ρ κ : Type}, Presentation N ρ κ → ℝ := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (M.val (presentSub s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

/-- `w127576` (M17294:34-36): rank-lattice elements coming from `I`-local filtrations. -/
def localGens {M : RankedModuleSpace.{u} K} (Q : PartitionFiltration N → Prop) (F : PartitionFiltration N → M.F)
    (I : Finset N) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.IsLocal I ∧ U = (F x).step a}

/-- `w313321` (M17294:38-41): **product law** — sub-modules generated from disjoint blocks have multiplicative
ranks under `⊗`. -/
def ProductLaw {M : RankedModuleSpace.{u} K} (Q : PartitionFiltration N → Prop) (F : PartitionFiltration N → M.F) :
    Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), SubmoduleSystem.Generated (localGens Q F I) ι S →
    SubmoduleSystem.Generated (localGens Q F I') κ T → M.val (S.tensor T) = M.val S * M.val T

/-- `w159699` (M17294:43-47): **Gram law** — for *compatible* (nested) pairs, the joint rank law is the bivariate
Gaussian law with Gram matrix given by `w401833`. -/
def GramLaw {M : RankedModuleSpace.{u} K} (Q : PartitionFiltration N → Prop) (F : PartitionFiltration N → M.F) :
    Prop :=
  ∀ (I : Finset N) (x x' : PartitionFiltration N), Q x → Q x' → PartitionFiltration.Compatible I x x' →
    ∀ p q r : ℝ, p ^ 2 = PartitionFiltration.gram I x x → p * q = PartitionFiltration.gram I x x' →
    q ^ 2 + r ^ 2 = PartitionFiltration.gram I x' x' →
    ∀ a b, M.val ((F x).step a ⊓ (F x').step b) = gaussianLaw p q r a b

end GaussianLaws

/-- `w058570 K` (M35644:23-42 in project-11; M35644:22-41 in project-zeros): **local Gaussian continuous-rank
space** over the field `K`.  Human names ↔ raw: `act_val` = `w610832`, `act_F` = `w844495`,
`liftIsometry` = `w453896`; all others keep the raw name.  `smul`/`box`/`l2dist` are the raw `•`/`⊞₂`/`dist`
on `M.F` (see section E). -/
structure LocalGaussianSpace (K : Type) [Field K] where
  M : RankedModuleSpace.{0} K
  mass : M.mass = 1
  F : PartitionFiltration GridAlphabet → M.F
  act : SubmoduleSystem.GroupAction (localPerms GridAlphabet) M.toSubmoduleSystem
  act_val : ∀ g ι [Fintype ι] (S : M.Sub ι), M.val ((act.hom g).app ι S) = M.val S
  act_F : ∀ (g : localPerms GridAlphabet) (x : PartitionFiltration GridAlphabet) a, x.IsAdmissible →
    (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : GramLaw PartitionFiltration.IsAdmissible F
  normal : ∀ x x' : PartitionFiltration GridAlphabet, x.IsAdmissible → x'.IsAdmissible → ∃ p q r, ∀ a b,
    M.val ((F x).step a ⊓ (F x').step b) = gaussianLaw p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionFiltration GridAlphabet), ξ ≠ 0 → x.IsAdmissible →
    F (x.rescale ξ) = L2Filtration.smul ξ (F x)
  add : ∀ I I' (x x' : PartitionFiltration GridAlphabet), x.IsLocal I → x'.IsLocal I' → Disjoint I I' →
    F (x.add x') = L2Filtration.box (F x) (F x')
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionFiltration GridAlphabet), x.IsLocal I →
    F (x.lift ϱ I) = L2Filtration.box (L2Filtration.smul ϱ (F (PartitionFiltration.ofPartition (blockKer I)))) (F x)
  liftIsometry : ∀ (ϱ : ℝ≥0) I (x x' : PartitionFiltration GridAlphabet), x.IsLocal I → x'.IsLocal I →
    L2Filtration.l2dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = L2Filtration.l2dist (F x) (F x')
  power : ∀ {m} (c : CLTBlockData m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionFiltration GridAlphabet) (a : κ → ℝ), (∀ i j, (x i j).IsLocal (c.I j)) →
    M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i)
        ((F (PartitionFiltration.foldAdd (List.ofFn (x i)))).step (a i)))

namespace LocalGaussianSpace
variable {K : Type} [Field K] (A : LocalGaussianSpace K)

/-- `v160903` (M35644:69): generators `{(F x)_a | x admissible}`. -/
def gens : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionFiltration.IsAdmissible x ∧ U = (A.F x).step a}

/-- `w058570.v968609` (M35644:70): sub-modules generated by `gens` under `⊥, ⊓, ⊔, map, comap`. -/
def IsGenerated {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.Generated (M := A.M.toSubmoduleSystem) A.gens ι S

/-- redundancy: the `mass` axiom is exactly `totalMass (M.Sub Unit) = 1` (`= w877358.w136977` for `𝔏 = M.Sub Unit`). -/
theorem totalMass_eq_one : totalMass (A.M.Sub Unit) = 1 := A.mass

end LocalGaussianSpace

/-! ## H. Integral lattices: `w738040` (M24585), point type `v887503` (M31031), `v556251` (M52314),
`v556251.w696799` (M21712), `w877358` (M18843) -/

/-- `w738040 R` (M24585:15-40): a strict complete ranked system with a base lattice `o`, a family of
"lattice" sublattices `L ι ∋ o^ι` closed under the matrix operations, and an order-isomorphic `ℝ`-action
`shift` raising the signed degree by `s·|ι|`.  Field names: raw except `pow_mem` = `w217317`,
`inf_comap_mem` = `w911396`, `map_sup_mem` = `w429455`, `extSum_mem` = `w529293`, `shift_rel` = `w067730`,
`shift_base` = `w415033`, `shift_map_sup` = `w939556`, `shift_inf_comap` = `w050510`, `shift_inv` = `w000929`,
`shift_extSum` = `w131193`. -/
structure IntegralLatticeSystem (R : Type) [CommRing R] extends StrictRankedSystem.{u} R where
  o : toSubmoduleSystem.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleSystem.Sub ι)
  pow_mem : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.comap t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap s ∈ L κ
  extSum_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.extSum B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toSubmoduleSystem.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  shift_rel : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  shift_base : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, pow_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, pow_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_map_sup : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  shift_inf_comap : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap t
  shift_inv : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap s
  shift_extSum : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, extSum_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.extSum (shift r κ B).1

namespace IntegralLatticeSystem
variable {R : Type} [CommRing R] (N : IntegralLatticeSystem.{u} R)

abbrev Sub (ι : Type) := N.toSubmoduleSystem.Sub ι

/-- `w738040.w907786` (M24585:44-45): **signed degree** `rel(A, o^ι) − rel(o^ι, A)`. -/
def sdeg {ι : Type} [Fintype ι] (A : N.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

/-- `w529494.base` for `N.L Unit` (M24585:140). -/
def base : N.L Unit := ⟨N.o.pow Unit, N.pow_mem Unit⟩

/-- `w919496.rel` for the raw instance `w529494 (N.L Unit)` (M24585:130-142, `val := w907786`), unfolded:
`rel A B = val A − val (A ⊓ B)`.  The instance's proof fields (modularity etc., M24585:60-123) carry no data. -/
def lrel (A B : N.L Unit) : ℝ := N.sdeg A.1 - N.sdeg (A ⊓ B).1

/-- `v887503 (N.L Unit)` = `w738040.X` (M31031:15-19, M24585:143): **points** of the lattice building —
`pt ≤ shift s pt` for `s ≥ 0`, with L¹ tails against the base point. -/
@[ext] structure Point where
  pt : N.L Unit
  chain : ∀ s, 0 ≤ s → pt ≤ N.shift s Unit pt
  w342715 : IntegrableOn (fun r => N.lrel pt (N.shift r Unit N.base)) (Set.Ioi 0)
  w217880 : IntegrableOn (fun r => N.lrel N.base (N.shift r Unit pt)) (Set.Ioi 0)

variable {N}

/-- `v887503.w282760` (M31031:22). -/
def Point.crossRank (F G : N.Point) (r : ℝ) : ℝ := N.lrel F.pt (N.shift r Unit G.pt)

/-- `v887503.w559117` (M31031:23): distance on `X` (raw `MetricSpace` has `dist := w559117`, M56139:31). -/
def Point.dist (F G : N.Point) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (F.crossRank G r + G.crossRank F r))

end IntegralLatticeSystem

/-- `v556251` (M52314:15-33): an **ℓ-adic-type integral lattice** over `ℤ`: an integral lattice system with a
larger sublattice family `C ⊇ L` (the "coherent" sub-modules), a shift `w857491` on all of `Sub`, the
`tails`/`limit` completeness axioms.  Field names: raw except `L_le_C` = `w455080`, `C_map_mem` = `w944867`,
`C_inf_comap_mem` = `w088030`, `C_extSum_mem` = `w576429`, `shiftC` = `w857491`, `shiftC_mem` = `w647272`,
`shiftC_L` = `w056433`, `shiftC_le` = `w181628`, `shiftC_sup` = `w774946`, `sup_shift_mem` = `w830435`,
`rel_eq_iSup` = `w317171`. -/
structure PadicLattice extends IntegralLatticeSystem.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleSystem.Sub ι)
  L_le_C : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  C_map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  C_inf_comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.comap t ∈ C ι
  C_extSum_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.extSum T ∈ C (ι ⊕ κ)
  shiftC : ℝ → ∀ {ι : Type} [Fintype ι], toSubmoduleSystem.Sub ι → toSubmoduleSystem.Sub ι
  shiftC_mem : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, shiftC t S ∈ C ι
  shiftC_L : ∀ t {ι} [Fintype ι] (A : L ι), shiftC t A.1 = (shift (-t) ι A).1
  shiftC_le : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, shiftC t S ≤ S
  shiftC_sup : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι,
    shiftC t S ⊔ shiftC φ (o.pow ι) = shiftC t (S ⊔ shiftC (φ - t) (o.pow ι))
  sup_shift_mem : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ shiftC φ (o.pow ι) ∈ L ι
  rel_eq_iSup : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ shiftC φ (o.pow ι)) (T ⊔ shiftC φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toSubmoduleSystem.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ shiftC n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ shiftC n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (shiftC (-φ) (o.pow ι)) + rel (shiftC φ (o.pow ι)) A) atTop (𝓝 0)

namespace PadicLattice
variable (T : PadicLattice) {ι : Type} [Fintype ι]

abbrev Sub (ι : Type) := T.toSubmoduleSystem.Sub ι
/-- `v556251.X` (M52314:38). -/
abbrev X := T.toIntegralLatticeSystem.Point

/-- `v229830` (M52314:39-40): `S` is **pure**: coherent, inside `o^ι`, and saturated (`S ∩ ℓ^t o = ℓ^t S`). -/
def IsPure (S : T.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.shiftC t (T.o.pow ι) = T.shiftC t S

/-- `v857391` (M52314:41): `rel(S, ℓ o^ι)` (the "rank mod ℓ" of `S`). -/
def colength (S : T.Sub ι) : ℝ := (T.rel S (T.shiftC 1 (T.o.pow ι))).toReal

/-- `v001542 ℓ` (M52314:54-55): multiplication by `q ≠ 0` acts on coherent sub-modules as the shift by
`v_ℓ(q)` — i.e. `T` is `ℓ`-adic. -/
def IsPadic (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.shiftC (padicValInt ℓ q) S

/-- **redundancy**: `bot_mem'` follows from `L_le_C`, `pow_mem` and `C_map_mem` (push `o^ι` forward along `0`). -/
theorem bot_mem_of_others (ι : Type) [Fintype ι] : (⊥ : T.Sub ι) ∈ T.C ι := by
  have h := T.C_map_mem (0 : Matrix ι ι ℤ) _ (T.L_le_C ι (T.pow_mem ι))
  convert h using 1
  apply SubmoduleSystem.Sub.ext
  simp only [SubmoduleSystem.Sub.map, matAct_zero, Submodule.map_zero]
  rfl

end PadicLattice

/-- `v556251.w696799 Γ` (M21712:19-32): a `Γ`-action on the coherent sub-modules of `T`. -/
structure PadicLattice.GroupAction (T : PadicLattice) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,   -- `w088030`
    app g (S ⊓ B.comap t) = app g S ⊓ (app g B).comap t
  extSum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,                           -- `w530411`
    app g (S.extSum B) = (app g S).extSum (app g B)
  shiftC : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.shiftC t S) = T.shiftC t (app g S)        -- `w857491`

/-- `w877358 𝔏` (M18843:25-37): an **integral model** of the rank lattice `𝔏` in a `v556251`-lattice `T`:
a monotone map `int : 𝔏 → Sub_T Unit` into pure sub-modules (not necessarily onto) with `colength ∘ int = val`, and a continuous
map `M.F → X_T` into a convex body `B`, extending `y ↦ sup_β ℓ^{-β} int(y_β)` on finite-range filtrations.
`Continuous`/`IsClosed` are stated in ε-δ form for the raw metrics (`metricContinuous_iff`/`metricClosed_iff`).
Field names: raw except `mass` = `w136977`, `int` = `w199037`, `colength_eq` = `w324993`, `convexBody` = `w014900`,
`toX` = `w893878`, `toX_mem` = `w662393`, `toX_cont` = `w197083`, `toX_lub` = `w255624`. -/
structure IntegralModel (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  T : PadicLattice
  mass : totalMass 𝔏 = 1
  int : 𝔏 →o T.Sub Unit
  pure : ∀ S, T.IsPure (int S)
  colength_eq : ∀ S, T.colength (int S) = ValuedLattice.val S
  B : Set T.X
  convexBody : MetricConvexBody IntegralLatticeSystem.Point.dist B
  toX : L2Filtration 𝔏 → T.X
  toX_mem : ∀ y, toX y ∈ B
  toX_cont : MetricContinuous L2Filtration.l2dist IntegralLatticeSystem.Point.dist toX
  toX_lub : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.shiftC (-β) (int (y.step β))) (toX y).pt.1

/-! ## I. The global Arakelov–Gaussian space `v746865` (M32461:18-63), `w530795` (M12628:18-26),
`w230002` (zeros M04735:28-29), `w347031` (zeros M22030:52-55), `v622112` (M33392) -/

/-- `w637941 P` (M32461:18-24): an algebraic closure of `𝔽_P`. -/
abbrev ResidueField (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (ResidueField P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (ResidueField P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (ResidueField P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

open Classical in
/-- `w904492.w264436` (M75980:20-21): `⊕_j U_j ⊆ W^J` (the "diagonal" sub-module). -/
def diagSub {K : Type} [Field K] {M : RankedModuleSpace.{0} K} {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    M.Sub J :=
  ⨅ j, (A j).comap fun (_ : Unit) i => if i = j then 1 else 0

/-- `v746865` (M32461:26-63): the **global Arakelov–Gaussian continuous-rank space**: a local Gaussian space over
`ℚ` with the product law, density of generated sub-modules, an `ℓ`-adic integral model `pl ℓ` for every prime
(with the *global* integral map `intMap ℓ` on all `Sub ι`), the **product formula** `productFormula`, and for every
prime `P` a reduction `red P` to a local Gaussian space over `\bar 𝔽_P`.
Human ↔ raw field names: `pl_B_univ` = `w174101`, `padic` = `w282760`, `intMap` = `w199037`,
`intMap_unit` = `w922226`, `intMap_pure` = `w087250`, `intMap_extSum` = `w789482`, `intMap_inf_comap` = `w373948`,
`intMap_map` = `w536965`, `intAct` = `w167406`, `intAct_comm` = `w378212`, `productFormula` = `w626813`,
`red_val` = `w884336`, `red_F` = `w391139`, `red_act` = `w009409`, `red_extSum` = `w099784`,
`red_map` = `w738573`; `prod`, `dense`, `pl`, `res`, `red` keep their raw names. -/
structure GlobalArakelovGaussianSpace extends LocalGaussianSpace ℚ where
  prod : ProductLaw PartitionFiltration.IsAdmissible F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toLocalGaussianSpace.IsGenerated S' ∧
    ValuedLattice.rankDist S S' < ε
  pl : Nat.Primes → IntegralModel (M.Sub Unit)
  pl_B_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  padic : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.shiftC (padicValInt ℓ q) S
  intMap : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.Sub ι
  intMap_unit : ∀ ℓ (S : M.Sub Unit), intMap ℓ S = (pl ℓ).int S
  intMap_pure : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (pl ℓ).T.IsPure (intMap ℓ S) ∧ (pl ℓ).T.colength (intMap ℓ S) = M.val S
  intMap_extSum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    intMap ℓ (S.extSum S' : M.Sub (ι ⊕ κ)) = (intMap ℓ S).extSum (intMap ℓ S')
  intMap_inf_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    intMap ℓ (S ⊓ S'.comap (intMat ℚ t)) = intMap ℓ S ⊓ (intMap ℓ S').comap t
  intMap_map : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (intMap ℓ S).map t ≤ intMap ℓ (S.map (intMat ℚ t))
  intAct : ∀ ℓ, (pl ℓ).T.GroupAction (localPerms GridAlphabet)
  intAct_comm : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (intAct ℓ).app g (intMap ℓ S) = intMap ℓ ((act.hom g).app ι S)
  productFormula : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toLocalGaussianSpace.gens) → S 0 = diagSub U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleSystem.Sub.colMul (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, TransportPlan (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => M.val (U j)) fun i : Fin n => M.val (S (i + 1)) - M.val (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (intMap ℓ (S (i + 1)))
        (intMap ℓ (S i) ⊔ SubmoduleSystem.Sub.colMul (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, LocalGaussianSpace (ResidueField P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  red_val : ∀ P {ι} [Fintype ι] (S : M.Sub ι), (res P).M.val (red P S) = M.val S
  red_F : ∀ P (x : PartitionFiltration GridAlphabet) a, x.IsAdmissible → red P ((F x).step a) = ((res P).F x).step a
  red_act : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_extSum : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.extSum S' : M.Sub (ι ⊕ κ)) = (red P S).extSum (red P S')
  red_map : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (intMat _ t) ≤ red P (S.map (intMat ℚ t)) ∧
    (res P).M.rel (red P (S.map (intMat ℚ t))) ((red P S).map (intMat _ t)) ≤
      (pl P).T.rel (intMap P (S.map (intMat ℚ t))) ((intMap P S).map t)

/-- `w530795 M T` (M12628:18-26): an integral structure of `M` in `T` (bundled form of five `v746865` fields). -/
structure IntegralStructure (M : RankedModuleSpace.{0} ℚ) (T : PadicLattice) where
  int : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.IsPure (int S) ∧ T.colength (int S) = M.val S
  extSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    int (S.extSum S' : M.Sub (ι ⊕ κ)) = (int S).extSum (int S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    int (S ⊓ S'.comap (intMat ℚ t)) = int S ⊓ (int S').comap t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (int S).map t ≤ int (S.map (intMat ℚ t))

namespace GlobalArakelovGaussianSpace
variable (A : GlobalArakelovGaussianSpace)

/-- every `v746865` carries a `w530795` for each prime. -/
def integralStructure (ℓ : Nat.Primes) : IntegralStructure A.M (A.pl ℓ).T :=
  ⟨A.intMap ℓ, A.intMap_pure ℓ, A.intMap_extSum ℓ, A.intMap_inf_comap ℓ, A.intMap_map ℓ⟩

/-! ### I.1 redundancy reductions (new proofs) -/

/-- **restatement/identification** (not a dispensable field deletion): the field `padic` (`w282760`) says
*exactly* `(pl ℓ).T.IsPadic ℓ` (`v001542 ℓ`). -/
theorem pl_isPadic (ℓ : Nat.Primes) : (A.pl ℓ).T.IsPadic ℓ := by
  intro ι _ _ S hS q hq; exact A.padic ℓ S hS q hq

/-- **redundant**: given `w922226` + `w087250`, the `pure`/`w324993` fields of each `pl ℓ` are implied. -/
theorem pl_pure_of_global (ℓ : Nat.Primes) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.IsPure ((A.pl ℓ).int S) ∧ (A.pl ℓ).T.colength ((A.pl ℓ).int S) = ValuedLattice.val S := by
  rw [← A.intMap_unit]; exact A.intMap_pure ℓ S

/-- **redundant**: given `w058570.mass`, the field `w136977` of each `pl ℓ` is implied. -/
theorem pl_mass_of_global (_ℓ : Nat.Primes) : totalMass (A.M.Sub Unit) = 1 := A.mass

/-- **redundant**: given `w174101` (`B = univ`), the convex-body and membership fields of `pl ℓ` carry no
information (they hold automatically). -/
theorem pl_B_trivial (ℓ : Nat.Primes) :
    (∀ y, (A.pl ℓ).toX y ∈ (A.pl ℓ).B) ∧ MetricConvexBody IntegralLatticeSystem.Point.dist (A.pl ℓ).B := by
  have : Nonempty (A.pl ℓ).T.X := ⟨(A.pl ℓ).toX (L2Filtration.const 0)⟩
  rw [A.pl_B_univ ℓ]
  exact ⟨fun _ => trivial, MetricConvexBody.univ _⟩

/-- raw `w058615` (M32461:70-71), new proof: reduction preserves `⊤` (forced by `red_val` + both masses `= 1`). -/
theorem red_top (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ := by
  by_contra hne
  have hlt : A.red P ⊤ < ⊤ := lt_of_le_of_ne le_top hne
  have h1 := RankedModuleSpace.val_strictMono (M := (A.res P).M) hlt
  rw [A.red_val] at h1
  have e1 : A.M.val (⊤ : A.M.Sub Unit) = 1 := A.mass
  have e2 : (A.res P).M.val (⊤ : (A.res P).M.Sub Unit) = 1 := (A.res P).mass
  linarith

end GlobalArakelovGaussianSpace

/-- `w230002 A` (project-zeros `P/M04735:28-29`): **exactness** of the integral maps on generators:
`int_ℓ(U ⊔ U') = int_ℓ U ⊔ int_ℓ U'`. -/
def IntegralExact (A : GlobalArakelovGaussianSpace) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.gens, ∀ U' ∈ A.gens, A.intMap ℓ (U ⊔ U') = A.intMap ℓ U ⊔ A.intMap ℓ U'

/-- `w347031 A` (project-zeros `P/M22030:52-55`): **Frobenius invariance** of ranks after reduction mod `P`:
raising matrix entries to the `P`-th power does not change `val`. -/
def FrobeniusInvariant (A : GlobalArakelovGaussianSpace) : Prop :=
  ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (ResidueField P)) (S : A.M.Sub κ),
    (A.res P).M.val ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) = (A.res P).M.val ((A.red P S).map t)

/-! ### I.2 `v622112`: Arakelov degree data (M33392:13-58) -/

/-- `v232916` (M33392:13-14). -/
def maxEntry {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
/-- `w179921` (M33392:16). -/
def inlSel (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
/-- `w788089` (M33392:18). -/
def inrSel (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0
open Classical in
/-- `w223589` (M33392:21). -/
def permMat (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
/-- `w522081` (M33392:23-24). -/
def rowSupportEntropy {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace GlobalArakelovGaussianSpace
variable (A : GlobalArakelovGaussianSpace) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `w546686` (M33392:28-29): local integrality defect of `t` on `S` at `ℓ`. -/
def localDefect (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.intMap ℓ (S.map (intMat ℚ t))) ((A.intMap ℓ S).map t)
/-- `w752167` (M33392:30-31). -/
def defect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localDefect ℓ t S
/-- `w884184` (M32461:67-68). -/
def localDefectReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := (A.localDefect ℓ t S).toReal
/-- `v918804` (M32461:69). -/
def defectReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localDefectReal ℓ t S

end GlobalArakelovGaussianSpace

/-- `v622112 A` (M33392:45-58): an **Arakelov degree** on generated sub-modules (entropy bound `step` only on
*generators*, with `Real.binEntropy` in nats).  Human ↔ raw: `extSum` = `w530411`, `mapInj` = `w373349`. -/
structure ArakelovDegree (A : GlobalArakelovGaussianSpace) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGenerated S →
    A.defect t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.IsGenerated S → deg S ≤ 0
  extSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.IsGenerated S → A.IsGenerated S' →
    deg (S.extSum S' : A.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.IsGenerated S →
    deg (S.map (permMat ℚ e)) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.IsGenerated S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.gens, -Real.binEntropy (A.M.val U) ≤ deg U
  mapInj : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGenerated S →
    Function.Injective g.mulVec →
    deg S + A.defectReal g S - A.M.val S * Real.log (maxEntry g) - rowSupportEntropy g ≤ deg (S.map (intMat ℚ g))
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsGenerated S →
    deg S + A.defectReal (inlSel ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap (intMat ℚ (inrSel ι κ))) + deg (S.map (intMat ℚ (inlSel ι κ)))

/-! ## J. Toy obstruction lemmas (Deliverable 4) -/

section Obstructions
open ProbabilityTheory

/-- `w585380 p p 0 a a = P(a ≤ p·Z)`. -/
theorem gaussianLaw_diag (p a : ℝ) : gaussianLaw p p 0 a a = (gaussianReal 0 1).real {t | a ≤ p * t} := by
  unfold gaussianLaw
  have : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {t : ℝ | a ≤ p * t} ×ˢ Set.univ := by
    ext z; simp
  rw [this, measureReal_prod_prod]; simp

/-- the Gaussian tail `a ↦ P(a ≤ p Z)` is strictly decreasing for `p > 0` (full support of `N(0,1)`). -/
theorem gaussianTail_strictAnti {p : ℝ} (hp : 0 < p) :
    StrictAnti fun a : ℝ => (gaussianReal 0 1).real {t | a ≤ p * t} := by
  intro a a' haa'
  have hsub : {t : ℝ | a' ≤ p * t} ⊆ {t | a ≤ p * t} := fun t ht => le_trans haa'.le ht
  have hmeas : MeasurableSet {t : ℝ | a' ≤ p * t} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have hdiff := measureReal_sdiff (μ := gaussianReal 0 1) hsub hmeas
  have hset : {t : ℝ | a ≤ p * t} \ {t | a' ≤ p * t} = Set.Ico (a / p) (a' / p) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico, not_le]
    rw [div_le_iff₀ hp, lt_div_iff₀ hp]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ico (a / p) (a' / p)) := by
    have hne : (gaussianReal 0 1) (Set.Ico (a / p) (a' / p)) ≠ 0 := by
      intro h0
      have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at h1
      have : a / p < a' / p := (div_lt_div_iff_of_pos_right hp).2 haa'
      linarith
    rw [measureReal_def]
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  rw [hset] at hdiff
  show (gaussianReal 0 1).real {t | a' ≤ p * t} < (gaussianReal 0 1).real {t | a ≤ p * t}
  linarith

theorem PartitionFiltration.compatible_self {N : Type} [SizedAlphabet N] [DecidableEq N]
    {x : PartitionFiltration N} {I : Finset N} (hx : x.IsLocal I) : PartitionFiltration.Compatible I x x :=
  ⟨hx, hx, fun s t => (le_total s t).elim (fun h => Or.inl (sup_le_sup_right (hx.mono h) _))
    (fun h => Or.inr (sup_le_sup_right (hx.mono h) _))⟩

/-- **Toy obstruction 1 (finite-dimensional / discrete-rank models, e.g. `ℚ^N` with `val = dim/N`).**
In any `w058570 K`, one `I`-local admissible `x` with positive Gram self-pairing forces *infinitely many* rank values:
by `chain` (`w159699`) with `x' = x`, `val((F x)_a) = P(a ≤ √gram · Z)`, a strictly decreasing function of `a`.
Hence no model whose rank function takes finitely many values (finite-dimensional `K^N`, `val = dim/N`) exists. -/
theorem LocalGaussianSpace.val_range_infinite {K : Type} [Field K] (A : LocalGaussianSpace K)
    {I : Finset GridAlphabet} {x : PartitionFiltration GridAlphabet} (hx : x.IsLocal I)
    (hpos : 0 < PartitionFiltration.gram I x x) :
    (Set.range fun U : A.M.Sub Unit => A.M.val U).Infinite := by
  set p := √(PartitionFiltration.gram I x x) with hpdef
  have hp : 0 < p := Real.sqrt_pos.2 hpos
  have hp2 : p ^ 2 = PartitionFiltration.gram I x x := Real.sq_sqrt hpos.le
  have key : ∀ a, A.M.val ((A.F x).step a) = (gaussianReal 0 1).real {t | a ≤ p * t} := by
    intro a
    have := A.chain I x x ⟨I, hx⟩ ⟨I, hx⟩ (PartitionFiltration.compatible_self hx) p p 0 hp2
      (by rw [← hp2]; ring) (by rw [← hp2]; ring) a a
    rw [inf_idem, gaussianLaw_diag] at this
    exact this
  have hinj : Function.Injective fun a : ℝ => A.M.val ((A.F x).step a) := by
    intro a b h
    simp only [key] at h
    exact (gaussianTail_strictAnti hp).injective h
  exact Set.infinite_of_injective_forall_mem hinj (fun a => ⟨_, rfl⟩)

/-- **Toy obstruction 2 (commutative / Hilbert-space models: the "XOR" lemma).**
Let `b, b'` be two fair bits on disjoint blocks `I, I'` and `Y = σ(b)`, `Y' = σ(b')`, `Y'' = σ(b ⊕ b')`.
In a commutative model (`M.Sub Unit` = a measure algebra) the L²-filtrations are random variables, `dist` is the
L² distance, `⊞₂ = 2·mid` is the pathwise sum, and bivariate rank laws determine covariances.  Put
`u = X_{F Y}, u' = X_{F Y'}, u'' = X_{F Y''}`, `h = log 2`. Then:
* `h1, h2` : `chain` with `x' = x` (variance = entropy `log 2`);
* `h12` : `add` (`F(Y ⊓ Y') = F Y ⊞₂ F Y'`) + `chain` for `F(Y ⊓ Y')` (entropy `2 log 2`);
* `h3` : `chain` for the *compatible* (nested) pair `F(Y ⊓ Y') ≤ F(Y'')` (pairing `= H(Y'') = log 2`);
* `e1, e2` : equivariance (`act`, `w610832`, `w844495`) under the renamings `(b,b') ↦ (b, b ⊕ b')` and
  `(b,b') ↦ (b ⊕ b', b')` of `I ∪ I'` (both in `localPerms`), which fix `Y` resp. `Y'` and move `Y'`/`Y` to `Y''`.
These hypotheses are inconsistent in any real inner-product space, so **`w058570` has no commutative model**. -/
theorem xor_obstruction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u u' u'' : E) {h : ℝ}
    (hh : h ≠ 0) (h1 : ‖u‖ ^ 2 = h) (h2 : ‖u'‖ ^ 2 = h) (h12 : ‖u + u'‖ ^ 2 = 2 * h)
    (h3 : inner ℝ (u + u') u'' = h) (e1 : inner ℝ u u'' = inner ℝ u u') (e2 : inner ℝ u' u'' = inner ℝ u' u) :
    False := by
  rw [norm_add_sq_real, h1, h2] at h12
  have h0 : inner ℝ u u' = (0 : ℝ) := by linarith
  rw [inner_add_left, e1, e2, real_inner_comm u u', h0] at h3
  exact hh (by linarith)

end Obstructions

end Shtukas.AlpogeCore.Stage3
