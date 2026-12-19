module

public import Shtukas.Stage3iBVShellCells

@[expose] public section

/-!
# Randomized cell profiles

A `CellFamily` is a finite family of labelled cells `[a_k, b_k]` of length at most `1/16`, each
carrying a random-interval sampler with expected profile `h_k`. With one independent uniform draw
per cell (`cellLaw`), the random profile
`F^ω_σ(x) = e^{-x/2} ∑_{lab k = σ} m_k 1_{[lo_k(ω_k), hi_k(ω_k))}(x)`
is a labelled finite interval list, and:

* `expect_primePowerCorr`: the expected prime-power correlation of `F^ω` is that of the mean
  profile (all delays `j log p ≥ log 2` exceed the cell length, so a cell never meets itself);
* `expect_mass_product`: the expected product of the two exponential masses exceeds the product
  of the mean masses by at most `∑_k e^{-a_k} m_k² (b_k - a_k)²` (independence across cells);
* `corr_sub_baseline_le`: Eq. (4) applied to every realization transfers to the mean profile.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Filter Finset ProbabilityTheory
open Shtukas.Tier1

noncomputable section

section Integrability

theorem integrable_of_bounded_support {g : ℝ → ℝ} (hg : Measurable g) {M lo hi : ℝ}
    (hb : ∀ x, |g x| ≤ M) (hs : ∀ x, x ∉ Icc lo hi → g x = 0) : Integrable g := by
  have hint : Integrable ((Icc lo hi).indicator fun _ => M) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp [Real.volume_Icc]))
  refine hint.mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Icc lo hi
  · rw [indicator_of_mem hx]; exact hb x
  · rw [hs x hx, abs_zero, indicator_of_notMem hx]

theorem integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (M : ℝ) (hb : ∀ ω, |f ω| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

theorem integral_le_of_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {M : ℝ} (hb : ∀ ω, f ω ≤ M) :
    ∫ ω, f ω ∂μ ≤ M := by
  have := integral_mono hf (integrable_const M) hb
  rwa [integral_const, probReal_univ, one_smul] at this

theorem integral_sum_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Type*}
    (s : Finset κ) {f : κ → Ω → ℝ} {g : κ → ℝ}
    (h : ∀ i ∈ s, Integrable (f i) μ ∧ ∫ ω, f i ω ∂μ = g i) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧ ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, g i :=
  ⟨integrable_finsetSum s fun i hi => (h i hi).1, by
    rw [integral_finsetSum s fun i hi => (h i hi).1]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩

open Classical in
theorem label_sum {G Ix : Type*} [Fintype G] [Fintype Ix] (lab : Ix → G) (f : Ix → ℝ) :
    ∑ σ : G, ∑ k, (if lab k = σ then f k else 0) = ∑ k, f k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

open Classical in
theorem label_integral_sum {G Ix : Type*} [Fintype G] [Fintype Ix] (lab : Ix → G)
    {φ : Ix → ℝ → ℝ} (hφ : ∀ k, Integrable (φ k)) :
    ∑ σ : G, ∫ x, ∑ k, (if lab k = σ then φ k x else 0) = ∑ k, ∫ x, φ k x := by
  have h : ∀ σ, ∫ x, ∑ k, (if lab k = σ then φ k x else 0) =
      ∑ k, if lab k = σ then ∫ x, φ k x else 0 := by
    intro σ
    refine (integral_sum_pair (μ := volume) univ fun k _ => ?_).2
    by_cases hk : lab k = σ
    · refine ⟨?_, ?_⟩ <;> simp only [hk, ↓reduceIte]
      exact hφ k
    · simp only [hk, ↓reduceIte]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  simp_rw [h]
  exact label_sum lab _

end Integrability

/-- A finite family of labelled cells `[a_k, b_k]` with random-interval samplers inside the
window `[lo, hi]`; cells with equal labels are separated. -/
structure CellFamily (G : Type*) (Ix : Type*) where
  lab : Ix → G
  a : Ix → ℝ
  b : Ix → ℝ
  h : Ix → ℝ → ℝ
  s : ∀ k, CellSampler (h k) (a k) (b k)
  lo : ℝ
  hi : ℝ
  lt : ∀ k, a k < b k
  width : ∀ k, b k - a k ≤ 1 / 16
  lo_le : ∀ k, lo ≤ a k
  le_hi : ∀ k, b k ≤ hi
  sep : ∀ k k', k ≠ k' → lab k = lab k' → b k ≤ a k' ∨ b k' ≤ a k

namespace CellFamily

variable {G : Type*} {Ix : Type} [Fintype Ix] (Φ : CellFamily G Ix)

open Classical in
/-- The random contribution of the cell `k` to the label `σ`. -/
def term (k : Ix) (σ : G) (ω : Ix → ℝ) (x : ℝ) : ℝ :=
  if Φ.lab k = σ then (Φ.s k).rand (ω k) x else 0

open Classical in
/-- The mean contribution of the cell `k` to the label `σ`. -/
def meanTerm (k : Ix) (σ : G) (x : ℝ) : ℝ := if Φ.lab k = σ then Φ.h k x else 0

/-- The random profile `F^ω`. -/
def randProfile (ω : Ix → ℝ) : G → ℝ → ℝ := fun σ x =>
  Real.exp (-(x / 2)) * ∑ k, Φ.term k σ ω x

/-- The mean profile. -/
def meanProfile : G → ℝ → ℝ := fun σ x => Real.exp (-(x / 2)) * ∑ k, Φ.meanTerm k σ x

/-- The `e^{-c x}`-weighted mass of the random interval of the cell `k`. -/
def wmass (c : ℝ) (k : Ix) (u : ℝ) : ℝ := ∫ x, Real.exp (-(c * x)) * (Φ.s k).rand u x

omit [Fintype Ix] in
theorem a_le_b (k : Ix) : Φ.a k ≤ Φ.b k := (Φ.lt k).le

omit [Fintype Ix] in
theorem h_eq (k : Ix) {x : ℝ} (hxa : x ≠ Φ.a k) (hxb : x ≠ Φ.b k) :
    Φ.h k x = ∫ u, (Φ.s k).rand u x ∂unitLaw := ((Φ.s k).expect_rand hxa hxb).symm

omit [Fintype Ix] in
theorem h_zero_of_not_mem (k : Ix) {x : ℝ} (hxa : x ≠ Φ.a k) (hxb : x ≠ Φ.b k)
    (hx : x ∉ Ico (Φ.a k) (Φ.b k)) : Φ.h k x = 0 := by
  rw [Φ.h_eq k hxa hxb]
  have : (fun u => (Φ.s k).rand u x) = fun _ => 0 := funext fun u => (Φ.s k).rand_of_not_mem hx
  rw [this, integral_zero]

omit [Fintype Ix] in
theorem h_zero_outside (k : Ix) {x : ℝ} (hx : x ∉ Icc (Φ.a k) (Φ.b k)) : Φ.h k x = 0 :=
  Φ.h_zero_of_not_mem k (fun h => hx (by rw [h]; exact ⟨le_rfl, Φ.a_le_b k⟩))
    (fun h => hx (by rw [h]; exact ⟨Φ.a_le_b k, le_rfl⟩)) (fun h => hx ⟨h.1, h.2.le⟩)

section Terms

variable (k : Ix) (σ : G)

omit [Fintype Ix] in
theorem term_nonneg (ω : Ix → ℝ) (x : ℝ) : 0 ≤ Φ.term k σ ω x := by
  unfold term; split_ifs
  · exact (Φ.s k).rand_nonneg _ _
  · exact le_rfl

omit [Fintype Ix] in
theorem term_le (ω : Ix → ℝ) (x : ℝ) : Φ.term k σ ω x ≤ (Φ.s k).m := by
  unfold term; split_ifs
  · exact (Φ.s k).rand_le _ _
  · exact (Φ.s k).m_nonneg

omit [Fintype Ix] in
theorem term_of_not_mem {ω : Ix → ℝ} {x : ℝ} (hx : x ∉ Ico (Φ.a k) (Φ.b k)) :
    Φ.term k σ ω x = 0 := by
  unfold term; split_ifs
  · exact (Φ.s k).rand_of_not_mem hx
  · rfl

omit [Fintype Ix] in
theorem measurable_term_joint {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Ix → ℝ} {X : Ω → ℝ}
    (hW : Measurable W) (hX : Measurable X) : Measurable fun z => Φ.term k σ (W z) (X z) := by
  unfold term
  by_cases hk : Φ.lab k = σ
  · simp only [hk, ↓reduceIte]
    exact (Φ.s k).measurable_rand_joint ((measurable_pi_apply k).comp hW) hX
  · simp only [hk, ↓reduceIte]
    exact measurable_const

omit [Fintype Ix] in
theorem measurable_term (x : ℝ) : Measurable fun ω : Ix → ℝ => Φ.term k σ ω x :=
  Φ.measurable_term_joint k σ measurable_id measurable_const

omit [Fintype Ix] in
theorem term_mul_shift (σ' : G) (ω : Ix → ℝ) {x d : ℝ} (hd : 1 / 16 < d) :
    Φ.term k σ ω x * Φ.term k σ' ω (x + d) = 0 := by
  unfold term
  by_cases h1 : Φ.lab k = σ
  · by_cases h2 : Φ.lab k = σ'
    · rw [ite_eq_left h1, ite_eq_left h2]
      exact (Φ.s k).rand_mul_shift (by linarith [Φ.width k]) (ω k) x
    · rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

omit [Fintype Ix] in
theorem meanTerm_mul_shift (σ' : G) {x d : ℝ} (hd : 1 / 16 < d) (hxa : x ≠ Φ.a k)
    (hxb : x ≠ Φ.b k) (hya : x + d ≠ Φ.a k) (hyb : x + d ≠ Φ.b k) :
    Φ.meanTerm k σ x * Φ.meanTerm k σ' (x + d) = 0 := by
  have hw := Φ.width k
  have hzero : Φ.h k x = 0 ∨ Φ.h k (x + d) = 0 := by
    by_cases hx : x ∈ Ico (Φ.a k) (Φ.b k)
    · right; exact Φ.h_zero_of_not_mem k hya hyb (fun h => by linarith [h.2, hx.1])
    · left; exact Φ.h_zero_of_not_mem k hxa hxb hx
  unfold meanTerm
  rcases hzero with h0 | h0 <;> split_ifs <;> simp [h0]

theorem expect_term_pair {k' : Ix} (hkk : k ≠ k') (σ' : G) {x y : ℝ}
    (hxa : x ≠ Φ.a k) (hxb : x ≠ Φ.b k) (hya : y ≠ Φ.a k') (hyb : y ≠ Φ.b k') :
    ∫ ω, Φ.term k σ ω x * Φ.term k' σ' ω y ∂cellLaw Ix =
      Φ.meanTerm k σ x * Φ.meanTerm k' σ' y := by
  unfold term meanTerm
  by_cases h1 : Φ.lab k = σ <;> by_cases h2 : Φ.lab k' = σ' <;>
    simp only [h1, h2, ↓reduceIte, zero_mul, mul_zero, integral_zero]
  rw [← (Φ.s k).expect_rand hxa hxb, ← (Φ.s k').expect_rand hya hyb]
  exact expect_pair hkk ((Φ.s k).measurable_rand x) ((Φ.s k').measurable_rand y)

end Terms

section Profiles

theorem randProfile_nonneg (ω : Ix → ℝ) (σ : G) (x : ℝ) : 0 ≤ Φ.randProfile ω σ x :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => Φ.term_nonneg k σ ω x)

theorem randProfile_of_not_mem {ω : Ix → ℝ} {σ : G} {x : ℝ} (hx : x ∉ Icc Φ.lo Φ.hi) :
    Φ.randProfile ω σ x = 0 := by
  unfold randProfile
  rw [Finset.sum_eq_zero fun k _ => Φ.term_of_not_mem k σ
    (fun h => hx ⟨(Φ.lo_le k).trans h.1, h.2.le.trans (Φ.le_hi k)⟩), mul_zero]

theorem meanProfile_of_not_mem {σ : G} {x : ℝ} (hx : x ∉ Icc Φ.lo Φ.hi) :
    Φ.meanProfile σ x = 0 := by
  unfold meanProfile
  rw [Finset.sum_eq_zero fun k _ => ?_, mul_zero]
  unfold meanTerm
  split_ifs
  · exact Φ.h_zero_outside k (fun h => hx ⟨(Φ.lo_le k).trans h.1, h.2.trans (Φ.le_hi k)⟩)
  · rfl

theorem randProfile_le (ω : Ix → ℝ) (σ : G) (x : ℝ) :
    Φ.randProfile ω σ x ≤ Real.exp (-(Φ.lo / 2)) * ∑ k, (Φ.s k).m := by
  by_cases hx : x ∈ Icc Φ.lo Φ.hi
  · unfold randProfile
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hx.1]))
      (Finset.sum_le_sum fun k _ => Φ.term_le k σ ω x)
      (Finset.sum_nonneg fun k _ => Φ.term_nonneg k σ ω x) (Real.exp_pos _).le
  · rw [Φ.randProfile_of_not_mem hx]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ => (Φ.s k).m_nonneg)

theorem measurable_randProfile_joint (σ : G) {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Ix → ℝ} {X : Ω → ℝ} (hW : Measurable W) (hX : Measurable X) :
    Measurable fun z => Φ.randProfile (W z) σ (X z) := by
  unfold randProfile
  exact (Real.measurable_exp.comp (hX.div_const 2).neg).mul
    (Finset.measurable_sum _ fun k _ => Φ.measurable_term_joint k σ hW hX)

/-- Pointwise expectation of the delayed product of two labels. -/
theorem expect_point (σ σ' : G) {d x : ℝ} (hd : 1 / 16 < d)
    (hx : ∀ k, x ≠ Φ.a k ∧ x ≠ Φ.b k ∧ x + d ≠ Φ.a k ∧ x + d ≠ Φ.b k) :
    ∫ ω, Φ.randProfile ω σ x * Φ.randProfile ω σ' (x + d) ∂cellLaw Ix =
      Φ.meanProfile σ x * Φ.meanProfile σ' (x + d) := by
  have hint : ∀ k k', Integrable (fun ω => Φ.term k σ ω x * Φ.term k' σ' ω (x + d))
      (cellLaw Ix) := by
    intro k k'
    refine integrable_of_bdd ((Φ.measurable_term k σ x).mul (Φ.measurable_term k' σ' (x + d)))
      ((Φ.s k).m * (Φ.s k').m) fun ω => ?_
    rw [abs_of_nonneg (mul_nonneg (Φ.term_nonneg _ _ _ _) (Φ.term_nonneg _ _ _ _))]
    exact mul_le_mul (Φ.term_le _ _ _ _) (Φ.term_le _ _ _ _) (Φ.term_nonneg _ _ _ _)
      (Φ.s k).m_nonneg
  have hpt : ∀ k k', ∫ ω, Φ.term k σ ω x * Φ.term k' σ' ω (x + d) ∂cellLaw Ix =
      Φ.meanTerm k σ x * Φ.meanTerm k' σ' (x + d) := by
    intro k k'
    by_cases hkk : k = k'
    · subst hkk
      rw [Φ.meanTerm_mul_shift k σ σ' hd (hx k).1 (hx k).2.1 (hx k).2.2.1 (hx k).2.2.2]
      have : (fun ω => Φ.term k σ ω x * Φ.term k σ' ω (x + d)) = fun _ => 0 :=
        funext fun ω => Φ.term_mul_shift k σ σ' ω hd
      rw [this, integral_zero]
    · exact Φ.expect_term_pair k σ hkk σ' (hx k).1 (hx k).2.1 (hx k').2.2.1 (hx k').2.2.2
  unfold randProfile meanProfile
  calc ∫ ω, (Real.exp (-(x / 2)) * ∑ k, Φ.term k σ ω x) *
          (Real.exp (-((x + d) / 2)) * ∑ k', Φ.term k' σ' ω (x + d)) ∂cellLaw Ix
      = ∫ ω, Real.exp (-(x / 2)) * Real.exp (-((x + d) / 2)) *
          ∑ k, ∑ k', Φ.term k σ ω x * Φ.term k' σ' ω (x + d) ∂cellLaw Ix := by
        congr 1; funext ω; rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    _ = Real.exp (-(x / 2)) * Real.exp (-((x + d) / 2)) *
          ∑ k, ∑ k', Φ.meanTerm k σ x * Φ.meanTerm k' σ' (x + d) := by
        rw [integral_const_mul, (integral_sum_pair univ fun k _ =>
          integral_sum_pair univ fun k' _ => ⟨hint k k', hpt k k'⟩).2]
    _ = (Real.exp (-(x / 2)) * ∑ k, Φ.meanTerm k σ x) *
          (Real.exp (-((x + d) / 2)) * ∑ k', Φ.meanTerm k' σ' (x + d)) := by
        rw [mul_mul_mul_comm _ (∑ k, Φ.meanTerm k σ x), Finset.sum_mul_sum]

/-- Expectation of a delayed correlation: the random intervals average to the mean profile. -/
theorem expect_shiftCorr (σ σ' : G) {d : ℝ} (hd : 1 / 16 < d) :
    Integrable (fun ω => ∫ x, Φ.randProfile ω σ x * Φ.randProfile ω σ' (x + d)) (cellLaw Ix) ∧
    ∫ ω, (∫ x, Φ.randProfile ω σ x * Φ.randProfile ω σ' (x + d)) ∂cellLaw Ix =
      ∫ x, Φ.meanProfile σ x * Φ.meanProfile σ' (x + d) := by
  set M := Real.exp (-(Φ.lo / 2)) * ∑ k, (Φ.s k).m
  let f : (Ix → ℝ) → ℝ → ℝ := fun ω x => Φ.randProfile ω σ x * Φ.randProfile ω σ' (x + d)
  have hm : Measurable (Function.uncurry f) :=
    (Φ.measurable_randProfile_joint σ measurable_fst measurable_snd).mul
      (Φ.measurable_randProfile_joint σ' measurable_fst (measurable_snd.add_const d))
  have hΨ : Integrable (Function.uncurry f) ((cellLaw Ix).prod volume) := by
    refine integrable_of_window hm (M := M * M) (lo := Φ.lo) (hi := Φ.hi) (fun p => ?_)
      (fun p hp => ?_)
    · show |Φ.randProfile p.1 σ p.2 * Φ.randProfile p.1 σ' (p.2 + d)| ≤ M * M
      rw [abs_of_nonneg (mul_nonneg (Φ.randProfile_nonneg _ _ _) (Φ.randProfile_nonneg _ _ _))]
      exact mul_le_mul (Φ.randProfile_le _ _ _) (Φ.randProfile_le _ _ _)
        (Φ.randProfile_nonneg _ _ _) ((Φ.randProfile_nonneg p.1 σ p.2).trans (Φ.randProfile_le _ _ _))
    · show Φ.randProfile p.1 σ p.2 * Φ.randProfile p.1 σ' (p.2 + d) = 0
      rw [Φ.randProfile_of_not_mem hp, zero_mul]
  refine ⟨hΨ.integral_prod_left, ?_⟩
  have hswap := integral_integral_swap hΨ
  refine hswap.trans (integral_congr_ae ?_)
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      ∀ k, x ≠ Φ.a k ∧ x ≠ Φ.b k ∧ x + d ≠ Φ.a k ∧ x + d ≠ Φ.b k := by
    rw [Filter.eventually_all]
    intro k
    filter_upwards [Measure.ae_ne volume (Φ.a k), Measure.ae_ne volume (Φ.b k),
      Measure.ae_ne volume (Φ.a k - d), Measure.ae_ne volume (Φ.b k - d)] with x h1 h2 h3 h4
    exact ⟨h1, h2, fun h => h3 (by linarith), fun h => h4 (by linarith)⟩
  filter_upwards [hae] with x hx
  exact Φ.expect_point σ σ' hd hx

theorem expect_corrTerm [Group G] [Fintype G] (sh : G → ℕ → ℝ) {p j : ℕ}
    (hd : 1 / 16 < (j : ℝ) * Real.log (p : ℝ)) :
    Integrable (fun ω => corrTerm sh p j (Φ.randProfile ω) (Φ.randProfile ω)) (cellLaw Ix) ∧
    ∫ ω, corrTerm sh p j (Φ.randProfile ω) (Φ.randProfile ω) ∂cellLaw Ix =
      corrTerm sh p j Φ.meanProfile Φ.meanProfile := by
  unfold corrTerm
  refine integral_sum_pair _ fun c _ => ?_
  have h := integral_sum_pair (μ := cellLaw Ix) univ fun τ _ => Φ.expect_shiftCorr τ (c * τ) hd
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

/-- **Exact expectation of the prime-power correlation.** -/
theorem expect_primePowerCorr [Group G] [Fintype G] [DecidableEq G] (sh : G → ℕ → ℝ) (K : ℕ) :
    Integrable (fun ω => primePowerCorr (fun p c => sh c p) K (Φ.randProfile ω)) (cellLaw Ix) ∧
    ∫ ω, primePowerCorr (fun p c => sh c p) K (Φ.randProfile ω) ∂cellLaw Ix = primePowerCorr (fun p c => sh c p) K Φ.meanProfile := by
  obtain ⟨B, hB, hB'⟩ := exists_delay_bound (Φ.hi - Φ.lo)
  rw [primePowerCorr_eq_sum sh K (F := Φ.meanProfile) (fun τ t ht => Φ.meanProfile_of_not_mem ht)
    hB hB']
  have hω : (fun ω => primePowerCorr (fun p c => sh c p) K (Φ.randProfile ω)) = fun ω =>
      ∑ p ∈ range B, if p.Prime ∧ K < p then
        ∑ j ∈ range B, (if 1 ≤ j then
          primeCoeff p j * corrTerm sh p j (Φ.randProfile ω) (Φ.randProfile ω) else 0) else 0 :=
    funext fun ω => primePowerCorr_eq_sum sh K (fun τ t ht => Φ.randProfile_of_not_mem ht) hB hB'
  rw [hω]
  refine integral_sum_pair _ fun p _ => ?_
  by_cases hp : p.Prime ∧ K < p
  · simp only [ite_eq_left hp]
    refine integral_sum_pair _ fun j _ => ?_
    by_cases hj : 1 ≤ j
    · simp only [ite_eq_left hj]
      have hd : 1 / 16 < (j : ℝ) * Real.log (p : ℝ) := by
        have hl2 : Real.log 2 ≤ Real.log p :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hp.1.two_le)
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have := Real.log_two_gt_d9
        nlinarith
      have key := Φ.expect_corrTerm sh hd
      exact ⟨key.1.const_mul _, by rw [integral_const_mul, key.2]⟩
    · simp only [ite_eq_right hj]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  · simp only [ite_eq_right hp]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

end Profiles

section Masses

omit [Fintype Ix] in
theorem measurable_rand_x (k : Ix) (u : ℝ) : Measurable fun x => (Φ.s k).rand u x :=
  (Φ.s k).measurable_rand_joint measurable_const measurable_id

omit [Fintype Ix] in
theorem weight_rand_le (k : Ix) {c : ℝ} (hc : 0 ≤ c) (u x : ℝ) :
    Real.exp (-(c * x)) * (Φ.s k).rand u x ≤ Real.exp (-(c * Φ.a k)) * (Φ.s k).rand u x := by
  by_cases hx : Φ.a k ≤ x
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
      ((Φ.s k).rand_nonneg u x)
  · rw [(Φ.s k).rand_of_not_mem (fun h => hx h.1), mul_zero, mul_zero]

omit [Fintype Ix] in
theorem integrable_weighted_rand (k : Ix) {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    Integrable fun x => Real.exp (-(c * x)) * (Φ.s k).rand u x := by
  refine integrable_of_bounded_support
    ((Real.measurable_exp.comp (measurable_id.const_mul c).neg).mul (Φ.measurable_rand_x k u))
    (M := Real.exp (-(c * Φ.a k)) * (Φ.s k).m) (lo := Φ.a k) (hi := Φ.b k) (fun x => ?_)
    (fun x hx => ?_)
  · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ((Φ.s k).rand_nonneg _ _))]
    exact (Φ.weight_rand_le k hc u x).trans
      (mul_le_mul_of_nonneg_left ((Φ.s k).rand_le _ _) (Real.exp_pos _).le)
  · rw [(Φ.s k).rand_of_not_mem (fun h => hx ⟨h.1, h.2.le⟩), mul_zero]

omit [Fintype Ix] in
theorem wmass_nonneg (c : ℝ) (k : Ix) (u : ℝ) : 0 ≤ Φ.wmass c k u :=
  integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le ((Φ.s k).rand_nonneg u x)

omit [Fintype Ix] in
theorem wmass_le (k : Ix) {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    Φ.wmass c k u ≤ Real.exp (-(c * Φ.a k)) * (Φ.s k).m * (Φ.b k - Φ.a k) := by
  unfold wmass
  have h1 := (Φ.s k).a_le_lo u
  have h2 := (Φ.s k).hi_le_b u
  have hm := (Φ.s k).m_nonneg
  calc ∫ x, Real.exp (-(c * x)) * (Φ.s k).rand u x
      ≤ ∫ x, Real.exp (-(c * Φ.a k)) * (Φ.s k).rand u x :=
        integral_mono (Φ.integrable_weighted_rand k hc u)
          (((Φ.s k).integrable_rand u).const_mul _) (fun x => Φ.weight_rand_le k hc u x)
    _ = Real.exp (-(c * Φ.a k)) * ((Φ.s k).m * ((Φ.s k).hi u - (Φ.s k).lo u)) := by
        rw [integral_const_mul, (Φ.s k).integral_rand u]
    _ ≤ Real.exp (-(c * Φ.a k)) * ((Φ.s k).m * (Φ.b k - Φ.a k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm)
          (Real.exp_pos _).le
    _ = _ := by ring

omit [Fintype Ix] in
theorem measurable_wmass (c : ℝ) (k : Ix) : Measurable (Φ.wmass c k) := by
  have hm : Measurable fun p : ℝ × ℝ => Real.exp (-(c * p.2)) * (Φ.s k).rand p.1 p.2 :=
    (Real.measurable_exp.comp (measurable_snd.const_mul c).neg).mul
      ((Φ.s k).measurable_rand_joint measurable_fst measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

omit [Fintype Ix] in
/-- Fubini on one cell: the expected weighted mass is the weighted mass of `h_k`. -/
theorem cell_fubini (k : Ix) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => Real.exp (-(c * x)) * Φ.h k x) ∧
    ∫ u, Φ.wmass c k u ∂unitLaw = ∫ x, Real.exp (-(c * x)) * Φ.h k x := by
  let f : ℝ → ℝ → ℝ := fun u x => Real.exp (-(c * x)) * (Φ.s k).rand u x
  have hm : Measurable (Function.uncurry f) :=
    (Real.measurable_exp.comp (measurable_snd.const_mul c).neg).mul
      ((Φ.s k).measurable_rand_joint measurable_fst measurable_snd)
  have hint : Integrable (Function.uncurry f) (unitLaw.prod volume) := by
    refine integrable_of_window hm (M := Real.exp (-(c * Φ.a k)) * (Φ.s k).m) (lo := Φ.a k)
      (hi := Φ.b k) (fun p => ?_) (fun p hp => ?_)
    · show |Real.exp (-(c * p.2)) * (Φ.s k).rand p.1 p.2| ≤ _
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ((Φ.s k).rand_nonneg _ _))]
      exact (Φ.weight_rand_le k hc _ _).trans
        (mul_le_mul_of_nonneg_left ((Φ.s k).rand_le _ _) (Real.exp_pos _).le)
    · show Real.exp (-(c * p.2)) * (Φ.s k).rand p.1 p.2 = 0
      rw [(Φ.s k).rand_of_not_mem (fun h => hp ⟨h.1, h.2.le⟩), mul_zero]
  have hae : (fun x => ∫ u, f u x ∂unitLaw) =ᵐ[volume]
      fun x => Real.exp (-(c * x)) * Φ.h k x := by
    filter_upwards [Measure.ae_ne volume (Φ.a k), Measure.ae_ne volume (Φ.b k)] with x h1 h2
    show ∫ u, Real.exp (-(c * x)) * (Φ.s k).rand u x ∂unitLaw = _
    rw [integral_const_mul, (Φ.s k).expect_rand h1 h2]
  refine ⟨hint.integral_prod_right.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  exact integral_integral_swap hint

open Classical in
theorem expMassPlus_rand [Fintype G] (ω : Ix → ℝ) :
    expMassPlus (Φ.randProfile ω) = ∑ k, Φ.wmass 0 k (ω k) := by
  unfold expMassPlus
  refine (Finset.sum_congr rfl fun σ _ => integral_congr_ae (ae_of_all _ fun x => ?_)).trans
    (label_integral_sum Φ.lab (φ := fun k x => Real.exp (-(0 * x)) * (Φ.s k).rand (ω k) x)
      (fun k => Φ.integrable_weighted_rand k le_rfl (ω k)))
  simp only [randProfile]
  rw [← mul_assoc, ← Real.exp_add, show x / 2 + -(x / 2) = 0 by ring, Real.exp_zero, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term
  split_ifs <;> simp

open Classical in
theorem expMassMinus_rand [Fintype G] (ω : Ix → ℝ) :
    expMassMinus (Φ.randProfile ω) = ∑ k, Φ.wmass 1 k (ω k) := by
  unfold expMassMinus
  refine (Finset.sum_congr rfl fun σ _ => integral_congr_ae (ae_of_all _ fun x => ?_)).trans
    (label_integral_sum Φ.lab (φ := fun k x => Real.exp (-(1 * x)) * (Φ.s k).rand (ω k) x)
      (fun k => Φ.integrable_weighted_rand k zero_le_one (ω k)))
  simp only [randProfile]
  rw [← mul_assoc, ← Real.exp_add, show -(x / 2) + -(x / 2) = -(1 * x) by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term
  split_ifs <;> simp

open Classical in
theorem expMassPlus_mean [Fintype G] :
    expMassPlus Φ.meanProfile = ∑ k, ∫ x, Real.exp (-(0 * x)) * Φ.h k x := by
  unfold expMassPlus
  rw [← label_integral_sum Φ.lab (φ := fun k x => Real.exp (-(0 * x)) * Φ.h k x)
    (fun k => (Φ.cell_fubini k le_rfl).1)]
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [meanProfile]
  rw [← mul_assoc, ← Real.exp_add, show x / 2 + -(x / 2) = 0 by ring, Real.exp_zero, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold meanTerm
  split_ifs <;> simp

open Classical in
theorem expMassMinus_mean [Fintype G] :
    expMassMinus Φ.meanProfile = ∑ k, ∫ x, Real.exp (-(1 * x)) * Φ.h k x := by
  unfold expMassMinus
  rw [← label_integral_sum Φ.lab (φ := fun k x => Real.exp (-(1 * x)) * Φ.h k x)
    (fun k => (Φ.cell_fubini k zero_le_one).1)]
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [meanProfile]
  rw [← mul_assoc, ← Real.exp_add, show -(x / 2) + -(x / 2) = -(1 * x) by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold meanTerm
  split_ifs <;> simp

/-- **Covariance bound for the product of the exponential masses.** -/
theorem expect_mass_product :
    Integrable (fun ω => (∑ k, Φ.wmass 0 k (ω k)) * ∑ k, Φ.wmass 1 k (ω k)) (cellLaw Ix) ∧
    ∫ ω, (∑ k, Φ.wmass 0 k (ω k)) * (∑ k, Φ.wmass 1 k (ω k)) ∂cellLaw Ix ≤
      (∑ k, ∫ x, Real.exp (-(0 * x)) * Φ.h k x) * (∑ k, ∫ x, Real.exp (-(1 * x)) * Φ.h k x) +
        ∑ k, Real.exp (-Φ.a k) * (Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) ^ 2 := by
  classical
  set X : Ix → ℝ := fun k => ∫ x, Real.exp (-(0 * x)) * Φ.h k x with hX
  set Y : Ix → ℝ := fun k => ∫ x, Real.exp (-(1 * x)) * Φ.h k x with hY
  set E : Ix → ℝ := fun k => Real.exp (-Φ.a k) * (Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) ^ 2 with hE
  have bound0 := fun k u => Φ.wmass_le k (le_refl (0 : ℝ)) u
  have bound1 := fun k u => Φ.wmass_le k (zero_le_one' ℝ) u
  have hEk : ∀ k u v, Φ.wmass 0 k u * Φ.wmass 1 k v ≤ E k := by
    intro k u v
    have hm := (Φ.s k).m_nonneg
    have hw := (Φ.lt k).le
    have e0 : Real.exp (-(0 * Φ.a k)) = 1 := by simp
    have e1 : Real.exp (-(1 * Φ.a k)) = Real.exp (-Φ.a k) := by simp
    have b0 := bound0 k u
    have b1 := bound1 k v
    rw [e0] at b0
    rw [e1] at b1
    calc Φ.wmass 0 k u * Φ.wmass 1 k v
        ≤ (1 * (Φ.s k).m * (Φ.b k - Φ.a k)) * (Real.exp (-Φ.a k) * (Φ.s k).m * (Φ.b k - Φ.a k)) :=
          mul_le_mul b0 b1 (Φ.wmass_nonneg _ _ _)
            (mul_nonneg (mul_nonneg (by norm_num) hm) (by linarith))
      _ = E k := by simp only [hE]; ring
  have hint : ∀ k k', Integrable (fun ω : Ix → ℝ => Φ.wmass 0 k (ω k) * Φ.wmass 1 k' (ω k'))
      (cellLaw Ix) := by
    intro k k'
    refine integrable_of_bdd
      (((Φ.measurable_wmass 0 k).comp (measurable_pi_apply k)).mul
        ((Φ.measurable_wmass 1 k').comp (measurable_pi_apply k')))
      ((1 * (Φ.s k).m * (Φ.b k - Φ.a k)) *
        (Real.exp (-(1 * Φ.a k')) * (Φ.s k').m * (Φ.b k' - Φ.a k'))) fun ω => ?_
    rw [abs_of_nonneg (mul_nonneg (Φ.wmass_nonneg _ _ _) (Φ.wmass_nonneg _ _ _))]
    have b0 := bound0 k (ω k)
    rw [show Real.exp (-(0 * Φ.a k)) = 1 by simp] at b0
    exact mul_le_mul b0 (bound1 k' (ω k')) (Φ.wmass_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (by norm_num) (Φ.s k).m_nonneg) (by linarith [(Φ.lt k).le]))
  have hEX : ∀ k, ∫ u, Φ.wmass 0 k u ∂unitLaw = X k := fun k => (Φ.cell_fubini k le_rfl).2
  have hEY : ∀ k, ∫ u, Φ.wmass 1 k u ∂unitLaw = Y k := fun k => (Φ.cell_fubini k zero_le_one).2
  have hpair : ∀ k k', ∫ ω, Φ.wmass 0 k (ω k) * Φ.wmass 1 k' (ω k') ∂cellLaw Ix ≤
      X k * Y k' + (if k = k' then E k else 0) := by
    intro k k'
    by_cases hkk : k = k'
    · subst hkk
      rw [ite_eq_left rfl]
      have hXY : 0 ≤ X k * Y k := by
        rw [← hEX, ← hEY]
        exact mul_nonneg (integral_nonneg fun u => Φ.wmass_nonneg _ _ _)
          (integral_nonneg fun u => Φ.wmass_nonneg _ _ _)
      have := integral_le_of_le_const (hint k k) (fun ω => hEk k (ω k) (ω k))
      linarith
    · rw [ite_eq_right hkk, add_zero, ← hEX, ← hEY]
      exact (expect_pair hkk (Φ.measurable_wmass 0 k) (Φ.measurable_wmass 1 k')).le
  have hexp : ∀ ω : Ix → ℝ, (∑ k, Φ.wmass 0 k (ω k)) * (∑ k, Φ.wmass 1 k (ω k)) =
      ∑ k, ∑ k', Φ.wmass 0 k (ω k) * Φ.wmass 1 k' (ω k') := fun ω => Finset.sum_mul_sum _ _ _ _
  have hI : Integrable (fun ω : Ix → ℝ => ∑ k, ∑ k', Φ.wmass 0 k (ω k) * Φ.wmass 1 k' (ω k'))
      (cellLaw Ix) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k'
  simp_rw [hexp]
  refine ⟨hI, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint k k']
  calc ∑ k, ∫ ω, ∑ k', Φ.wmass 0 k (ω k) * Φ.wmass 1 k' (ω k') ∂cellLaw Ix
      = ∑ k, ∑ k', ∫ ω, Φ.wmass 0 k (ω k) * Φ.wmass 1 k' (ω k') ∂cellLaw Ix :=
        Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun k' _ => hint k k'
    _ ≤ ∑ k, ∑ k', (X k * Y k' + (if k = k' then E k else 0)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hpair k k'
    _ = (∑ k, X k) * (∑ k, Y k) + ∑ k, E k := by
        rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp

end Masses

section Lists

/-- Left ends, lengths and heights of the realized interval list (an empty random interval is
replaced by its whole cell with height zero). -/
def listT (ω : Ix → ℝ) (k : Ix) : ℝ :=
  if (Φ.s k).lo (ω k) < (Φ.s k).hi (ω k) then (Φ.s k).lo (ω k) else Φ.a k

def listB (ω : Ix → ℝ) (k : Ix) : ℝ :=
  if (Φ.s k).lo (ω k) < (Φ.s k).hi (ω k) then (Φ.s k).hi (ω k) - (Φ.s k).lo (ω k)
  else Φ.b k - Φ.a k

def listH (ω : Ix → ℝ) (k : Ix) : ℝ :=
  if (Φ.s k).lo (ω k) < (Φ.s k).hi (ω k) then (Φ.s k).m else 0

theorem listProfile_eq (ω : Ix → ℝ) :
    listProfile Φ.lab (Φ.listT ω) (Φ.listB ω) (Φ.listH ω) = Φ.randProfile ω := by
  funext σ x
  unfold listProfile randProfile
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold term
  by_cases hk : Φ.lab k = σ
  · simp only [hk, ↓reduceIte]
    unfold listT listB listH CellSampler.rand
    by_cases hlt : (Φ.s k).lo (ω k) < (Φ.s k).hi (ω k)
    · simp only [hlt, ↓reduceIte, add_sub_cancel]
    · simp only [hlt, ↓reduceIte, zero_mul, Set.Ico_eq_empty hlt, indicator_empty, mul_zero]
  · simp only [hk, ↓reduceIte]

omit [Fintype Ix] in
theorem listT_ge (ω : Ix → ℝ) (k : Ix) : Φ.a k ≤ Φ.listT ω k := by
  unfold listT; split_ifs
  · exact (Φ.s k).a_le_lo _
  · exact le_rfl

omit [Fintype Ix] in
theorem listEnd_le (ω : Ix → ℝ) (k : Ix) : Φ.listT ω k + Φ.listB ω k ≤ Φ.b k := by
  unfold listT listB; split_ifs
  · linarith [(Φ.s k).hi_le_b (ω k)]
  · linarith

omit [Fintype Ix] in
theorem listB_pos (ω : Ix → ℝ) (k : Ix) : 0 < Φ.listB ω k := by
  unfold listB; split_ifs with h
  · linarith
  · linarith [Φ.lt k]

omit [Fintype Ix] in
theorem listB_le (ω : Ix → ℝ) (k : Ix) : Φ.listB ω k ≤ Φ.b k - Φ.a k := by
  unfold listB; split_ifs
  · linarith [(Φ.s k).hi_le_b (ω k), (Φ.s k).a_le_lo (ω k)]
  · exact le_rfl

omit [Fintype Ix] in
theorem listH_mem (ω : Ix → ℝ) (k : Ix) : 0 ≤ Φ.listH ω k ∧ Φ.listH ω k ≤ (Φ.s k).m := by
  unfold listH; split_ifs
  · exact ⟨(Φ.s k).m_nonneg, le_rfl⟩
  · exact ⟨le_rfl, (Φ.s k).m_nonneg⟩

omit [Fintype Ix] in
theorem list_disjoint (ω : Ix → ℝ) (k k' : Ix) (hne : k ≠ k') (hlab : Φ.lab k = Φ.lab k') :
    Disjoint (Ico (Φ.listT ω k) (Φ.listT ω k + Φ.listB ω k))
      (Ico (Φ.listT ω k') (Φ.listT ω k' + Φ.listB ω k')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have e1 := Φ.listEnd_le ω k
  have e2 := Φ.listEnd_le ω k'
  have t1 := Φ.listT_ge ω k
  have t2 := Φ.listT_ge ω k'
  rcases Φ.sep k k' hne hlab with h | h
  · linarith [hx.2, hx'.1]
  · linarith [hx.1, hx'.2]

/-- `x log (2/x)` is increasing on `(0, 1/16]`. -/
theorem xlog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 16) :
    x * Real.log (2 / x) ≤ y * Real.log (2 / y) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hl : Real.log (2 / x) = Real.log (2 / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hl2 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl3 : 1 ≤ Real.log (2 / y) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : 32 ≤ 2 / y := by rw [le_div_iff₀ hy0]; linarith
    linarith [Real.exp_one_lt_d9]
  have h4 : x * Real.log (y / x) ≤ y - x := by
    calc x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hl2 hx.le
      _ = y - x := by field_simp
  rw [hl]
  nlinarith

theorem xlog_nonneg {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) : 0 ≤ x * Real.log (2 / x) :=
  mul_nonneg hx.le (Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith))

theorem x2log_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 16) :
    x ^ 2 * Real.log (2 / x) ≤ y ^ 2 * Real.log (2 / y) := by
  have h1 := xlog_mono hx hxy hy
  have h2 := xlog_nonneg hx (by linarith)
  calc x ^ 2 * Real.log (2 / x) = x * (x * Real.log (2 / x)) := by ring
    _ ≤ y * (y * Real.log (2 / y)) := mul_le_mul hxy h1 h2 (hx.le.trans hxy)
    _ = y ^ 2 * Real.log (2 / y) := by ring

theorem listCost_le {H : ℝ} (_hH : ∀ k, (Φ.s k).m ≤ H) (ω : Ix → ℝ) :
    Stage3f.listCost (Φ.listT ω) (Φ.listB ω) (Φ.listH ω) H ≤
      ∑ k, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) +
        H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k)) := by
  unfold Stage3f.listCost
  refine Finset.sum_le_sum fun k _ => ?_
  set t := Φ.listT ω k
  set β := Φ.listB ω k
  set h := Φ.listH ω k
  set ρ := Φ.b k - Φ.a k
  set m := (Φ.s k).m
  have hβ := Φ.listB_pos ω k
  have hβρ : β ≤ ρ := Φ.listB_le ω k
  have hρ : ρ ≤ 1 / 16 := Φ.width k
  have hh := Φ.listH_mem ω k
  have ht : Real.exp (-t) ≤ Real.exp (-Φ.a k) := Real.exp_le_exp.mpr (by linarith [Φ.listT_ge ω k])
  have f1 := xlog_mono hβ hβρ hρ
  have f2 := x2log_mono hβ hβρ hρ
  have g1 := xlog_nonneg hβ (by linarith)
  have g2 : 0 ≤ β ^ 2 * Real.log (2 / β) := by
    have := xlog_nonneg hβ (by linarith); nlinarith
  have hh2 : h ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hh.1 hh.2 2
  calc Real.exp (-t) * (h ^ 2 * β + H ^ 2 * β ^ 2) * Real.log (2 / β)
      = Real.exp (-t) * (h ^ 2 * (β * Real.log (2 / β)) + H ^ 2 * (β ^ 2 * Real.log (2 / β))) := by
        ring
    _ ≤ Real.exp (-Φ.a k) * (m ^ 2 * (ρ * Real.log (2 / ρ)) + H ^ 2 * (ρ ^ 2 * Real.log (2 / ρ))) := by
        apply mul_le_mul ht _ (by positivity) (Real.exp_pos _).le
        exact add_le_add (mul_le_mul hh2 f1 g1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left f2 (sq_nonneg _))
    _ = Real.exp (-Φ.a k) * (m ^ 2 * ρ + H ^ 2 * ρ ^ 2) * Real.log (2 / ρ) := by ring

end Lists

open Classical in
/-- **Transfer of Eq. (4) to the mean profile** (Section 4.7): averaging Eq. (4) over the
independent cell draws. -/
theorem corr_sub_baseline_le (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    {Ix : Type} [Fintype Ix] (Φ : CellFamily (L ≃ₐ[ℚ] L) Ix) {K : ℕ} {C H : ℝ} (hC : 0 ≤ C)
    (hFL : FiniteListBound L K C) (hH : ∀ k, (Φ.s k).m ≤ H) :
    primePowerCorr (fun p c => Shtukas.Stage3g.frobeniusWeight L c p) K Φ.meanProfile -
        uniformBaseline Φ.meanProfile ≤
      C * ∑ k, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) +
          H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k)) +
        (∑ k, Real.exp (-Φ.a k) * (Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) ^ 2) /
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨hPi, hPe⟩ := Φ.expect_primePowerCorr (Shtukas.Stage3g.frobeniusWeight L) K
  obtain ⟨hMi, hMe⟩ := Φ.expect_mass_product
  have hR : ∀ ω, uniformBaseline (Φ.randProfile ω) =
      ((∑ k, Φ.wmass 0 k (ω k)) * ∑ k, Φ.wmass 1 k (ω k)) / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by
    intro ω
    unfold uniformBaseline
    rw [Φ.expMassPlus_rand, Φ.expMassMinus_rand]
  have hRf : (fun ω => uniformBaseline (Φ.randProfile ω)) = fun ω =>
      ((∑ k, Φ.wmass 0 k (ω k)) * ∑ k, Φ.wmass 1 k (ω k)) / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) :=
    funext hR
  have hRi : Integrable (fun ω => uniformBaseline (Φ.randProfile ω)) (cellLaw Ix) := by
    rw [hRf]; exact hMi.div_const _
  have hpt : ∀ ω, primePowerCorr (fun p c => Shtukas.Stage3g.frobeniusWeight L c p) K (Φ.randProfile ω) -
      uniformBaseline (Φ.randProfile ω) ≤
        C * ∑ k, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) +
          H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k)) := by
    intro ω
    rw [← Φ.listProfile_eq ω]
    refine (hFL Ix Φ.lab (Φ.listT ω) (Φ.listB ω) (Φ.listH ω) H
      (fun k => ⟨Φ.listB_pos ω k, (Φ.listB_le ω k).trans ((Φ.width k).trans (by norm_num))⟩)
      (fun k => ⟨(Φ.listH_mem ω k).1, (Φ.listH_mem ω k).2.trans (hH k)⟩)
      (fun k k' hne hlab => Φ.list_disjoint ω k k' hne hlab)).trans ?_
    exact mul_le_mul_of_nonneg_left (Φ.listCost_le hH ω) hC
  have hint : ∫ ω, (primePowerCorr (fun p c => Shtukas.Stage3g.frobeniusWeight L c p) K (Φ.randProfile ω) -
      uniformBaseline (Φ.randProfile ω)) ∂cellLaw Ix ≤
        C * ∑ k, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) +
          H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k)) :=
    integral_le_of_le_const (hPi.sub hRi) hpt
  rw [integral_sub hPi hRi, hPe] at hint
  have hRe : ∫ ω, uniformBaseline (Φ.randProfile ω) ∂cellLaw Ix ≤
      uniformBaseline Φ.meanProfile +
        (∑ k, Real.exp (-Φ.a k) * (Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) ^ 2) /
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by
    rw [hRf, integral_div]
    unfold uniformBaseline
    rw [Φ.expMassPlus_mean, Φ.expMassMinus_mean, ← add_div]
    exact div_le_div_of_nonneg_right hMe hcard.le
  linarith

end CellFamily

end

end Shtukas.Stage3i
