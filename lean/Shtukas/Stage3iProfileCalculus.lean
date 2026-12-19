module

public import Shtukas.Tier1ShellInterface
public import Shtukas.Stage3fScalarBlockPresentation

@[expose] public section

/-!
# Profile calculus for the shell bound

* `realPowerMass`: the real power pushforward `∑_{d^j = c} sh d p` of the class weights;
* `corrTerm`: the bilinear correlation of two profiles at the delay `j log p`;
* `primePowerCorr_eq_sum`: for profiles supported in a window `[lo, hi]` only the finitely
  many delays `j log p ≤ hi - lo` contribute;
* `listProfile`, `FiniteListBound`: the labelled finite interval lists and the statement of
  Eq. (4) of the shell argument.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset
open Shtukas.Tier1

noncomputable section

section PowerMass

variable {G : Type*} [Group G] [Fintype G]

/-- The real power pushforward of the class weights at `p`. -/
def realPowerMass (sh : G → ℕ → ℝ) (p j : ℕ) (c : G) : ℝ :=
  (Stage3d.powerMass (fun d => ((sh d p : ℝ) : ℂ)) j c).re

open Classical in
theorem realPowerMass_eq (sh : G → ℕ → ℝ) (p j : ℕ) (c : G) :
    realPowerMass sh p j c = ∑ d with d ^ j = c, sh d p := by
  unfold realPowerMass Stage3d.powerMass
  rw [Complex.re_sum]
  simp

theorem realPowerMass_nonneg {sh : G → ℕ → ℝ} {p : ℕ} (h : ∀ d, 0 ≤ sh d p) (j : ℕ) (c : G) :
    0 ≤ realPowerMass sh p j c := by
  classical
  rw [realPowerMass_eq]
  exact Finset.sum_nonneg fun d _ => h d

theorem sum_realPowerMass {sh : G → ℕ → ℝ} {p : ℕ} (h : ∑ d, sh d p = 1) (j : ℕ) :
    ∑ c, realPowerMass sh p j c = 1 := by
  have h' : ∑ d, ((sh d p : ℝ) : ℂ) = 1 := by exact_mod_cast h
  have := Stage3d.powerMass_trivial (fun d => ((sh d p : ℝ) : ℂ)) j h'
  unfold realPowerMass
  rw [← Complex.re_sum, this, Complex.one_re]

end PowerMass

section Correlation

variable {G : Type*} [Group G] [Fintype G]

/-- The bilinear correlation of two labelled profiles at the delay `j log p`. -/
def corrTerm (sh : G → ℕ → ℝ) (p j : ℕ) (F₁ F₂ : G → ℝ → ℝ) : ℝ :=
  ∑ c : G, realPowerMass sh p j c *
    ∑ τ : G, ∫ t : ℝ, F₁ τ t * F₂ (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))

/-- The coefficient `log p / p^{j/2}`. -/
def primeCoeff (p j : ℕ) : ℝ := Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))

theorem primePowerCorr_eq_tsum [DecidableEq G] (sh : G → ℕ → ℝ) (K : ℕ) (F : G → ℝ → ℝ) :
    primePowerCorr (fun p c => sh c p) K F = ∑' p : ℕ, if p.Prime ∧ K < p then
      ∑' j : ℕ, if 1 ≤ j then primeCoeff p j * corrTerm sh p j F F else 0 else 0 := rfl

/-- A window-supported pair has no correlation at delays longer than the window. -/
theorem corrTerm_eq_zero_of_long (sh : G → ℕ → ℝ) {p j : ℕ} {F₁ F₂ : G → ℝ → ℝ} {lo hi : ℝ}
    (h₁ : ∀ τ t, t ∉ Icc lo hi → F₁ τ t = 0) (h₂ : ∀ τ t, t ∉ Icc lo hi → F₂ τ t = 0)
    (hlong : hi - lo < (j : ℝ) * Real.log (p : ℝ)) : corrTerm sh p j F₁ F₂ = 0 := by
  unfold corrTerm
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Finset.sum_eq_zero fun τ _ => ?_, mul_zero]
  rw [show (fun t => F₁ τ t * F₂ (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))) = fun _ => 0 from ?_,
    integral_zero]
  funext t
  by_cases ht : t ∈ Icc lo hi
  · rw [h₂ _ _ (fun h => by linarith [h.2, ht.1]), mul_zero]
  · rw [h₁ _ _ ht, zero_mul]

/-- For window-supported profiles the prime-power correlation is a finite sum. -/
theorem primePowerCorr_eq_sum [DecidableEq G] (sh : G → ℕ → ℝ) (K : ℕ) {F : G → ℝ → ℝ}
    {lo hi : ℝ} (hF : ∀ τ t, t ∉ Icc lo hi → F τ t = 0) {B : ℕ}
    (hB : Real.exp (hi - lo) < B) (hB' : hi - lo < B * Real.log 2) :
    primePowerCorr (fun p c => sh c p) K F = ∑ p ∈ range B, if p.Prime ∧ K < p then
      ∑ j ∈ range B, if 1 ≤ j then primeCoeff p j * corrTerm sh p j F F else 0 else 0 := by
  rw [primePowerCorr_eq_tsum]
  have inner (p : ℕ) (hp : p.Prime) :
      (∑' j : ℕ, if 1 ≤ j then primeCoeff p j * corrTerm sh p j F F else 0) =
        ∑ j ∈ range B, if 1 ≤ j then primeCoeff p j * corrTerm sh p j F F else 0 := by
    apply tsum_eq_sum
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    split_ifs with h1
    · rw [corrTerm_eq_zero_of_long sh hF hF, mul_zero]
      have hl2 : Real.log 2 ≤ Real.log p :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
      have hBj : (B : ℝ) ≤ j := by exact_mod_cast hj
      have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    · rfl
  rw [tsum_eq_sum (s := range B)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · exact inner p h.1
    · rfl
  intro p hp
  rw [Finset.mem_range, not_lt] at hp
  split_ifs with h
  · rw [tsum_eq_sum (s := ∅)]
    · rfl
    intro j _
    split_ifs with h1
    · rw [corrTerm_eq_zero_of_long sh hF hF, mul_zero]
      have hpB : (B : ℝ) ≤ p := by exact_mod_cast hp
      have hlog : hi - lo < Real.log p := by
        rw [Real.lt_log_iff_exp_lt (by linarith [(Real.exp_pos (hi - lo)).trans hB])]
        linarith
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
      have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)
      nlinarith
    · rfl
  · rfl

/-- Bounds `B` as required by `primePowerCorr_eq_sum` exist. -/
theorem exists_delay_bound (R : ℝ) : ∃ B : ℕ, Real.exp R < B ∧ R < B * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.exp R + |R| / Real.log 2)
  have h0 : 0 ≤ |R| / Real.log 2 := div_nonneg (abs_nonneg R) hl.le
  refine ⟨B, by linarith, ?_⟩
  have h1 : |R| / Real.log 2 < B := by linarith [Real.exp_pos R]
  rw [div_lt_iff₀ hl] at h1
  linarith [le_abs_self R]

end Correlation

section Lists

variable {G : Type*} {ι : Type*} [Fintype ι]

open Classical in
/-- The prime-side profile `F_σ(x) = e^{-x/2} ∑_{τ_i = σ} h_i 1_{[t_i, t_i + β_i)}(x)` of a
labelled finite interval list. -/
def listProfile (τ : ι → G) (t β h : ι → ℝ) : G → ℝ → ℝ := fun σ x =>
  Real.exp (-(x / 2)) *
    ∑ i, if τ i = σ then h i * (Set.Ico (t i) (t i + β i)).indicator (fun _ => (1 : ℝ)) x else 0

end Lists

open Classical in
/-- **Equation (4)** for `L/ℚ` with cutoff `K` and constant `C`: for every finite labelled list
of intervals `[t_i, t_i + β_i)`, `0 < β_i ≤ 1/8`, disjoint within each label, with heights
`0 ≤ h_i ≤ H`, the centred prime-power correlation of the list profile is bounded by
`C ∑_i e^{-t_i} (h_i² β_i + H² β_i²) log (2/β_i)`. -/
def FiniteListBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (K : ℕ) (C : ℝ) :
    Prop :=
  ∀ (ι : Type) [Fintype ι] (τ : ι → L ≃ₐ[ℚ] L) (t β h : ι → ℝ) (H : ℝ),
    (∀ i, 0 < β i ∧ β i ≤ 1 / 8) → (∀ i, 0 ≤ h i ∧ h i ≤ H) →
    (∀ i j, i ≠ j → τ i = τ j → Disjoint (Ico (t i) (t i + β i)) (Ico (t j) (t j + β j))) →
    primePowerCorr (fun p c => Shtukas.Stage3g.frobeniusWeight L c p) K (listProfile τ t β h) -
        uniformBaseline (listProfile τ t β h) ≤
      C * Stage3f.listCost t β h H

end

end Shtukas.Stage3i
