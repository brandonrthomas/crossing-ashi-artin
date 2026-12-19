module

public import Shtukas.Tier1Correlation

@[expose] public section

/-!
# Comparison of the fixed gamma form under correlation domination

Let `p i` and `o k` be two finite families of step profiles such that, for any two
slots `(g, s)` and `(g', t)`,

`∑ i, p i (g, s) * p i (g', t) ≤ ∑ k, o k (g, s) * o k (g', t)`,

with equality when the two slots coincide. Then

* `sum_sqForm_eq`: `∑ i, sqForm (p i) (p i) = ∑ k, sqForm (o k) (o k)`;
* `sum_gammaE_le`: `∑ k, gammaE E (o k) ≤ ∑ i, gammaE E (p i)`.

For the second statement write the fixed gamma form as the delay integral of the
correlations `shiftCorr σ u u x = ∑ g, pair (u g) (u (σ g)) x`, the conjugation
correlations entering with the nonnegative weights `conjWeight σ` (`gammaE_eq`).
Integrating the domination gives
`∑ i, shiftCorr σ (p i) (p i) x ≤ ∑ k, shiftCorr σ (o k) (o k) x` for every `σ` and `x`
(`sum_shiftCorr_le`), with equality for `σ = 1`, `x = 0`. In the delay integral the
values at delay zero therefore cancel between the two families, and the remaining
correlations enter with the negative weights `-1 / (1 - e^{-x})` and
`-1 / (1 + e^{-x})` (`sum_gammaDelay_le`). The delay integrand of a step profile
against an admissible profile is integrable (`integrableOn_delay_shiftCorr`), so the
integrals may be compared.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.Concrete

open NumberField MeasureTheory Set Finset Filter Stage3i Classical
open Shtukas.Tier1.Correlation

/-- **Comparison of delay integrals.** If two finite families of correlations have the
same total at delay zero and the second dominates the first at every positive delay,
then the gamma terms of the second family are at most those of the first. -/
theorem sum_gammaDelay_le {ι κ : Type} [Fintype ι] [Fintype κ] (f c : ι → ℝ → ℝ)
    (f' c' : κ → ℝ → ℝ)
    (h0 : ∑ i, f i 0 = ∑ k, f' k 0)
    (hf : ∀ x, 0 < x → ∑ i, f i x ≤ ∑ k, f' k x)
    (hc : ∀ x, 0 < x → ∑ i, c i x ≤ ∑ k, c' k x)
    (hi : ∀ i, IntegrableOn (delayIntegrand (f i) (c i)) (Ioi 0))
    (hi' : ∀ k, IntegrableOn (delayIntegrand (f' k) (c' k)) (Ioi 0)) :
    ∑ k, gammaDelay (f' k) (c' k) ≤ ∑ i, gammaDelay (f i) (c i) := by
  have hmono : ∫ x in Ioi (0 : ℝ), ∑ k, delayIntegrand (f' k) (c' k) x ≤
      ∫ x in Ioi (0 : ℝ), ∑ i, delayIntegrand (f i) (c i) x := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun k _ => hi' k)
      (integrable_finsetSum _ fun i _ => hi i) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hden := one_sub_exp_neg_pos hx0
    have hden2 : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    simp only [delayIntegrand, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [h0]
    exact sub_le_sub (div_le_div_of_nonneg_right (sub_le_sub_left (hf x hx0) _) hden.le)
      (div_le_div_of_nonneg_right (hc x hx0) hden2.le)
  simp only [gammaDelay_eq]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h0,
    ← integral_finsetSum _ (fun i _ => hi i), ← integral_finsetSum _ (fun k _ => hi' k)]
  linarith

/-- The integrand of a correlation of two admissible profiles is integrable. -/
theorem integrable_corr_adm {G : Type*} (u v : Adm G) (g g' : G) (x : ℝ) :
    Integrable fun t => u.1 g (t - x) * v.1 g' t * Real.exp (-t) := by
  obtain ⟨M, lo, hi, hu⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hv⟩ := exists_window v.2
  exact (hu g).integrable_corr (hv g') x

variable (E : Type) [Field E] [NumberField E]

/-- Correlation of a profile `u` with the translate by `σ` of a profile `v`, summed over
the labels. -/
def shiftCorr (σ : G E) (u v : Profile E) (x : ℝ) : ℝ := ∑ g, pair (u.1 g) (v.1 (σ * g)) x

/-- The number of complex embeddings at which `σ` is complex conjugation, divided by the
absolute degree. -/
def conjWeight (σ : G E) : ℝ :=
  (∑' ι : E →ₐ[ℚ] ℂ, if ∀ z, ι (σ z) = starRingEnd ℂ (ι z) then (1 : ℝ) else 0) / absDeg E

theorem conjWeight_nonneg (σ : G E) : 0 ≤ conjWeight E σ :=
  div_nonneg (tsum_nonneg fun ι => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- The conjugation correlation: the correlations with the translates by the complex
conjugations, averaged over the complex embeddings. -/
def conjCorr (u v : Profile E) (x : ℝ) : ℝ := ∑ σ, conjWeight E σ * shiftCorr E σ u v x

/-- The fixed gamma form is the delay integral of the self correlation and of the
conjugation correlation. -/
theorem gammaE_eq (u : Profile E) :
    gammaE E u = gammaDelay (shiftCorr E 1 u u) (conjCorr E u u) := by
  unfold gammaE
  refine congrArg₂ gammaDelay ?_ ?_
  · funext x
    simp only [shiftCorr, one_mul]
  · funext x
    simp only [conjCorr, conjWeight, shiftCorr, tsum_fintype]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    split_ifs <;> simp

/-- At delay zero the self correlation is the squared mass. -/
theorem shiftCorr_one_zero (u : Profile E) : shiftCorr E 1 u u 0 = sqForm u u := by
  rw [sqForm_apply]
  unfold shiftCorr pair
  simp only [one_mul, sub_zero]

/-- **Integrability of the gamma integrand** for a step profile against an admissible
profile. -/
theorem integrableOn_delay_shiftCorr (u v : Profile E) (hu : IsStep u.1) :
    IntegrableOn (delayIntegrand (shiftCorr E 1 u v) (conjCorr E u v)) (Ioi 0) := by
  obtain ⟨M, lo, hi, hU⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hV⟩ := exists_window v.2
  choose s hs using fun g => stepFns_breaksIn (hu g)
  have hw : 0 < |hi' - lo| + 1 := by positivity
  have hlt : ∀ x, |hi' - lo| + 1 < x → hi' - lo < x := fun x hx => by
    linarith [le_abs_self (hi' - lo)]
  refine integrableOn_delayIntegrand (w := |hi' - lo| + 1)
    (C := ∑ g, ∑ p ∈ s g, 2 * M * M' * Real.exp (-p))
    (K := ∑ σ, conjWeight E σ * ∑ _g : G E,
      ∫ t, (Icc lo' hi').indicator (fun _ => M * M' * Real.exp (-lo')) t)
    hw ?_ ?_ ?_ ?_ ?_ ?_
  · exact Finset.measurable_sum _ fun g _ => (hU g).measurable_pair (hV (1 * g))
  · exact Finset.measurable_sum _ fun σ _ =>
      (Finset.measurable_sum _ fun g _ => (hU g).measurable_pair (hV (σ * g))).const_mul _
  · intro x hx
    unfold shiftCorr
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun g _ => (hU g).abs_pair_sub_le (hV (1 * g)) (hs g) hx)
  · intro x hx
    unfold shiftCorr
    exact Finset.sum_eq_zero fun g _ => (hU g).pair_eq_zero (hV (1 * g)) (hlt x hx)
  · intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_of_nonneg (conjWeight_nonneg E σ)]
    refine mul_le_mul_of_nonneg_left ?_ (conjWeight_nonneg E σ)
    unfold shiftCorr
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun g _ => (hU g).abs_pair_le (hV (σ * g)) x)
  · intro x hx
    refine Finset.sum_eq_zero fun σ _ => ?_
    unfold shiftCorr
    rw [Finset.sum_eq_zero fun g _ => (hU g).pair_eq_zero (hV (σ * g)) (hlt x hx), mul_zero]

section Families

variable {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → Profile E) (o : κ → Profile E)

/-- Domination at pairs of slots integrates to domination of the correlations. -/
theorem sum_shiftCorr_le
    (h : ∀ g s g' t, ∑ i, (p i).1 g s * (p i).1 g' t ≤ ∑ k, (o k).1 g s * (o k).1 g' t)
    (σ : G E) (x : ℝ) :
    ∑ i, shiftCorr E σ (p i) (p i) x ≤ ∑ k, shiftCorr E σ (o k) (o k) x := by
  unfold shiftCorr
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset κ))]
  refine Finset.sum_le_sum fun g _ => ?_
  unfold pair
  rw [← integral_finsetSum _ (fun i _ => integrable_corr_adm (p i) (p i) g (σ * g) x),
    ← integral_finsetSum _ (fun k _ => integrable_corr_adm (o k) (o k) g (σ * g) x)]
  refine integral_mono
    (integrable_finsetSum _ fun i _ => integrable_corr_adm (p i) (p i) g (σ * g) x)
    (integrable_finsetSum _ fun k _ => integrable_corr_adm (o k) (o k) g (σ * g) x)
    fun t => ?_
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h g (t - x) (σ * g) t) (Real.exp_pos _).le

/-- Equality at coinciding slots gives equality of the squared masses. -/
theorem sum_sqForm_eq
    (h0 : ∀ g t, ∑ i, (p i).1 g t * (p i).1 g t = ∑ k, (o k).1 g t * (o k).1 g t) :
    ∑ i, sqForm (p i) (p i) = ∑ k, sqForm (o k) (o k) := by
  simp only [sqForm_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset κ))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_finsetSum _ (fun i _ => integrable_prod_exp (p i) (p i) g),
    ← integral_finsetSum _ (fun k _ => integrable_prod_exp (o k) (o k) g)]
  congr 1
  funext t
  rw [← Finset.sum_mul, ← Finset.sum_mul, h0]

/-- **Gamma comparison.** If the second family of step profiles dominates the first at
every pair of slots, with equality at coinciding slots, then its gamma terms are at
most those of the first family. -/
theorem sum_gammaE_le (hp : ∀ i, IsStep (p i).1) (ho : ∀ k, IsStep (o k).1)
    (h : ∀ g s g' t, ∑ i, (p i).1 g s * (p i).1 g' t ≤ ∑ k, (o k).1 g s * (o k).1 g' t)
    (h0 : ∀ g t, ∑ i, (p i).1 g t * (p i).1 g t = ∑ k, (o k).1 g t * (o k).1 g t) :
    ∑ k, gammaE E (o k) ≤ ∑ i, gammaE E (p i) := by
  simp only [gammaE_eq]
  refine sum_gammaDelay_le _ _ _ _ ?_ (fun x _ => sum_shiftCorr_le E p o h 1 x) (fun x _ => ?_)
    (fun i => integrableOn_delay_shiftCorr E (p i) (p i) (hp i))
    (fun k => integrableOn_delay_shiftCorr E (o k) (o k) (ho k))
  · simp only [shiftCorr_one_zero]
    exact sum_sqForm_eq E p o h0
  · unfold conjCorr
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset κ))]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_shiftCorr_le E p o h σ x) (conjWeight_nonneg E σ)

end Families

end Shtukas.Tier1.Concrete
