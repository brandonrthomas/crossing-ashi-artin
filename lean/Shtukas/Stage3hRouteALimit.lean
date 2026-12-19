module

public import Shtukas.Stage3hPhaseAverage

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Route A limit `Y → ∞`

Dominated convergence on the plane (with the shear `(x, u) ↦ (x + u, u)` for the majorant),
then Fubini turns the truncated two-phase average into `∫_0^∞ K_ε(x) Φ(x) dx`, which is
`N Re J_ε(Q₀)(0) + s Re J_ε(Q_χ)(γ)` in Stage 3e's damped harmonic form.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology ComplexConjugate
open Shtukas.Tier1
open Shtukas.Stage3e (harm G₀ ray Lap damp Qsum J weight)

section Shear

/-- The shear `(x, u) ↦ (x + u, u)`. -/
def shearE : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable fun z : ℝ × ℝ => (z.1 + z.2, z.2); fun_prop
  measurable_invFun := by
    change Measurable fun z : ℝ × ℝ => (z.1 - z.2, z.2); fun_prop

theorem shearE_apply (z : ℝ × ℝ) : shearE z = (z.1 + z.2, z.2) := rfl

theorem mp_shearE : MeasurePreserving shearE (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_add_prod volume volume

end Shear

section Half

/-- The half-line harmonic profile `1_{[0,∞)} h_ε`. -/
def hInf (ε u : ℝ) : ℝ := (Ici 0).indicator (harm ε) u

theorem measurable_hInf (ε : ℝ) : Measurable (hInf ε) := by
  unfold hInf
  refine Measurable.indicator ?_ measurableSet_Ici
  unfold harm; fun_prop

theorem hInf_nonneg (ε u : ℝ) : 0 ≤ hInf ε u :=
  indicator_nonneg (fun v (hv : v ∈ Ici 0) => harm_nonneg _ _ hv) u

theorem integrable_hInf {ε : ℝ} (hε : 0 < ε) : Integrable (hInf ε) := by
  unfold hInf
  exact (integrable_indicator_iff measurableSet_Ici).mpr
    ((integrableOn_Ici_iff_integrableOn_Ioi (f := harm ε) (b := 0) (μ := volume)
      (by simp)).mpr (Shtukas.Stage3e.harm_int hε))

theorem hY_nonneg (Y ε u : ℝ) : 0 ≤ hY Y ε u :=
  indicator_nonneg (fun v (hv : v ∈ Icc 0 Y) => harm_nonneg _ _ hv.1) u

theorem hY_le_hInf (Y ε u : ℝ) : hY Y ε u ≤ hInf ε u := by
  unfold hY hInf
  by_cases hu : u ∈ Icc 0 Y
  · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Ici 0 from hu.1)]
  · rw [indicator_of_notMem hu]; exact hInf_nonneg ε u

theorem hY_eq_hInf {Y ε u : ℝ} (hu : u ≤ Y) : hY Y ε u = hInf ε u := by
  unfold hY hInf
  by_cases h : 0 ≤ u
  · rw [indicator_of_mem (show u ∈ Icc 0 Y from ⟨h, hu⟩),
      indicator_of_mem (show u ∈ Ici 0 from h)]
  · rw [indicator_of_notMem (fun h' : u ∈ Icc 0 Y => h h'.1),
      indicator_of_notMem (fun h' : u ∈ Ici 0 => h h')]

end Half

section Limit

variable {G : Type} [Group G] [Fintype G] {β ε γ : ℝ} {K : ℕ} {sh : ℕ → G → ℝ} {lam : G → ℂ}

theorem phiFun_eq_zero {x : ℝ} (hx : x ≤ 0) : phiFun β K sh lam γ x = 0 := by
  unfold phiFun Jpos
  exact Finset.sum_eq_zero fun c _ => by rw [ite_eq_right (fun h => absurd hx (not_le.mpr h))]; simp

theorem abs_phiFun_le (x : ℝ) :
    |phiFun β K sh lam γ x| ≤ ∑ c, (Fintype.card G + ‖lam c‖ / 2) * |Jfun β K sh c x| := by
  unfold phiFun
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul, mul_comm]
  have h1 : |Jpos β K sh c x| ≤ |Jfun β K sh c x| := by
    unfold Jpos; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  have h2 : |(Fintype.card G : ℝ) + (lam c * ephase γ x).re / 2| ≤
      Fintype.card G + ‖lam c‖ / 2 := by
    have h3 : |(lam c * ephase γ x).re| ≤ ‖lam c‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_ephase, mul_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_two]
    linarith
  exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

variable (hJ : ∀ c, Integrable (damp (Jfun β K sh c) ε) ray) (hε : 0 < ε)
include hJ hε

omit hε in
theorem integrable_damp_phiFun :
    Integrable (fun x => Real.exp (-ε * x) * |phiFun β K sh lam γ x|) ray := by
  have hm := measurable_phiFun β K sh lam γ
  refine (integrable_finsetSum Finset.univ fun c _ =>
    ((hJ c).abs.const_mul (Fintype.card G + ‖lam c‖ / 2))).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := abs_phiFun_le (β := β) (K := K) (sh := sh) (lam := lam) (γ := γ) x
  have hx := mul_le_mul_of_nonneg_left h (Real.exp_pos (-ε * x)).le
  refine hx.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold damp
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

/-- The shear majorant. -/
theorem integrable_sheared_bound :
    Integrable (fun z : ℝ × ℝ => hInf ε z.1 * hInf ε z.2 *
      |phiFun β K sh lam γ (z.1 - z.2)|) := by
  have hm := measurable_phiFun β K sh lam γ
  have hD : Integrable ((Ioi (0 : ℝ)).indicator
      fun x => Real.exp (-ε * x) * |phiFun β K sh lam γ x|) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrable_damp_phiFun hJ)
  have hprod := hD.mul_prod (integrable_hInf hε)
  rw [← Measure.volume_eq_prod] at hprod
  have hmh := measurable_hInf ε
  rw [← mp_shearE.integrable_comp_emb shearE.measurableEmbedding]
  refine hprod.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, shearE_apply, add_sub_cancel_right]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hInf_nonneg ε (z.1 + z.2))
    (hInf_nonneg ε z.2)) (abs_nonneg _))]
  by_cases hx : 0 < z.1
  · rw [indicator_of_mem (show z.1 ∈ Ioi 0 from hx)]
    by_cases hu : 0 ≤ z.2
    · have h1 : hInf ε (z.1 + z.2) ≤ Real.exp (-ε * z.1) := by
        unfold hInf
        rw [indicator_of_mem (show z.1 + z.2 ∈ Ici 0 by simp; linarith), add_comm]
        exact harm_le_exp hε.le hu hx.le
      have h2 := hInf_nonneg ε z.2
      have h3 := abs_nonneg (phiFun β K sh lam γ z.1)
      calc hInf ε (z.1 + z.2) * hInf ε z.2 * |phiFun β K sh lam γ z.1| ≤
            Real.exp (-ε * z.1) * hInf ε z.2 * |phiFun β K sh lam γ z.1| := by gcongr
        _ = _ := by ring
    · have : hInf ε z.2 = 0 := by
        unfold hInf; rw [indicator_of_notMem (show z.2 ∉ Ici 0 by simp; linarith)]
      rw [this]; simp
  · rw [phiFun_eq_zero (not_lt.mp hx)]
    simp only [abs_zero, mul_zero]
    exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (hInf_nonneg _ _)

/-- **Dominated convergence `Y → ∞` and Fubini.** -/
theorem routeA_limit {B : ℝ}
    (hle : ∀ n : ℕ, ∫ z : ℝ × ℝ, hY n ε z.1 * hY n ε z.2 *
      phiFun β K sh lam γ (z.1 - z.2) ≤ B) :
    ∫ x, hk ε x * phiFun β K sh lam γ x ∂ray ≤ B := by
  have hm := measurable_phiFun β K sh lam γ
  have hmh := measurable_hInf ε
  have hmY : ∀ Y : ℝ, Measurable (hY Y ε) := fun Y => by
    unfold hY; refine Measurable.indicator ?_ measurableSet_Icc; unfold harm; fun_prop
  have htend : Tendsto (fun n : ℕ => ∫ z : ℝ × ℝ, hY n ε z.1 * hY n ε z.2 *
      phiFun β K sh lam γ (z.1 - z.2)) atTop
      (𝓝 (∫ z : ℝ × ℝ, hInf ε z.1 * hInf ε z.2 * phiFun β K sh lam γ (z.1 - z.2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z : ℝ × ℝ => hInf ε z.1 * hInf ε z.2 * |phiFun β K sh lam γ (z.1 - z.2)|)
      (fun n => ?_) (integrable_sheared_bound (lam := lam) (γ := γ) hJ hε)
      (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · have := hmY n; fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hY_nonneg _ _ _),
        abs_of_nonneg (hY_nonneg _ _ _)]
      have := hY_nonneg (n : ℝ) ε z.2
      gcongr
      · exact hInf_nonneg ε z.1
      · exact hY_le_hInf _ _ _
      · exact hY_le_hInf _ _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈max z.1 z.2⌉₊] with n hn
      have hn' : max z.1 z.2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [hY_eq_hInf ((le_max_left _ _).trans hn'), hY_eq_hInf ((le_max_right _ _).trans hn')]
  have hlim := le_of_tendsto' htend hle
  refine le_of_eq_of_le ?_ hlim
  have hint : Integrable (fun z : ℝ × ℝ => hInf ε z.1 * hInf ε z.2 *
      phiFun β K sh lam γ (z.1 - z.2)) :=
    (integrable_sheared_bound (lam := lam) (γ := γ) hJ hε).mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hInf_nonneg _ _),
        abs_of_nonneg (hInf_nonneg _ _)])
  have hint' : Integrable ((fun z : ℝ × ℝ => hInf ε z.1 * hInf ε z.2 *
      phiFun β K sh lam γ (z.1 - z.2)) ∘ shearE) := by
    rw [mp_shearE.integrable_comp_emb shearE.measurableEmbedding]; exact hint
  rw [← mp_shearE.integral_comp' (fun z : ℝ × ℝ => hInf ε z.1 * hInf ε z.2 *
      phiFun β K sh lam γ (z.1 - z.2))]
  simp only [shearE_apply, add_sub_cancel_right]
  have hint'' : Integrable (fun z : ℝ × ℝ => hInf ε (z.1 + z.2) * hInf ε z.2 *
      phiFun β K sh lam γ z.1) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [Function.comp_def, shearE_apply] using hint'
  rw [Measure.volume_eq_prod, integral_prod _ hint'']
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), integral_mul_const]
    congr 1
    have e : ∀ u, hInf ε (x + u) * hInf ε u = (Ici 0).indicator
        (fun u => harm ε (u + x) * harm ε u) u := fun u => by
      unfold hInf
      by_cases hu : 0 ≤ u
      · rw [indicator_of_mem (show u ∈ Ici 0 from hu), indicator_of_mem (show u ∈ Ici 0 from hu),
          indicator_of_mem (show x + u ∈ Ici 0 by simp; linarith), add_comm]
      · rw [indicator_of_notMem (show u ∉ Ici 0 by simpa using hu),
          indicator_of_notMem (show u ∉ Ici 0 by simpa using hu), mul_zero]
    simp_rw [e]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rfl
  · rw [indicator_of_notMem (show x ∉ Ioi 0 by simpa using hx), phiFun_eq_zero (not_lt.mp hx)]
    simp

end Limit

section Combo

variable {G : Type} [Group G] [Fintype G] {β ε γ s : ℝ} {K : ℕ} {sh : ℕ → G → ℝ}
  {lam : G → ℂ} {χ : G → ℂ}

/-- **The limit in Stage 3e's form**: `∫ K_ε Φ = N Re J_ε(Q₀)(0) + s Re J_ε(Q_χ)(γ)`. -/
theorem J_combo (hJ : ∀ c, Integrable (damp (Jfun β K sh c) ε) ray) (hε : 0 < ε)
    (hlam : ∀ c, lam c = ((2 * s : ℝ) : ℂ) * conj (χ c)) :
    ∫ x, hk ε x * phiFun β K sh lam γ x ∂ray =
      Fintype.card G * (J ε (Qsum (fun _ => (1 : ℂ)) (Jfun β K sh)) 0).re +
        s * (J ε (Qsum χ (Jfun β K sh)) γ).re := by
  have hm : ∀ c, Measurable (Jfun β K sh c) := measurable_Jfun β K sh
  rw [re_J_Qsum _ hm hε hJ, re_J_Qsum _ hm hε hJ, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_re_J_Qsum _ hm hε hJ 0).const_mul _)
      ((integrable_re_J_Qsum _ hm hε hJ γ).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [Shtukas.Stage3e.ray_pos] with x hx
  unfold phiFun Jpos
  simp only [ite_eq_left hx]
  have he : ephase γ x = conj (Complex.exp (-(↑γ * Complex.I) * ↑x)) := by
    rw [← Complex.exp_conj]; unfold ephase; congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hc : ∀ c, (lam c * ephase γ x).re = 2 * s * (χ c * Complex.exp (-(↑γ * Complex.I) * ↑x)).re :=
    fun c => by
      rw [hlam c, he, mul_assoc, ← map_mul, Complex.re_ofReal_mul, Complex.conj_re]
  simp only [hc, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, Complex.one_re,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Combo

end Shtukas.Stage3h
