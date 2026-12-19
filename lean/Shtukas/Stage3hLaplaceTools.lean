module

public import Shtukas.Stage3hConvCorr

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Laplace tools for the damped harmonic test

Measurability of Laplace transforms along horizontal lines, the uniform Laplace bound on
right half-planes, the harmonic kernel `K_ε(x) = ∫_0^∞ h_ε(u + x) h_ε(u) du`, and the
expression of Stage 3e's damped harmonic average `J ε (Qsum χ q) γ` against `K_ε`
(Stage 3e `J_of_Lap`, which rests on `harmonic_kernel_laplace`).
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Stage3e (harm G₀ ray Lap damp Qsum J weight)

section Lap

theorem measurable_Lap_line {q : ℝ → ℝ} (hq : Measurable q) (w : ℂ) :
    Measurable fun r : ℝ => Lap q (r + w) := by
  unfold Lap
  have hm : StronglyMeasurable (Function.uncurry fun (r x : ℝ) =>
      (q x : ℂ) * Complex.exp (-((r : ℂ) + w) * x)) := by
    refine Measurable.stronglyMeasurable ?_
    simp only [Function.uncurry_def]
    fun_prop
  exact (hm.integral_prod_right (ν := ray)).measurable

theorem norm_Lap_le {q : ℝ → ℝ} {v : ℝ} (hi : Integrable (damp q v) ray) {z : ℂ}
    (hz : v ≤ z.re) : ‖Lap q z‖ ≤ ∫ x, |damp q v x| ∂ray := by
  unfold Lap
  refine norm_integral_le_of_norm_le hi.abs ?_
  filter_upwards [Shtukas.Stage3e.ray_pos] with x hx
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
  unfold damp
  rw [abs_mul, Real.abs_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith

theorem integral_abs_damp_nonneg (q : ℝ → ℝ) (v : ℝ) : 0 ≤ ∫ x, |damp q v x| ∂ray :=
  integral_nonneg fun _ => abs_nonneg _

end Lap

section Kernel

/-- The harmonic kernel `K_ε(x) = ∫_0^∞ h_ε(u + x) h_ε(u) du`. -/
def hk (e x : ℝ) : ℝ := ∫ u, harm e (u + x) * harm e u ∂ray

theorem measurable_hk (e : ℝ) : Measurable (hk e) := by
  unfold hk
  have hm : StronglyMeasurable (Function.uncurry fun (x u : ℝ) => harm e (u + x) * harm e u) := by
    refine Measurable.stronglyMeasurable ?_
    unfold harm
    simp only [Function.uncurry_def]
    fun_prop
  exact (hm.integral_prod_right (ν := ray)).measurable

theorem harm_le_exp {e : ℝ} (he : 0 ≤ e) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    harm e (u + x) ≤ Real.exp (-e * x) := by
  unfold harm
  refine (div_le_self (Real.exp_pos _).le (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  nlinarith

theorem hk_nonneg (e : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hk e x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [Shtukas.Stage3e.ray_pos] with u hu
  exact mul_nonneg (harm_nonneg _ _ (by linarith)) (harm_nonneg _ _ hu.le)

theorem hk_le {e : ℝ} (he : 0 < e) {x : ℝ} (hx : 0 ≤ x) :
    hk e x ≤ Real.exp (-e * x) * G₀ e := by
  unfold hk G₀
  rw [← integral_const_mul]
  have hb : ∀ᵐ u ∂ray, harm e (u + x) * harm e u ≤ Real.exp (-e * x) * harm e u := by
    filter_upwards [Shtukas.Stage3e.ray_pos] with u hu
    exact mul_le_mul_of_nonneg_right (harm_le_exp he.le hu.le hx) (harm_nonneg _ _ hu.le)
  refine integral_mono_ae ?_ ((Shtukas.Stage3e.harm_int he).const_mul _) hb
  refine ((Shtukas.Stage3e.harm_int he).const_mul (Real.exp (-e * x))).mono'
    (by unfold harm; fun_prop) ?_
  filter_upwards [Shtukas.Stage3e.ray_pos, hb] with u hu h
  rw [Real.norm_of_nonneg (mul_nonneg (harm_nonneg _ _ (by linarith)) (harm_nonneg _ _ hu.le))]
  exact h

end Kernel

section JQsum

variable {ι : Type} [Fintype ι]

theorem integrable_hk_mul {e : ℝ} (he : 0 < e) {q : ℝ → ℝ} (hm : Measurable q)
    (hi : Integrable (damp q e) ray) (a : ℂ) (γ : ℝ) :
    Integrable (fun x : ℝ => ((hk e x : ℝ) : ℂ) * (a * ((q x : ℂ) *
      Complex.exp (-(γ * Complex.I) * x)))) ray := by
  have hk_m := measurable_hk e
  refine (hi.norm.const_mul (G₀ e * ‖a‖)).mono' (by fun_prop) ?_
  filter_upwards [Shtukas.Stage3e.ray_pos] with x hx
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
  have hre : (-(↑γ * Complex.I) * (x : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one, Real.norm_of_nonneg (hk_nonneg e hx.le)]
  unfold damp
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  have h1 := hk_le he hx.le
  calc hk e x * (‖a‖ * |q x|) ≤ Real.exp (-e * x) * G₀ e * (‖a‖ * |q x|) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = G₀ e * ‖a‖ * (|q x| * Real.exp (-e * x)) := by ring

/-- **Stage 3e `J_of_Lap` for twisted sums.** -/
theorem J_Qsum (χ : ι → ℂ) {q : ι → ℝ → ℝ} (hm : ∀ i, Measurable (q i)) {e : ℝ} (he : 0 < e)
    (hi : ∀ i, Integrable (damp (q i) e) ray) (γ : ℝ) :
    J e (Qsum χ q) γ = ∫ x, ∑ i, ((hk e x : ℝ) : ℂ) * (χ i * ((q i x : ℂ) *
      Complex.exp (-(γ * Complex.I) * x))) ∂ray := by
  have hJi : ∀ i, Integrable (fun v => (weight e v : ℂ) *
      Lap (q i) (↑(e + v) + γ * Complex.I)) ray := by
    intro i
    have hL : Measurable fun v : ℝ => Lap (q i) (↑(e + v) + γ * Complex.I) :=
      (measurable_Lap_line (hm i) (γ * Complex.I)).comp (measurable_const_add e)
    refine ((Shtukas.Stage3e.weight_int he).mul_const
      (∫ x, |damp (q i) e x| ∂ray)).mono'
      (((Shtukas.Stage3e.weight_int he).ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
        hL.aestronglyMeasurable) ?_
    filter_upwards [Shtukas.Stage3e.ray_pos,
      Shtukas.Stage3e.weight_nonneg e] with v hv hw
    change 0 ≤ weight e v at hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (norm_Lap_le (hi i) (by simp; linarith)) hw
  have h1 : J e (Qsum χ q) γ = ∑ i, χ i * J e (Lap (q i)) γ := by
    unfold J Qsum
    have e1 : ∀ v : ℝ, (weight e v : ℂ) * ∑ i, χ i * Lap (q i) (↑(e + v) + γ * Complex.I) =
        ∑ i, χ i * ((weight e v : ℂ) * Lap (q i) (↑(e + v) + γ * Complex.I)) := fun v => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => (hJi i).const_mul (χ i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [h1]
  simp_rw [Shtukas.Stage3e.J_of_Lap (hm _) he (hi _) γ]
  rw [integral_finsetSum _ fun i _ => integrable_hk_mul he (hm i) (hi i) (χ i) γ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hk]
  ring

/-- The real part of `J ε (Qsum χ q) γ`. -/
theorem re_J_Qsum (χ : ι → ℂ) {q : ι → ℝ → ℝ} (hm : ∀ i, Measurable (q i)) {e : ℝ} (he : 0 < e)
    (hi : ∀ i, Integrable (damp (q i) e) ray) (γ : ℝ) :
    (J e (Qsum χ q) γ).re = ∫ x, hk e x * ∑ i, q i x *
      (χ i * Complex.exp (-(γ * Complex.I) * x)).re ∂ray := by
  rw [J_Qsum χ hm he hi γ]
  have hint : Integrable (fun x => ∑ i, ((hk e x : ℝ) : ℂ) * (χ i * ((q i x : ℂ) *
      Complex.exp (-(γ * Complex.I) * x)))) ray :=
    integrable_finsetSum _ fun i _ => integrable_hk_mul he (hm i) (hi i) (χ i) γ
  rw [← RCLike.re_to_complex, ← integral_re hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.re_to_complex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show χ i * ((q i x : ℂ) * Complex.exp (-(γ * Complex.I) * x)) =
    (q i x : ℂ) * (χ i * Complex.exp (-(γ * Complex.I) * x)) by ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem integrable_re_J_Qsum (χ : ι → ℂ) {q : ι → ℝ → ℝ} (hm : ∀ i, Measurable (q i)) {e : ℝ}
    (he : 0 < e) (hi : ∀ i, Integrable (damp (q i) e) ray) (γ : ℝ) :
    Integrable (fun x => hk e x * ∑ i, q i x *
      (χ i * Complex.exp (-(γ * Complex.I) * x)).re) ray := by
  have hint : Integrable (fun x => ∑ i, ((hk e x : ℝ) : ℂ) * (χ i * ((q i x : ℂ) *
      Complex.exp (-(γ * Complex.I) * x)))) ray :=
    integrable_finsetSum _ fun i _ => integrable_hk_mul he (hm i) (hi i) (χ i) γ
  refine hint.re.congr (ae_of_all _ fun x => ?_)
  simp only [RCLike.re_to_complex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show χ i * ((q i x : ℂ) * Complex.exp (-(γ * Complex.I) * x)) =
    (q i x : ℂ) * (χ i * Complex.exp (-(γ * Complex.I) * x)) by ring,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

end JQsum

end Shtukas.Stage3h
