module

public import Shtukas.Tier1ShellInterface
public import Shtukas.Stage3eUnshiftedScalarCarry

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The short window `b₀` and its overlap `H_β`

`bump β t = e^{-t/2} 1_{[0,β)}(t)` and `overlap β v = ∫ b₀(t) b₀(t+v) dt`. The overlap is
even, continuous, supported in `[-β, β]`, with the closed form
`max 0 (e^{-|v|/2} - e^{|v|/2-β})`, and its bilateral Laplace transform is Stage 3e's `W β`.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology

/-- The short window `b₀(t) = e^{-t/2} 1_{[0,β)}(t)`. -/
def bump (β : ℝ) : ℝ → ℝ := (Ico 0 β).indicator fun t => Real.exp (-(t / 2))

/-- The overlap `H_β(v) = ∫ b₀(t) b₀(t+v) dt`. -/
def overlap (β v : ℝ) : ℝ := ∫ t, bump β t * bump β (t + v)

section BumpBasic

variable {β : ℝ}

theorem bump_of_mem {t : ℝ} (ht : t ∈ Ico 0 β) : bump β t = Real.exp (-(t / 2)) :=
  indicator_of_mem ht _

theorem bump_of_not_mem {t : ℝ} (ht : t ∉ Ico 0 β) : bump β t = 0 :=
  indicator_of_notMem ht _

theorem bump_nonneg (t : ℝ) : 0 ≤ bump β t :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) t

theorem bump_le_one (t : ℝ) : bump β t ≤ 1 := by
  by_cases ht : t ∈ Ico 0 β
  · rw [bump_of_mem ht, Real.exp_le_one_iff]; linarith [ht.1]
  · rw [bump_of_not_mem ht]; norm_num

theorem measurable_bump : Measurable (bump β) :=
  (Real.continuous_exp.comp (continuous_id.div_const 2).neg).measurable.indicator
    measurableSet_Ico

theorem bump_mul_shift {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    bump β t * bump β (t + v) =
      (Ico 0 (β - v)).indicator (fun t => Real.exp (-(v / 2)) * Real.exp (-t)) t := by
  by_cases ht : t ∈ Ico 0 (β - v)
  · have h1 : t ∈ Ico 0 β := ⟨ht.1, by linarith [ht.2]⟩
    have h2 : t + v ∈ Ico 0 β := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [bump_of_mem h1, bump_of_mem h2, indicator_of_mem ht, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  · rw [indicator_of_notMem ht]
    by_cases h1 : t ∈ Ico 0 β
    · have h2 : t + v ∉ Ico 0 β := fun h => ht ⟨h1.1, by linarith [h.2]⟩
      rw [bump_of_not_mem h2, mul_zero]
    · rw [bump_of_not_mem h1, zero_mul]

theorem integral_Ico_exp_neg {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Ico 0 c, Real.exp (-t) = 1 - Real.exp (-c) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) Real.exp
  simp only [neg_zero] at h
  rw [h, integral_exp, Real.exp_zero]

theorem overlap_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    overlap β v = max 0 (Real.exp (-(v / 2)) - Real.exp (v / 2 - β)) := by
  unfold overlap
  rw [integral_congr_ae (ae_of_all _ (bump_mul_shift (β := β) hv)),
    integral_indicator measurableSet_Ico, integral_const_mul]
  rcases le_or_gt v β with h | h
  · rw [integral_Ico_exp_neg (by linarith), mul_sub, mul_one, ← Real.exp_add,
      max_eq_right]
    · ring_nf
    · rw [sub_nonneg]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [Ico_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure, mul_zero,
      max_eq_left]
    rw [sub_nonpos]; exact Real.exp_le_exp.mpr (by linarith)

theorem overlap_neg (v : ℝ) : overlap β (-v) = overlap β v := by
  unfold overlap
  have h := integral_add_right_eq_self (μ := volume)
    (fun t => bump β (t + v) * bump β t) (-v)
  simp only [neg_add_cancel_right] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)

/-- The closed form of the overlap. -/
theorem overlap_eq (v : ℝ) :
    overlap β v = max 0 (Real.exp (-(|v| / 2)) - Real.exp (|v| / 2 - β)) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv, overlap_of_nonneg hv]
  · rw [← overlap_neg, abs_of_neg hv, overlap_of_nonneg (by linarith)]

theorem continuous_overlap : Continuous (overlap β) := by
  have : overlap β = fun v => max 0 (Real.exp (-(|v| / 2)) - Real.exp (|v| / 2 - β)) :=
    funext (overlap_eq)
  rw [this]
  fun_prop

theorem overlap_nonneg (v : ℝ) : 0 ≤ overlap β v := by
  rw [overlap_eq]; exact le_max_left _ _

theorem overlap_le_one (v : ℝ) : overlap β v ≤ 1 := by
  rw [overlap_eq]
  refine max_le zero_le_one ?_
  have h1 : Real.exp (-(|v| / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg v])
  linarith [Real.exp_pos (|v| / 2 - β)]

theorem overlap_eq_zero {v : ℝ} (hv : β ≤ |v|) : overlap β v = 0 := by
  rw [overlap_eq, max_eq_left]
  rw [sub_nonpos]; exact Real.exp_le_exp.mpr (by linarith)

theorem overlap_zero_of_le (hβ : 0 < β) {v : ℝ} (hv : β ≤ v) : overlap β v = 0 :=
  overlap_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hv)

theorem overlap_zero_of_le_neg (hβ : 0 < β) {v : ℝ} (hv : v ≤ -β) : overlap β v = 0 :=
  overlap_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)

theorem overlap_zero_at (hβ : 0 < β) : overlap β 0 = 1 - Real.exp (-β) := by
  rw [overlap_eq, abs_zero, zero_div, neg_zero, Real.exp_zero, zero_sub, max_eq_right]
  linarith [Real.exp_le_one_iff.mpr (show -β ≤ 0 by linarith)]

theorem measurable_overlap : Measurable (overlap β) :=
  (continuous_overlap).measurable

end BumpBasic

/-! ### Laplace transforms -/

section Laplace

open Shtukas.Stage3e (W window window_formula window_zero ray)

variable {β : ℝ}

/-- `∫ b₀(t) e^{-w t} dt = window β (1/2 + w)`. -/
theorem integral_bump_exp (hβ : 0 < β) (w : ℂ) :
    ∫ t, (bump β t : ℂ) * Complex.exp (-w * t) = window β (1 / 2 + w) := by
  have e1 : (fun t : ℝ => (bump β t : ℂ) * Complex.exp (-w * t)) =
      (Ico 0 β).indicator fun t : ℝ => Complex.exp (-(1 / 2 + w) * t) := by
    funext t
    by_cases ht : t ∈ Ico 0 β
    · rw [bump_of_mem ht, indicator_of_mem ht, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [bump_of_not_mem ht, indicator_of_notMem ht, Complex.ofReal_zero, zero_mul]
  rw [e1, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hβ.le]
  by_cases hw : (1 / 2 + w) = 0
  · rw [hw, window_zero]; simp
  · rw [integral_exp_mul_complex (neg_ne_zero.mpr hw), window_formula β hw]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_neg, ← neg_div, neg_sub]

theorem integrable_bump_exp (w : ℂ) :
    Integrable (fun t : ℝ => (bump β t : ℂ) * Complex.exp (-w * t)) := by
  have e1 : (fun t : ℝ => (bump β t : ℂ) * Complex.exp (-w * t)) =
      (Ico 0 β).indicator fun t : ℝ => Complex.exp (-(1 / 2 + w) * t) := by
    funext t
    by_cases ht : t ∈ Ico 0 β
    · rw [bump_of_mem ht, indicator_of_mem ht, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [bump_of_not_mem ht, indicator_of_notMem ht, Complex.ofReal_zero, zero_mul]
  rw [e1, integrable_indicator_iff measurableSet_Ico]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self

/-- The bilateral Laplace transform of the overlap is Stage 3e's `W β`. -/
theorem integral_overlap_exp (hβ : 0 < β) (z : ℂ) :
    ∫ v, (overlap β v : ℂ) * Complex.exp (-z * v) = W β z := by
  let f : ℝ × ℝ → ℂ := fun p =>
    (bump β p.1 : ℂ) * (bump β (p.1 + p.2) : ℂ) * Complex.exp (-z * p.2)
  have hmeas : Measurable f := by
    have h1 : Measurable fun p : ℝ × ℝ => bump β p.1 := measurable_bump.comp measurable_fst
    have h2 : Measurable fun p : ℝ × ℝ => bump β (p.1 + p.2) :=
      measurable_bump.comp (measurable_fst.add measurable_snd)
    exact ((Complex.measurable_ofReal.comp h1).mul (Complex.measurable_ofReal.comp h2)).mul
      (by fun_prop)
  have hint : Integrable f (volume.prod volume) := by
    let S : Set (ℝ × ℝ) := Icc 0 β ×ˢ Icc (-β) β
    have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hSf : volume S < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Icc, ENNReal.mul_lt_top]
    refine Integrable.mono' ((integrableOn_const (C := Real.exp (|z.re| * β))
      hSf.ne).integrable_indicator hS) hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases h1 : p.1 ∈ Ico 0 β
    · by_cases h2 : p.1 + p.2 ∈ Ico 0 β
      · have hp : p ∈ S := ⟨⟨h1.1, h1.2.le⟩, ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩⟩
        rw [indicator_of_mem hp]
        simp only [f, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs,
          abs_of_nonneg (bump_nonneg _)]
        have hb1 := bump_le_one (β := β) p.1
        have hb2 := bump_le_one (β := β) (p.1 + p.2)
        have he : Real.exp (-z * ↑p.2).re ≤ Real.exp (|z.re| * β) := by
          apply Real.exp_le_exp.mpr
          simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          have : |p.2| ≤ β := abs_le.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
          calc -(z.re * p.2) ≤ |z.re * p.2| := neg_le_abs _
            _ = |z.re| * |p.2| := abs_mul _ _
            _ ≤ |z.re| * β := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        calc bump β p.1 * bump β (p.1 + p.2) * Real.exp (-z * ↑p.2).re
            ≤ 1 * 1 * Real.exp (|z.re| * β) := by
              gcongr
              exact bump_nonneg _
          _ = _ := by ring
      · simp only [f, bump_of_not_mem h2, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    · simp only [f, bump_of_not_mem h1, Complex.ofReal_zero, zero_mul, norm_zero]
      exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have lhs : ∫ v, (overlap β v : ℂ) * Complex.exp (-z * v) = ∫ v, ∫ t, f (t, v) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [f, overlap]
    rw [← integral_complex_ofReal, ← integral_mul_const]
    push_cast
    rfl
  rw [lhs, integral_integral_swap (f := fun v t => f (t, v)) hint.swap]
  have inner (t : ℝ) : ∫ v, f (t, v) =
      (bump β t : ℂ) * Complex.exp (-(-z) * t) * window β (1 / 2 + z) := by
    simp only [f, mul_assoc]
    rw [integral_const_mul]
    congr 1
    have h := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => (bump β u : ℂ) * (Complex.exp (-z * u) * Complex.exp (z * t))) t
    calc ∫ v, (bump β (t + v) : ℂ) * Complex.exp (-z * v)
        = ∫ x, (bump β (x + t) : ℂ) * (Complex.exp (-z * ↑(x + t)) * Complex.exp (z * t)) := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          simp only
          rw [add_comm t v, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = ∫ x, (bump β x : ℂ) * (Complex.exp (-z * x) * Complex.exp (z * t)) := h
      _ = Complex.exp (-(-z) * t) * ∫ x, (bump β x : ℂ) * Complex.exp (-z * x) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [neg_neg]; ring
      _ = _ := by rw [integral_bump_exp hβ z]
  simp_rw [inner]
  rw [integral_mul_const, integral_bump_exp hβ (-z), Shtukas.Stage3e.W, mul_comm]
  congr 2

/-- A function vanishing on `(-∞, 0]` has the same integral on the ray and on `ℝ`. -/
theorem integral_ray_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ x ≤ 0, f x = 0) : ∫ x, f x ∂ray = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x (not_lt.mp hx)

theorem hasCompactSupport_overlap_shift (hβ : 0 < β) (a : ℝ) :
    HasCompactSupport fun x : ℝ => overlap β (x - a) := by
  refine HasCompactSupport.intro (K := Icc (a - β) (a + β)) isCompact_Icc fun x hx => ?_
  rcases not_and_or.mp (show ¬ (a - β ≤ x ∧ x ≤ a + β) from hx) with h | h
  · exact overlap_zero_of_le_neg hβ (by linarith [not_le.mp h])
  · exact overlap_zero_of_le hβ (by linarith [not_le.mp h])

theorem integrable_overlap_shift (hβ : 0 < β) (a : ℝ) (z : ℂ) {μ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun x : ℝ => (overlap β (x - a) : ℂ) * Complex.exp (-z * x)) μ := by
  have hc : Continuous fun x : ℝ => (overlap β (x - a) : ℂ) * Complex.exp (-z * x) :=
    (Complex.continuous_ofReal.comp ((continuous_overlap).comp
      (continuous_id.sub continuous_const))).mul (by fun_prop)
  exact hc.integrable_of_hasCompactSupport
    (((hasCompactSupport_overlap_shift hβ a).comp_left Complex.ofReal_zero).mul_right
      (f' := fun x : ℝ => Complex.exp (-z * x)))

theorem integrable_overlap_shift_real (hβ : 0 < β) (a σ : ℝ) {μ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun x : ℝ => overlap β (x - a) * Real.exp (-σ * x)) μ := by
  have hc : Continuous fun x : ℝ => overlap β (x - a) * Real.exp (-σ * x) :=
    ((continuous_overlap).comp (continuous_id.sub continuous_const)).mul (by fun_prop)
  exact hc.integrable_of_hasCompactSupport
    ((hasCompactSupport_overlap_shift hβ a).mul_right (f' := fun x : ℝ => Real.exp (-σ * x)))

/-- **One-sided Laplace transform of a delayed overlap.** For a delay `a ≥ β` the positive
ray sees the whole translate: `∫₀^∞ H_β(x - a) e^{-z x} dx = e^{-z a} W(z)`. -/
theorem integral_overlap_shift (hβ : 0 < β) {a : ℝ} (ha : β ≤ a) (z : ℂ) :
    ∫ x, (overlap β (x - a) : ℂ) * Complex.exp (-z * x) ∂ray = Complex.exp (-z * a) * W β z := by
  rw [integral_ray_eq fun x hx => by
    rw [overlap_zero_of_le_neg hβ (by linarith), Complex.ofReal_zero, zero_mul]]
  have h := integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => (overlap β (x - a) : ℂ) * Complex.exp (-z * x)) a
  simp only [add_sub_cancel_right] at h
  rw [← h, ← integral_overlap_exp hβ z, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The real form at a real parameter. -/
theorem integral_overlap_shift_real (hβ : 0 < β) {a : ℝ} (ha : β ≤ a) (σ : ℝ) :
    ∫ x, overlap β (x - a) * Real.exp (-σ * x) ∂ray = Real.exp (-σ * a) * (W β σ).re := by
  have e : (fun x : ℝ => (overlap β (x - a) : ℂ) * Complex.exp (-(σ : ℂ) * x)) =
      fun x : ℝ => ((overlap β (x - a) * Real.exp (-σ * x) : ℝ) : ℂ) := by
    funext x; push_cast; ring_nf
  have h := integral_overlap_shift hβ ha (σ : ℂ)
  rw [e, integral_complex_ofReal] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, show -(σ : ℂ) * (a : ℂ) = ((-σ * a : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Complex.re_ofReal_mul]

theorem norm_overlap_shift (a x : ℝ) (z : ℂ) :
    ‖(overlap β (x - a) : ℂ) * Complex.exp (-z * x)‖ = overlap β (x - a) * Real.exp (-z.re * x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (overlap_nonneg _), Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

end Laplace

end Shtukas.Stage3h
