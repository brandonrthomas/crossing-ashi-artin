module

public import Shtukas.Stage3hTwoBump

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The convolved Route A profile and its shell majorant

`convF β Y g t = ∫ b₀(t - Y + u) g(u) du` with a weight `g` supported in `[0, Y]` and bounded
by `2 a_ε(u) = 2 e^{-εu}/(1+u)`. In shell `ℓ` (counted back from `T = Y + β`) only
`u ∈ [ℓ - 1, ℓ + 1)` contributes, so the sup and the variation are `O(a_ε(ℓ))` uniformly in
`Y`, and the backward-shell majorant is `∑ (1+ℓ) A_ℓ² ≤ 2304 (1 + G₀(ε))`.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Tier1
open Shtukas.Stage3e (harm G₀ ray)

/-- A bounded measurable function supported in a finite-measure set is integrable. -/
theorem integrable_of_abs_le_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {s : Set α} (hs : MeasurableSet s)
    (hμ : μ s ≠ ⊤) {C : ℝ} (h : ∀ x, |f x| ≤ s.indicator (fun _ => C) x) : Integrable f μ :=
  Integrable.mono' ((integrable_indicator_iff hs).mpr (integrableOn_const hμ)) hf
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- The convolved profile. -/
def convF (β Y : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u, bump β (t - Y + u) * g u

/-- Admissible Route A weights. -/
structure ConvAdmissible (Y ε : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ u, 0 ≤ g u
  supp : ∀ u, u ∉ Icc 0 Y → g u = 0
  le_harm : ∀ u, 0 ≤ u → g u ≤ 2 * harm ε u

theorem harm_nonneg (e u : ℝ) (hu : 0 ≤ u) : 0 ≤ harm e u :=
  div_nonneg (Real.exp_pos _).le (by linarith)

theorem harm_le_one {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u) : harm e u ≤ 1 := by
  unfold harm
  rw [div_le_one (by linarith)]
  have : Real.exp (-e * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

section Basic

variable {β Y ε : ℝ} {g : ℝ → ℝ} (hg : ConvAdmissible Y ε g) (hε : 0 ≤ ε)
include hg hε

theorem ConvAdmissible.le_two (u : ℝ) : g u ≤ 2 := by
  by_cases hu : u ∈ Icc 0 Y
  · linarith [hg.le_harm u hu.1, harm_le_one hε hu.1]
  · rw [hg.supp u hu]; norm_num

theorem ConvAdmissible.abs_le (u : ℝ) : |g u| ≤ (Icc 0 Y).indicator (fun _ => (2 : ℝ)) u := by
  by_cases hu : u ∈ Icc 0 Y
  · rw [indicator_of_mem hu, abs_of_nonneg (hg.nonneg u)]; exact hg.le_two hε u
  · rw [indicator_of_notMem hu, hg.supp u hu, abs_zero]

theorem ConvAdmissible.integrable_mul {f : ℝ → ℝ} (hf : Measurable f)
    (hf1 : ∀ u, |f u| ≤ 1) : Integrable fun u => f u * g u := by
  refine integrable_of_abs_le_indicator (s := Icc 0 Y) (hf.mul hg.meas).aestronglyMeasurable
    measurableSet_Icc (by simp) (C := 2) fun u => ?_
  rw [abs_mul]
  calc |f u| * |g u| ≤ 1 * |g u| := mul_le_mul_of_nonneg_right (hf1 u) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hg.abs_le hε u

omit hg hε in
theorem abs_bump_le' (t : ℝ) : |bump β t| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg t)]; exact bump_le_one t

theorem ConvAdmissible.integrable_bump_mul (t : ℝ) :
    Integrable fun u => bump β (t - Y + u) * g u :=
  hg.integrable_mul hε (measurable_bump.comp (measurable_const.add measurable_id))
    fun _ => abs_bump_le' _

omit hε in
theorem convF_nonneg (t : ℝ) : 0 ≤ convF β Y g t :=
  integral_nonneg fun u => mul_nonneg (bump_nonneg _) (hg.nonneg u)

omit hε in
theorem convF_eq_zero {t : ℝ} (ht : t ∉ Ico 0 (Y + β)) : convF β Y g t = 0 := by
  unfold convF
  refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans (integral_zero ℝ ℝ)
  by_cases hu : u ∈ Icc 0 Y
  · rw [bump_of_not_mem (fun h => ht ⟨by linarith [h.1, hu.2], by linarith [h.2, hu.1]⟩),
      zero_mul]
  · rw [hg.supp u hu, mul_zero]

omit hε in
theorem measurable_convF : Measurable (convF β Y g) := by
  unfold convF
  have hm : StronglyMeasurable (Function.uncurry fun t u => bump β (t - Y + u) * g u) :=
    ((measurable_bump.comp ((measurable_fst.sub_const Y).add measurable_snd)).mul
      (hg.meas.comp measurable_snd)).stronglyMeasurable
  exact (hm.integral_prod_right (ν := volume)).measurable

theorem continuousWithinAt_convF (t : ℝ) : ContinuousWithinAt (convF β Y g) (Ici t) t := by
  unfold convF
  refine continuousWithinAt_of_dominated (bound := (Icc 0 Y).indicator fun _ => (2 : ℝ))
    (Eventually.of_forall fun s => (hg.integrable_bump_mul hε s).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun u => ?_)
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp)))
    (ae_of_all _ fun u => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    calc |bump β (s - Y + u)| * |g u| ≤ 1 * |g u| :=
          mul_le_mul_of_nonneg_right (abs_bump_le' _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hg.abs_le hε u
  · have h := continuousWithinAt_bump_shift (β := β) (Y - u) t
    have h' : ContinuousWithinAt (fun s => bump β (s - Y + u)) (Ici t) t := by
      refine h.congr (fun s _ => ?_) ?_ <;> congr 1 <;> ring
    exact h'.mul continuousWithinAt_const

end Basic

/-! ### Shell bounds -/

section Shell

variable {β Y ε : ℝ} {g : ℝ → ℝ} (hg : ConvAdmissible Y ε g) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
  (hβ1 : β < 1)

omit hg hε hε' in
include hβ1 in
theorem mem_Ico_of_bump_ne {ℓ : ℕ} {t u : ℝ} (ht : t ∈ Ioc (Y + β - ℓ - 1) (Y + β - ℓ))
    (hb : bump β (t - Y + u) ≠ 0) : u ∈ Ico ((ℓ : ℝ) - 1) (ℓ + 1) := by
  have hm : t - Y + u ∈ Ico 0 β := by
    by_contra h; exact hb (bump_of_not_mem h)
  constructor <;> linarith [hm.1, hm.2, ht.1, ht.2]

include hg hε hε' in
theorem ConvAdmissible.le_shell {ℓ : ℕ} {u : ℝ} (hu : u ∈ Ico ((ℓ : ℝ) - 1) (ℓ + 1)) :
    g u ≤ 8 * harm ε ℓ := by
  by_cases hu0 : u ∈ Icc 0 Y
  · refine (hg.le_harm u hu0.1).trans ?_
    unfold harm
    have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have he1 : Real.exp (-ε * u) ≤ 2 * Real.exp (-ε * ℓ) := by
      have h1 : Real.exp (-ε * u) ≤ Real.exp (ε + -ε * ℓ) :=
        Real.exp_le_exp.mpr (by nlinarith [hu.1])
      rw [Real.exp_add] at h1
      have h2 : Real.exp ε < 2 := Shtukas.Stage3e.exp_lt_two hε hε'
      nlinarith [Real.exp_pos (-ε * ℓ)]
    have hd : 1 + (ℓ : ℝ) ≤ 2 * (1 + u) := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · subst h; simp; linarith [hu0.1]
      · have : (1 : ℝ) ≤ ℓ := by exact_mod_cast h
        linarith [hu.1]
    have h4 : Real.exp (-ε * u) / (1 + u) ≤ 4 * (Real.exp (-ε * ℓ) / (1 + ℓ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith [hu0.1]) (by linarith)]
      have := mul_le_mul he1 hd (by linarith) (by linarith [Real.exp_pos (-ε * ℓ)])
      linarith
    linarith
  · rw [hg.supp u hu0]
    exact mul_nonneg (by norm_num) (harm_nonneg _ _ (Nat.cast_nonneg ℓ))

include hg hε hε' hβ1 in
/-- The sup bound in shell `ℓ`. -/
theorem convF_le_shell {ℓ : ℕ} {t : ℝ} (ht : t ∈ Ioc (Y + β - ℓ - 1) (Y + β - ℓ)) :
    convF β Y g t ≤ 16 * harm ε ℓ := by
  have hI : ∫ u, (Ico ((ℓ : ℝ) - 1) (ℓ + 1)).indicator (fun _ => 8 * harm ε ℓ) u =
      16 * harm ε ℓ := by
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith)]
    simp only [smul_eq_mul]; ring
  rw [← hI]
  refine integral_mono (hg.integrable_bump_mul hε.le t)
    ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))) fun u => ?_
  by_cases hb : bump β (t - Y + u) = 0
  · simp only [hb, zero_mul]
    exact indicator_nonneg (fun _ _ => mul_nonneg (by norm_num)
      (harm_nonneg _ _ (Nat.cast_nonneg ℓ))) u
  · have hu := mem_Ico_of_bump_ne hβ1 ht hb
    rw [indicator_of_mem hu]
    calc bump β (t - Y + u) * g u ≤ 1 * g u :=
          mul_le_mul_of_nonneg_right (bump_le_one _) (hg.nonneg u)
      _ ≤ _ := by rw [one_mul]; exact hg.le_shell hε hε' hu

include hg hε hε' hβ1 in
/-- The variation bound in shell `ℓ`. -/
theorem eVariationOn_convF_le (ℓ : ℕ) :
    eVariationOn (convF β Y g) (Ioc (Y + β - ℓ - 1) (Y + β - ℓ)) ≤
      ENNReal.ofReal (32 * harm ε ℓ) := by
  refine iSup_le fun ⟨n, ⟨t, ht, hts⟩⟩ => ?_
  have hint : ∀ i, Integrable fun u =>
      |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| * g u := fun i =>
    hg.integrable_mul hε.le
      ((measurable_bump.comp (measurable_const.add measurable_id)).sub
        (measurable_bump.comp (measurable_const.add measurable_id))).abs
      fun u => by
        rw [abs_abs]
        have h1 := bump_nonneg (β := β) (t (i + 1) - Y + u)
        have h2 := bump_nonneg (β := β) (t i - Y + u)
        have h3 := bump_le_one (β := β) (t (i + 1) - Y + u)
        have h4 := bump_le_one (β := β) (t i - Y + u)
        rw [abs_le]; constructor <;> linarith
  have hstep : ∀ i, |convF β Y g (t (i + 1)) - convF β Y g (t i)| ≤
      ∫ u, |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| * g u := by
    intro i
    unfold convF
    rw [← integral_sub (hg.integrable_bump_mul hε.le _) (hg.integrable_bump_mul hε.le _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (hint i) (ae_of_all _ fun u => ?_))
    simp only
    rw [← sub_mul, abs_mul, abs_of_nonneg (hg.nonneg u)]
  have hpt : ∀ u, ∑ i ∈ Finset.range n,
      |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| * g u ≤
      (Ico ((ℓ : ℝ) - 1) (ℓ + 1)).indicator (fun _ => 2 * (8 * harm ε ℓ)) u := by
    intro u
    by_cases hu : u ∈ Ico ((ℓ : ℝ) - 1) (ℓ + 1)
    · rw [indicator_of_mem hu, ← Finset.sum_mul]
      have hvar : ∑ i ∈ Finset.range n, |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| ≤ 2 := by
        have hs := eVariationOn.sum_le (f := fun s => bump β (s - (Y - u))) (s := univ)
          (n := n) ht (fun i => mem_univ _)
        have hv := (hs.trans (eVariationOn_bump_shift (β := β) (Y - u) univ))
        have he : ∀ i, edist (bump β (t (i + 1) - (Y - u))) (bump β (t i - (Y - u))) =
            ENNReal.ofReal |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| := by
          intro i
          rw [edist_dist, Real.dist_eq, show t (i + 1) - (Y - u) = t (i + 1) - Y + u by ring,
            show t i - (Y - u) = t i - Y + u by ring]
        simp only [he] at hv
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)] at hv
        exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hv
      exact mul_le_mul hvar (hg.le_shell hε hε' hu) (hg.nonneg u) (by norm_num)
    · rw [indicator_of_notMem hu]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      have h0 : ∀ k, bump β (t k - Y + u) = 0 := fun k => by
        by_contra hb; exact hu (mem_Ico_of_bump_ne hβ1 (hts k) hb)
      rw [h0, h0, sub_zero, abs_zero, zero_mul]
  have hreal : ∑ i ∈ Finset.range n, |convF β Y g (t (i + 1)) - convF β Y g (t i)| ≤
      32 * harm ε ℓ := by
    calc ∑ i ∈ Finset.range n, |convF β Y g (t (i + 1)) - convF β Y g (t i)|
        ≤ ∑ i ∈ Finset.range n, ∫ u, |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| * g u :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = ∫ u, ∑ i ∈ Finset.range n,
            |bump β (t (i + 1) - Y + u) - bump β (t i - Y + u)| * g u :=
          (integral_finsetSum _ fun i _ => hint i).symm
      _ ≤ ∫ u, (Ico ((ℓ : ℝ) - 1) (ℓ + 1)).indicator (fun _ => 2 * (8 * harm ε ℓ)) u :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i)
            ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))) hpt
      _ = 32 * harm ε ℓ := by
          rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  have he : ∀ i, edist (convF β Y g (t (i + 1))) (convF β Y g (t i)) =
      ENNReal.ofReal |convF β Y g (t (i + 1)) - convF β Y g (t i)| := fun i => by
    rw [edist_dist, Real.dist_eq]
  simp only [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

end Shell

/-! ### The shell profile and its majorant -/

section Profile

variable {G : Type*} [Fintype G]

/-- The Route A shell profile for label weights `g τ`. -/
def convProfile {β Y ε : ℝ} (g : G → ℝ → ℝ) (hg : ∀ τ, ConvAdmissible Y ε (g τ))
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hβ1 : β < 1) :
    ShellProfile (G := G) (Y + β) (⌊Y⌋₊ + 2) where
  F := fun τ => convF β Y (g τ)
  A := fun ℓ => 48 * harm ε ℓ
  nonneg := fun τ t => convF_nonneg (hg τ) t
  support := by
    intro τ t ht
    refine convF_eq_zero (hg τ) fun h => ht ⟨?_, by linarith [h.2]⟩
    have hfl : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    push_cast; linarith [h.1]
  measurable := fun τ => measurable_convF (hg τ)
  right_cont := fun τ t _ => continuousWithinAt_convF (hg τ) hε.le t
  A_nonneg := fun ℓ => mul_nonneg (by norm_num) (harm_nonneg _ _ (Nat.cast_nonneg ℓ))
  shell_bound := by
    intro τ ℓ _
    have hh := harm_nonneg ε ℓ (Nat.cast_nonneg ℓ)
    refine ⟨fun t ht => (convF_le_shell (hg τ) hε hε' hβ1 ht).trans (by linarith),
      32 * harm ε ℓ, by linarith, eVariationOn_convF_le (hg τ) hε hε' hβ1 ℓ, fun t ht => ?_⟩
    have := convF_le_shell (hg τ) hε hε' hβ1 ht
    linarith

theorem convProfile_F {β Y ε : ℝ} (g : G → ℝ → ℝ) (hg : ∀ τ, ConvAdmissible Y ε (g τ))
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hβ1 : β < 1) :
    (convProfile g hg hε hε' hβ1).F = fun τ => convF β Y (g τ) := rfl

theorem convProfile_A {β Y ε : ℝ} (g : G → ℝ → ℝ) (hg : ∀ τ, ConvAdmissible Y ε (g τ))
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hβ1 : β < 1) :
    (convProfile g hg hε hε' hβ1).A = fun ℓ : ℕ => 48 * harm ε ℓ := rfl

/-- `∑_{ℓ < n} a_{2ε}(ℓ) ≤ 1 + G₀(ε)`. -/
theorem sum_harm_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, harm (2 * ε) ℓ ≤ 1 + G₀ ε := by
  have hmono : ∀ a : ℕ, ∑ i ∈ Finset.range a, harm (2 * ε) ((0 : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
      ∫ x in (0 : ℝ)..(0 + a), harm (2 * ε) x := by
    intro a
    refine AntitoneOn.sum_le_integral fun x hx y hy hxy => ?_
    unfold harm
    have hx0 : 0 ≤ x := hx.1
    rw [div_le_div_iff₀ (by linarith [hy.1]) (by linarith)]
    have h1 : Real.exp (-(2 * ε) * y) ≤ Real.exp (-(2 * ε) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-(2 * ε) * y)]
  have hint : ∀ a : ℕ, ∫ x in (0 : ℝ)..(0 + a), harm (2 * ε) x ≤ G₀ ε := by
    intro a
    rw [intervalIntegral.integral_of_le (by simp)]
    calc ∫ x in Ioc (0 : ℝ) (0 + a), harm (2 * ε) x ≤ ∫ x in Ioi (0 : ℝ), harm (2 * ε) x :=
          setIntegral_mono_set (Shtukas.Stage3e.harm_int (by linarith))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => harm_nonneg _ _ (le_of_lt hx))
            (ae_of_all _ fun x hx => hx.1)
      _ ≤ G₀ ε := by
          unfold G₀
          refine setIntegral_mono_on (Shtukas.Stage3e.harm_int (by linarith))
            (Shtukas.Stage3e.harm_int hε) measurableSet_Ioi fun x hx => ?_
          unfold harm
          have hx0 : 0 < x := hx
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
  have hG : 0 ≤ G₀ ε := integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => harm_nonneg _ _ (le_of_lt hx))
  rcases n with _ | n
  · simp; linarith
  · rw [Finset.sum_range_succ']
    have h0 : harm (2 * ε) ((0 : ℕ) : ℝ) = 1 := by simp [harm]
    rw [h0]
    have := (hmono n).trans (hint n)
    simp only [zero_add] at this
    have e : ∀ i ∈ Finset.range n, harm (2 * ε) ((i + 1 : ℕ) : ℝ) =
        harm (2 * ε) (((i + 1 : ℕ) : ℝ)) := fun _ _ => rfl
    linarith

/-- **The Route A shell majorant.** -/
theorem convProfile_majorant {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, (1 + (ℓ : ℝ)) * (48 * harm ε ℓ) ^ 2 ≤ 2304 * (1 + G₀ ε) := by
  have h : ∀ ℓ : ℕ, (1 + (ℓ : ℝ)) * (48 * harm ε ℓ) ^ 2 = 2304 * harm (2 * ε) ℓ := by
    intro ℓ
    unfold harm
    have hl : (0 : ℝ) < 1 + ℓ := by positivity
    rw [show -(2 * ε) * (ℓ : ℝ) = -ε * ℓ + -ε * ℓ by ring, Real.exp_add]
    field_simp
    ring
  simp_rw [h, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_harm_le hε n) (by norm_num)

end Profile

end Shtukas.Stage3h
