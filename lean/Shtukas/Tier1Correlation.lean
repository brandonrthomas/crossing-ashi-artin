module

public import Shtukas.Tier1Concrete

@[expose] public section

/-!
# Correlations of bounded profiles and of step functions

The gamma form of `Tier1Concrete` is built from the correlations
`pair u v x = ∫ u (t - x) * v t * e^{-t} dt`. This file collects the facts about them
that make the delay integral in `gammaDelay` an honest integral.

For measurable functions bounded by a constant and vanishing outside a bounded
interval (`Window`):

* the integrand of a correlation is integrable (`Window.integrable_corr`);
* correlations are bounded uniformly in the delay (`Window.abs_pair_le`), vanish for
  delays beyond the windows (`Window.pair_eq_zero`) and are measurable in the delay
  (`Window.measurable_pair`).

Correlations are bilinear (`Window.pair_add_left`, `pair_smul_left` and the two
statements on the right).

A step function is constant between finitely many break points (`stepFns_breaksIn`).
Hence its correlation with a bounded function satisfies
`|pair u v x - pair u v 0| ≤ C * x` for `x ≥ 0` (`Window.abs_pair_sub_le`): the
translate of `u` by `x` differs from `u` only within `x` to the right of a break point.

Finally `integrableOn_delayIntegrand` shows that the integrand of the delay integral
is integrable on `(0, ∞)` whenever the self correlation is measurable, satisfies the
bound above and vanishes for large delays, and the conjugation correlation is
measurable, bounded and vanishes for large delays. Near zero the integrand is bounded;
for large delays it is a multiple of `e^{-x} / (1 - e^{-x})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.Correlation

open MeasureTheory Set Finset Stage3i
open Shtukas.Tier1.Concrete (pair gammaDelay)

/-- A measurable function bounded by `M` that vanishes outside `[lo, hi]`. -/
structure Window (u : ℝ → ℝ) (M lo hi : ℝ) : Prop where
  measurable : Measurable u
  bound : ∀ t, |u t| ≤ M
  support : ∀ t, t ∉ Icc lo hi → u t = 0

theorem Window.nonneg {u : ℝ → ℝ} {M lo hi : ℝ} (h : Window u M lo hi) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bound 0)

/-- The components of an admissible profile share one window. -/
theorem exists_window {G : Type*} {f : G → ℝ → ℝ} (hf : IsAdm f) :
    ∃ M lo hi, ∀ g, Window (f g) M lo hi := by
  obtain ⟨m, ⟨M, hM⟩, lo, hi, hs⟩ := hf
  exact ⟨M, lo, hi, fun g => ⟨m g, hM g, hs g⟩⟩

section Pair

variable {u v : ℝ → ℝ} {M M' lo hi lo' hi' : ℝ}

/-- Pointwise bound for the integrand of a correlation. -/
theorem Window.abs_corr_le (hu : Window u M lo hi) (hv : Window v M' lo' hi') (x t : ℝ) :
    |u (t - x) * v t * Real.exp (-t)| ≤
      (Icc lo' hi').indicator (fun _ => M * M' * Real.exp (-lo')) t := by
  by_cases ht : t ∈ Icc lo' hi'
  · rw [indicator_of_mem ht, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h3 : Real.exp (-t) ≤ Real.exp (-lo') := Real.exp_le_exp.mpr (by linarith [ht.1])
    exact mul_le_mul (mul_le_mul (hu.bound _) (hv.bound t) (abs_nonneg _) hu.nonneg) h3
      (Real.exp_pos _).le (mul_nonneg hu.nonneg hv.nonneg)
  · rw [indicator_of_notMem ht, hv.support t ht, mul_zero, zero_mul, abs_zero]

theorem Window.measurable_corr (hu : Window u M lo hi) (hv : Window v M' lo' hi') (x : ℝ) :
    Measurable fun t => u (t - x) * v t * Real.exp (-t) :=
  ((hu.measurable.comp (measurable_id.sub_const x)).mul hv.measurable).mul
    (Real.measurable_exp.comp measurable_neg)

/-- A constant on a bounded interval is integrable. -/
theorem integrable_window_bound (c lo hi : ℝ) :
    Integrable ((Icc lo hi).indicator fun _ : ℝ => c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))

/-- The integrand of a correlation is integrable. -/
theorem Window.integrable_corr (hu : Window u M lo hi) (hv : Window v M' lo' hi') (x : ℝ) :
    Integrable fun t => u (t - x) * v t * Real.exp (-t) :=
  (integrable_window_bound _ lo' hi').mono' (hu.measurable_corr hv x).aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hu.abs_corr_le hv x t)

/-- Correlations are bounded uniformly in the delay. -/
theorem Window.abs_pair_le (hu : Window u M lo hi) (hv : Window v M' lo' hi') (x : ℝ) :
    |pair u v x| ≤ ∫ t, (Icc lo' hi').indicator (fun _ => M * M' * Real.exp (-lo')) t :=
  norm_integral_le_of_norm_le (integrable_window_bound _ lo' hi')
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hu.abs_corr_le hv x t)

/-- Correlations vanish for delays beyond the windows. -/
theorem Window.pair_eq_zero (hu : Window u M lo hi) (hv : Window v M' lo' hi') {x : ℝ}
    (hx : hi' - lo < x) : pair u v x = 0 := by
  have h0 : (fun t => u (t - x) * v t * Real.exp (-t)) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ Icc lo' hi'
    · rw [hu.support (t - x) (fun h => by linarith [h.1, ht.2]), zero_mul, zero_mul]
    · rw [hv.support t ht, mul_zero, zero_mul]
  unfold pair
  rw [h0, integral_zero]

/-- Correlations are measurable in the delay. -/
theorem Window.measurable_pair (hu : Window u M lo hi) (hv : Window v M' lo' hi') :
    Measurable fun x => pair u v x := by
  have h : StronglyMeasurable
      (Function.uncurry fun x t : ℝ => u (t - x) * v t * Real.exp (-t)) :=
    (((hu.measurable.comp (measurable_snd.sub measurable_fst)).mul
      (hv.measurable.comp measurable_snd)).mul
        (Real.measurable_exp.comp measurable_snd.neg)).stronglyMeasurable
  exact h.integral_prod_right.measurable

end Pair

section Bilinear

variable {u u' v v' : ℝ → ℝ} {M M' M'' lo hi lo' hi' lo'' hi'' : ℝ}

theorem Window.pair_add_left (hu : Window u M lo hi) (hu' : Window u' M' lo' hi')
    (hv : Window v M'' lo'' hi'') (x : ℝ) :
    pair (u + u') v x = pair u v x + pair u' v x := by
  unfold pair
  rw [← integral_add (hu.integrable_corr hv x) (hu'.integrable_corr hv x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply]
  ring

theorem Window.pair_add_right (hu : Window u M lo hi) (hv : Window v M' lo' hi')
    (hv' : Window v' M'' lo'' hi'') (x : ℝ) :
    pair u (v + v') x = pair u v x + pair u v' x := by
  unfold pair
  rw [← integral_add (hu.integrable_corr hv x) (hu.integrable_corr hv' x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply]
  ring

theorem pair_smul_left (a : ℝ) (u v : ℝ → ℝ) (x : ℝ) : pair (a • u) v x = a * pair u v x := by
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_smul_right (a : ℝ) (u v : ℝ → ℝ) (x : ℝ) : pair u (a • v) x = a * pair u v x := by
  unfold pair
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end Bilinear

section Steps

/-- `u` takes the same value at `t ≤ t'` whenever no point of `s` lies in `(t, t']`. -/
def BreaksIn (s : Finset ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t t', t ≤ t' → (∀ p ∈ s, ¬(t < p ∧ p ≤ t')) → u t = u t'

theorem breaksIn_ico (a b : ℝ) : BreaksIn {a, b} (ico a b) := by
  intro t t' htt hp
  have ha := hp a (by simp)
  have hb := hp b (by simp)
  have h1 : t ∈ Ico a b ↔ t' ∈ Ico a b := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.trans htt, ?_⟩
      by_contra h3
      exact hb ⟨h2, not_lt.mp h3⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, htt.trans_lt h2⟩
      by_contra h3
      exact ha ⟨not_le.mp h3, h1⟩
  by_cases ht : t ∈ Ico a b
  · rw [ico, indicator_of_mem ht, indicator_of_mem (h1.mp ht)]
  · rw [ico, indicator_of_notMem ht, indicator_of_notMem (fun h => ht (h1.mpr h))]

/-- A step function is constant between finitely many break points. -/
theorem stepFns_breaksIn {u : ℝ → ℝ} (hu : u ∈ stepFns) : ∃ s : Finset ℝ, BreaksIn s u := by
  classical
  unfold stepFns at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    exact ⟨{a, b}, breaksIn_ico a b⟩
  | zero => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    refine ⟨s ∪ s', fun t t' htt hp => ?_⟩
    rw [Pi.add_apply, Pi.add_apply,
      hs t t' htt fun p hp' => hp p (Finset.mem_union_left _ hp'),
      hs' t t' htt fun p hp' => hp p (Finset.mem_union_right _ hp')]
  | smul c x _ hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨s, fun t t' htt hp => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, hs t t' htt hp]

variable {u v : ℝ → ℝ} {M M' lo hi lo' hi' : ℝ}

/-- The correlation of a step function with a bounded function is Lipschitz at delay
zero: the translate of `u` by `x ≥ 0` differs from `u` only within `x` to the right of
a break point. -/
theorem Window.abs_pair_sub_le (hu : Window u M lo hi) (hv : Window v M' lo' hi')
    {s : Finset ℝ} (hs : BreaksIn s u) {x : ℝ} (hx : 0 ≤ x) :
    |pair u v x - pair u v 0| ≤ (∑ p ∈ s, 2 * M * M' * Real.exp (-p)) * x := by
  have hM := hu.nonneg
  have hM' := hv.nonneg
  have hix := hu.integrable_corr hv x
  have hi0 := hu.integrable_corr hv 0
  unfold pair
  rw [← integral_sub hix hi0]
  have hgp : ∀ p ∈ s, Integrable
      ((Ico p (p + x)).indicator fun _ : ℝ => 2 * M * M' * Real.exp (-p)) := fun p _ =>
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp [Real.volume_Ico]))
  have hg : Integrable fun t =>
      ∑ p ∈ s, (Ico p (p + x)).indicator (fun _ : ℝ => 2 * M * M' * Real.exp (-p)) t :=
    integrable_finsetSum _ hgp
  have hgi : ∫ t, ∑ p ∈ s, (Ico p (p + x)).indicator (fun _ : ℝ => 2 * M * M' * Real.exp (-p)) t =
      (∑ p ∈ s, 2 * M * M' * Real.exp (-p)) * x := by
    rw [integral_finsetSum _ hgp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_indicator_const _ measurableSet_Ico, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  rw [← hgi, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  have hnn : ∀ p ∈ s,
      0 ≤ (Ico p (p + x)).indicator (fun _ : ℝ => 2 * M * M' * Real.exp (-p)) t := fun p _ =>
    indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM) hM')
      (Real.exp_pos _).le) t
  by_cases heq : u (t - x) = u t
  · rw [sub_zero, heq, sub_self, abs_zero]
    exact Finset.sum_nonneg hnn
  · have hex : ∃ p ∈ s, t - x < p ∧ p ≤ t := by
      by_contra hne
      exact heq (hs (t - x) t (by linarith) fun p hp hpp => hne ⟨p, hp, hpp⟩)
    obtain ⟨p, hp, hp1, hp2⟩ := hex
    have hmem : t ∈ Ico p (p + x) := ⟨hp2, by linarith⟩
    have hterm : |u (t - x) * v t * Real.exp (-t) - u (t - 0) * v t * Real.exp (-t)| ≤
        2 * M * M' * Real.exp (-p) := by
      rw [sub_zero, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |u (t - x) - u t| ≤ 2 * M := by
        have h2 := abs_sub (u (t - x)) (u t)
        linarith [hu.bound (t - x), hu.bound t]
      have h3 : Real.exp (-t) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (mul_le_mul h1 (hv.bound t) (abs_nonneg _) (by linarith)) h3
        (Real.exp_pos _).le (mul_nonneg (by linarith) hM')
    calc |u (t - x) * v t * Real.exp (-t) - u (t - 0) * v t * Real.exp (-t)|
        ≤ 2 * M * M' * Real.exp (-p) := hterm
      _ = (Ico p (p + x)).indicator (fun _ : ℝ => 2 * M * M' * Real.exp (-p)) t :=
        (indicator_of_mem hmem (fun _ : ℝ => 2 * M * M' * Real.exp (-p))).symm
      _ ≤ ∑ p ∈ s, (Ico p (p + x)).indicator (fun _ : ℝ => 2 * M * M' * Real.exp (-p)) t :=
        Finset.single_le_sum
          (f := fun p => (Ico p (p + x)).indicator (fun _ : ℝ => 2 * M * M' * Real.exp (-p)) t)
          hnn hp

end Steps

section Delay

/-- The integrand of the delay integral in `gammaDelay`. -/
def delayIntegrand (f c : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp (-x) * f 0 - f x) / (1 - Real.exp (-x)) - c x / (1 + Real.exp (-x))

theorem gammaDelay_eq (f c : ℝ → ℝ) :
    gammaDelay f c = (-(Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * f 0 +
      ∫ x in Ioi (0 : ℝ), delayIntegrand f c x) / 2 := rfl

theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  linarith

/-- The delay integrand is integrable on `(0, ∞)` when the self correlation `f` is
Lipschitz at zero and both correlations are measurable and vanish beyond `w`. -/
theorem integrableOn_delayIntegrand {f c : ℝ → ℝ} {w C K : ℝ} (hw : 0 < w)
    (hfm : Measurable f) (hcm : Measurable c)
    (hf0 : ∀ x, 0 ≤ x → |f x - f 0| ≤ C * x) (hfw : ∀ x, w < x → f x = 0)
    (hcb : ∀ x, |c x| ≤ K) (hcw : ∀ x, w < x → c x = 0) :
    IntegrableOn (delayIntegrand f c) (Ioi 0) := by
  have hC : 0 ≤ C := by
    have h1 := hf0 w hw.le
    by_contra hneg
    have h2 : C * w < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hw
    linarith [abs_nonneg (f w - f 0)]
  have hK : 0 ≤ K := (abs_nonneg _).trans (hcb 0)
  have hmeas : Measurable (delayIntegrand f c) :=
    ((((Real.measurable_exp.comp measurable_neg).mul_const (f 0)).sub hfm).div
      (measurable_const.sub (Real.measurable_exp.comp measurable_neg))).sub
      (hcm.div (measurable_const.add (Real.measurable_exp.comp measurable_neg)))
  rw [← Ioc_union_Ioi_eq_Ioi hw.le, integrableOn_union]
  constructor
  · refine Measure.integrableOn_of_bounded (M := |f 0| + C * (1 + w) + K)
      (by simp [Real.volume_Ioc]) hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs]
    have hx0 : 0 < x := hx.1
    have hden := one_sub_exp_neg_pos hx0
    have h1 : (Real.exp (-x) * f 0 - f x) / (1 - Real.exp (-x)) =
        -f 0 + (f 0 - f x) / (1 - Real.exp (-x)) := by
      field_simp
      ring
    have h4 : x ≤ (1 + x) * (1 - Real.exp (-x)) := by
      have h5 : (1 + x) * Real.exp (-x) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
        linarith [Real.add_one_le_exp x]
      linarith
    have h2 : |(f 0 - f x) / (1 - Real.exp (-x))| ≤ C * (1 + w) := by
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have h3 : |f 0 - f x| ≤ C * x := by
        rw [abs_sub_comm]
        exact hf0 x hx0.le
      calc |f 0 - f x| ≤ C * x := h3
        _ ≤ C * ((1 + x) * (1 - Real.exp (-x))) := mul_le_mul_of_nonneg_left h4 hC
        _ ≤ C * ((1 + w) * (1 - Real.exp (-x))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [hx.2]) hden.le) hC
        _ = C * (1 + w) * (1 - Real.exp (-x)) := by ring
    have h5 : |c x / (1 + Real.exp (-x))| ≤ K := by
      have hp : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      nlinarith [hcb x, Real.exp_pos (-x)]
    unfold delayIntegrand
    rw [h1]
    calc |-f 0 + (f 0 - f x) / (1 - Real.exp (-x)) - c x / (1 + Real.exp (-x))|
        ≤ |-f 0 + (f 0 - f x) / (1 - Real.exp (-x))| + |c x / (1 + Real.exp (-x))| :=
          abs_sub _ _
      _ ≤ |-f 0| + |(f 0 - f x) / (1 - Real.exp (-x))| + |c x / (1 + Real.exp (-x))| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |f 0| + C * (1 + w) + K := by
          rw [abs_neg]
          linarith
  · have hdw := one_sub_exp_neg_pos hw
    have htail : IntegrableOn (fun x => |f 0| * (Real.exp (-x) / (1 - Real.exp (-w)))) (Ioi w) :=
      ((integrableOn_exp_neg_Ioi w).div_const _).const_mul _
    refine Integrable.mono' htail hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
    have hxw : w < x := hx
    have hden := one_sub_exp_neg_pos (hw.trans hxw)
    have hle : 1 - Real.exp (-w) ≤ 1 - Real.exp (-x) := by
      have := Real.exp_le_exp.mpr (by linarith : -x ≤ -w)
      linarith
    rw [Real.norm_eq_abs]
    unfold delayIntegrand
    rw [hfw x hxw, hcw x hxw, sub_zero, zero_div, sub_zero, abs_div, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos hden, mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hdw hle) (abs_nonneg _)

end Delay

end Shtukas.Tier1.Correlation
