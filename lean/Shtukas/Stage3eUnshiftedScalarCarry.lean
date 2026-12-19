module
public import Shtukas.Stage3eLandauLaplaceERH

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-! Stage 3e: unshifted rational carry, following ASHI Lemma 9.6.
The equal-slope case also supplies the zeta input to the rational
Landau argument. Energy uses a Gram estimate and dyadic contraction;
the explicit formula and zero statistics are hypotheses. -/

noncomputable section
namespace Shtukas.Stage3e
open MeasureTheory Set Filter Topology
open scoped ENNReal

open Real (exp)

def D_inf (U V x : ℝ) : ℤ := ⌊(U+V)*x⌋ - ⌊U*x⌋ - ⌊V*x⌋
def D_X (U V X x : ℝ) : ℤ := if x < X then D_inf U V x else 0

theorem carry_mem_zero_one (U V x : ℝ) : D_inf U V x = 0 ∨ D_inf U V x = 1 := by
  unfold D_inf; rw [add_mul]; rcases Int.floor_add_eq_or (U*x) (V*x) with h|h <;> omega

theorem carry_norm (U V x : ℝ) : ‖(D_inf U V x : ℂ)‖ ≤ 1 := by
  rcases carry_mem_zero_one U V x with h|h <;> simp [h]

theorem carry_meas (U V : ℝ) : Measurable (D_inf U V) := by unfold D_inf; fun_prop

variable {U V A β X x : ℝ}

theorem carry_small (hu : 0 < U) (hv : 0 < V) (hx : 0 ≤ x) (ht : (U+V)*x < 1) :
    D_inf U V x = 0 := by
  rw [add_mul] at ht
  have a := mul_nonneg hu.le hx
  have b := mul_nonneg hv.le hx
  simp [D_inf, add_mul, Int.floor_eq_zero_iff.mpr (show U*x+V*x ∈ Ico 0 1 from ⟨by linarith, ht⟩),
    Int.floor_eq_zero_iff.mpr (show U*x ∈ Ico 0 1 from ⟨a, by linarith⟩),
    Int.floor_eq_zero_iff.mpr (show V*x ∈ Ico 0 1 from ⟨b, by linarith⟩)]

theorem carry_band_iff (hu : 0 < U) (hv : 0 < V) (hx : 0 ≤ x) (ht : V*x < 1) :
    D_inf U V x = 1 ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ (U+V)*x ∧ U*x < m := by
  have h := carry_mem_zero_one U V x
  unfold D_inf at *
  rw [Int.floor_eq_zero_iff.mpr ⟨mul_nonneg hv.le hx,ht⟩] at h ⊢
  constructor
  · intro ha
    have hn : 0 ≤ ⌊U*x⌋ := Int.floor_nonneg.mpr (by positivity)
    refine ⟨⌊(U+V)*x⌋.toNat, by omega, ?_, ?_⟩
    · have := Int.floor_le ((U+V)*x)
      rw [← Int.toNat_of_nonneg (show 0 ≤ ⌊(U+V)*x⌋ by omega)] at this
      simpa only [Int.cast_natCast] using this
    · have h' := Int.floor_lt.mp (show ⌊U*x⌋ < (⌊(U+V)*x⌋.toNat : ℤ) by omega)
      simpa only [Int.cast_natCast] using h'
  · rintro ⟨m,_,hm,hx'⟩
    have := Int.le_floor.mpr (show ((m : ℤ) : ℝ) ≤ (U+V)*x by simpa using hm)
    have := Int.floor_lt.mpr (show U*x < ((m : ℤ) : ℝ) by simpa using hx')
    omega

def slopeU (A β : ℝ) := exp (-β)/A
def slopeV (A β : ℝ) := (1-exp (-β))/A

theorem slope_sum (A β : ℝ) : slopeU A β + slopeV A β = 1/A := by
  unfold slopeU slopeV; ring

theorem slopeV_pos (ha : 0 < A) (hb : 0 < β) : 0 < slopeV A β :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) ha

theorem carry_before (ha : 0 < A) (hb : 0 < β) (hx : x ∈ Ico 0 A) :
    D_inf (slopeU A β) (slopeV A β) x = 0 := by
  apply carry_small (show 0 < slopeU A β from div_pos (Real.exp_pos _) ha) (slopeV_pos ha hb) hx.1
  rw [slope_sum, one_div, inv_mul_lt_iff₀ ha, mul_one]; exact hx.2

theorem support_bands (ha : 0 < A) (hb : 0 < β) (hx : 0 ≤ x) (ht : x < 1/slopeV A β) :
    D_inf (slopeU A β) (slopeV A β) x = 1 ↔
    ∃ m : ℕ, 1 ≤ m ∧ m*A ≤ x ∧ x < m*A*exp β := by
  have hv := slopeV_pos ha hb
  rw [carry_band_iff (show 0 < slopeU A β from div_pos (Real.exp_pos _) ha) hv hx (by
    rwa [mul_comm, ← lt_div_iff₀ hv]), slope_sum]
  apply exists_congr; intro m
  unfold slopeU
  rw [one_div, le_inv_mul_iff₀ ha, Real.exp_neg]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> refine ⟨h1, by simpa [mul_comm] using h2, ?_⟩ <;>
    field_simp at h3 ⊢ <;> linarith

theorem exp_lt_two (hb : 0 < β) (hb' : β ≤ 1/8) : exp β < 2 := by
  refine (Real.exp_bound_div_one_sub_of_interval hb.le (by linarith)).trans_lt ?_
  rw [div_lt_iff₀ (by linarith : 0 < 1-β)]; linarith

theorem carry_on_interval (ha : 0 < A) (hb : 0 < β) (hb' : β ≤ 1/8)
    (hx : x ∈ Ico A (A*exp β)) : D_inf (slopeU A β) (slopeV A β) x = 1 := by
  have ht : x < 1/slopeV A β := by
    apply hx.2.trans
    rw [lt_div_iff₀ (slopeV_pos ha hb), slopeV, Real.exp_neg]
    field_simp; linarith [exp_lt_two hb hb']
  exact (support_bands ha hb (ha.le.trans hx.1) ht).mpr ⟨1,le_rfl,by simpa using hx⟩

theorem interval_le_carry (ha : 0 < A) (hb : 0 < β) (hb' : β ≤ 1/8) (hX : A*exp β ≤ X)
    (x : ℝ) : (Ico A (A*exp β)).indicator (fun _ => (1:ℤ)) x ≤ D_X (slopeU A β) (slopeV A β) X x := by
  by_cases h : x ∈ Ico A (A*exp β)
  · simp [h, D_X, h.2.trans_le hX, carry_on_interval ha hb hb' h]
  rw [indicator_of_notMem h, D_X]
  have := carry_mem_zero_one (slopeU A β) (slopeV A β) x
  split <;> omega

section Mellin

def power (s : ℂ) (x : ℝ) := (x : ℂ)^(-s-1)
def H (f : ℝ → ℤ) (s : ℂ) := ∫ x in Ioi (0:ℝ), (f x : ℂ) * power s x

theorem jump_int {s : ℂ} (hs : 0 < s.re) (ha : 0 < A) :
    IntegrableOn (power s) (Ioi A) :=
  integrableOn_Ioi_cpow_of_lt (by simp; linarith) ha

theorem jump_eval {s : ℂ} (hs : 0 < s.re) (ha : 0 < A) :
    (∫ x in Ioi A, power s x) = (A : ℂ)^(-s)/s := by
  unfold power
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) ha, sub_add_cancel, neg_div_neg_eq]

theorem jump_norm {s : ℂ} (hs : 0 < s.re) (ha : 0 < A) :
    (∫ x in Ioi A, ‖power s x‖) = A^(-s.re)/s.re := by
  have h : ∀ᵐ x ∂volume.restrict (Ioi A), ‖power s x‖ = x^(-s.re-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [power, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans hx)]
  rw [integral_congr_ae h, integral_Ioi_rpow_of_lt (by linarith) ha, sub_add_cancel, neg_div_neg_eq]

def step (a : ℝ) (s : ℂ) (n : ℕ) := (Ici (((n:ℝ)+1)/a)).indicator (power s)

theorem steps_floor (ha : 0 < A) (s : ℂ) (hx : 0 ≤ x) :
    (∑' n, step A s n x) = (⌊A*x⌋ : ℂ) * power s x := by
  have h (n : ℕ) : x ∈ Ici (((n:ℝ)+1)/A) ↔ n < ⌊A*x⌋₊ := by
    rw [mem_Ici, div_le_iff₀ ha, mul_comm x, ← Nat.succ_le_iff,
      Nat.le_floor_iff (by positivity), Nat.cast_succ]
  rw [tsum_eq_sum (s := Finset.range ⌊A*x⌋₊)]
  · unfold step; rw [Finset.sum_congr rfl (g := fun _ => power s x) (fun n hn =>
      indicator_of_mem ((h n).mpr (Finset.mem_range.mp hn)) _)]
    simp [← Int.natCast_floor_eq_floor (show 0 ≤ A*x by positivity)]
  · intro n hn; exact indicator_of_notMem (mt (h n).mp (mt Finset.mem_range.mpr hn)) _

theorem step_restrict {a : ℝ} (ha : 0 < a) :
    (volume.restrict (Ioi (0:ℝ))).restrict (Ici a) = volume.restrict (Ioi a) := by
  rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ioi.mpr ha),
    restrict_Ioi_eq_restrict_Ici]

theorem floor_mellin (ha : 0 < A) {s : ℂ} (hs : 1 < s.re) :
    H (fun x => ⌊A*x⌋) s = ((A:ℂ)^s/s) * riemannZeta s := by
  have hs' : 0 < s.re := by linarith
  have hp (n : ℕ) : 0 < ((n:ℝ)+1)/A := by positivity
  have hi (n : ℕ) : Integrable (step A s n) (volume.restrict (Ioi 0)) := by
    rw [step, integrable_indicator_iff measurableSet_Ici, IntegrableOn, step_restrict (hp n)]
    exact jump_int hs' (hp n)
  have ht : Summable fun n => ∫ x in Ioi (0:ℝ), ‖step A s n x‖ := by
    refine (((Real.summable_one_div_nat_add_rpow 1 s.re).mpr hs).mul_left
      (A^s.re / s.re)).congr ?_
    intro n
    simp_rw [step, norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ici, step_restrict (hp n), jump_norm hs' (hp n),
      Real.rpow_neg (hp n).le, Real.div_rpow (by positivity) ha.le, abs_of_pos (by positivity), inv_div]
    ring
  have eq : H (fun x => ⌊A*x⌋) s = ∫ x in Ioi (0:ℝ), ∑' n, step A s n x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (steps_floor ha s (le_of_lt hx)).symm
  rw [eq, ← integral_tsum_of_summable_integral_norm hi ht, zeta_eq_tsum_one_div_nat_add_one_cpow hs,
    ← tsum_mul_left]
  apply tsum_congr; intro n
  rw [step, integral_indicator measurableSet_Ici, step_restrict (hp n), jump_eval hs' (hp n),
    Complex.cpow_neg, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) ha.le,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, inv_div]
  ring

theorem floor_int (ha : 0 < A) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (⌊A*x⌋ : ℂ) * power s x) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  change H (fun x => ⌊A*x⌋) s ≠ 0
  rw [floor_mellin ha hs]
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  exact mul_ne_zero (div_ne_zero (by simp [Complex.cpow_eq_zero_iff,ha.ne']) hn)
    (riemannZeta_ne_zero_of_one_lt_re hs)

def coeff (U V : ℝ) (s : ℂ) := ((↑(U+V) : ℂ)^s - (U:ℂ)^s - (V:ℂ)^s)

theorem carry_mellin_eq_zeta (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 1 < s.re) :
    s * H (D_inf U V) s = coeff U V s * riemannZeta s := by
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have hw := add_pos hu hv
  have eq : H (D_inf U V) s = H (fun x => ⌊(U+V)*x⌋) s - H (fun x => ⌊U*x⌋) s -
      H (fun x => ⌊V*x⌋) s := by
    unfold H D_inf
    simp only [Int.cast_sub, sub_mul]
    rw [← integral_sub (floor_int hw hs) (floor_int hu hs)]
    exact integral_sub ((floor_int hw hs).sub (floor_int hu hs)) (floor_int hv hs)
  rw [eq, floor_mellin hw hs, floor_mellin hu hs, floor_mellin hv hs, coeff]
  field_simp

theorem coeff_one (U V : ℝ) : coeff U V 1 = 0 := by simp [coeff]

theorem carry_integral_analytic (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (D_inf U V x : ℂ) * power s x) (Ioi 0) ∧
    DifferentiableAt ℂ (H (D_inf U V)) s := by
  let f (x : ℝ) := (D_inf U V x : ℂ)
  have hf : Measurable f := (measurable_of_countable (fun n : ℤ => (n : ℂ))).comp (carry_meas U V)
  have hl : LocallyIntegrableOn f (Ioi 0) volume := by
    apply ((continuous_const (y := (1:ℂ))).locallyIntegrable.locallyIntegrableOn _).mono
      hf.aestronglyMeasurable
    exact ae_of_all _ fun x => by simpa [f] using carry_norm U V x
  have ht : f =O[atTop] fun x : ℝ => x ^ (-(0:ℝ)) :=
    Asymptotics.isBigO_of_le _ fun x => by simpa [f] using carry_norm U V x
  have hb : f =O[𝓝[>] 0] fun x : ℝ => x ^ (-(-s.re-1)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < 1/(U+V) by positivity))] with x hx hx'
    have hh := carry_small hu hv (le_of_lt hx) (by rwa [mul_comm, ← lt_div_iff₀ (by positivity : 0 < U+V)])
    simp [f,hh]
  have h₁ : (-s).re < 0 := by simp [hs]
  have h₂ : -s.re-1 < (-s).re := by simp
  have hi := mellinConvergent_of_isBigO_rpow hl ht h₁ hb h₂
  have hd := mellin_differentiableAt_of_isBigO_rpow hl ht h₁ hb h₂
  constructor
  · simpa only [MellinConvergent, f, smul_eq_mul, mul_comm, power] using hi
  have eq : H (D_inf U V) = fun z : ℂ => mellin f (-z) := by
    funext z; simp only [H, mellin, f, power, smul_eq_mul, mul_comm]
  rw [eq]; exact hd.comp s differentiableAt_id.neg

theorem coeff_entire (hu : 0 < U) (hv : 0 < V) : Differentiable ℂ (coeff U V) := by
  have hh (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun z : ℂ => (x:ℂ)^z) :=
    differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact ((hh _ (add_pos hu hv)).sub (hh _ hu)).sub (hh _ hv)

theorem carry_continuation (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 0 < s.re) :
    s * H (D_inf U V) s = dslope (coeff U V) 1 s * riemannZeta₁ s := by
  let R := {z : ℂ | 0 < z.re}
  have op : IsOpen R := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticOnNhd ℂ (fun z => z * H (D_inf U V) z) R := by
    apply DifferentiableOn.analyticOnNhd _ op
    exact fun z hz => (differentiableAt_id.mul (carry_integral_analytic hu hv hz).2).differentiableWithinAt
  have hb : AnalyticOnNhd ℂ (fun z => dslope (coeff U V) 1 z * riemannZeta₁ z) R :=
    fun z _ => (((coeff_entire hu hv).analyticAt z).dslope 1).mul (differentiable_riemannZeta₁.analyticAt z)
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ R by unfold R; norm_num) ?_ hs
  filter_upwards [Complex.continuous_re.continuousAt (lt_mem_nhds
    (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
  have hn : z ≠ 1 := by rintro rfl; exact lt_irrefl _ hz
  rw [carry_mellin_eq_zeta hu hv hz, riemannZeta_eq_inv_sub_mul hn, dslope_of_ne _ hn,
    slope_def_field, coeff_one]; ring

theorem carry_vanishes (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 0 < s.re)
    (hz : riemannZeta s = 0) : H (D_inf U V) s = 0 := by
  have hn : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
  rw [riemannZeta_eq_inv_sub_mul hn] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (sub_ne_zero.mpr hn))
  have hc := carry_continuation hu hv hs
  rw [he,mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by rintro rfl; simp at hs)

/-- Equal slopes: the odd/even step, positive on `(1/2,1)`. This gives
    a real zero exclusion without invoking a conditionally convergent series. -/
theorem equal_slopes_pos {t : ℝ} (ht : 0 < t) : 0 < (H (D_inf 1 1) t).re := by
  let f (x : ℝ) := (D_inf 1 1 x : ℂ) * power t x
  have hi : IntegrableOn f (Ioi 0) := (carry_integral_analytic one_pos one_pos
    (s := (t:ℂ)) ht).1
  have eq (x : ℝ) (hx : 0 < x) : (f x).re = (D_inf 1 1 x : ℝ) * x^(-t-1) := by
    have hp : power t x = (↑(x^(-t-1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hx.le]; simp [power]
    simp [f,hp]
  change 0 < RCLike.re (∫ x in Ioi 0, f x)
  rw [← integral_re hi]
  apply (integral_pos_iff_support_of_nonneg_ae _ hi.re).mpr
  · refine lt_of_lt_of_le (b := (volume.restrict (Ioi (0:ℝ))) (Ioo (1/2) 1)) ?_
      (measure_mono ?_)
    · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr
        (show Ioo (1/2:ℝ) 1 ⊆ Ioi 0 from fun x hx => show 0 < x by linarith [hx.1]), Real.volume_Ioo]
      norm_num
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hc := (carry_band_iff one_pos one_pos hx0.le (by simpa using hx.2)).mpr
      ⟨1,le_rfl,by push_cast; linarith [hx.1],by simpa using hx.2⟩
    change (f x).re ≠ 0
    rw [eq x hx0, hc, Int.cast_one]; positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 ≤ (f x).re
  have hx0 : 0 < x := hx
  rw [eq x hx0]; rcases carry_mem_zero_one 1 1 x with h|h <;> rw [h] <;> positivity

theorem zeta_ne_zero_real_unit_interval {t : ℝ} (ht : 0 < t) (_ht' : t < 1) :
    riemannZeta t ≠ 0 := by
  intro hz
  have hp := equal_slopes_pos ht
  rw [carry_vanishes one_pos one_pos ht hz] at hp
  exact lt_irrefl _ hp

theorem eta_pos_unit_interval {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < ((1 - (2:ℂ)^(1-(t:ℂ))) * riemannZeta t).re := by
  have hn : (t:ℂ) ≠ 1 := by exact_mod_cast ht'.ne
  have h := carry_continuation one_pos one_pos (s := t) ht
  rw [dslope_of_ne _ hn, slope_def_field, coeff_one, sub_zero, div_eq_mul_inv,
    mul_assoc, ← riemannZeta_eq_inv_sub_mul hn] at h
  have eq : ((2:ℂ)^(t:ℂ)) * ((1 - (2:ℂ)^(1-(t:ℂ))) * riemannZeta t) =
      t * H (D_inf 1 1) t := by
    rw [h, ← mul_assoc, mul_sub, mul_one, ← Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0)]
    simp [coeff]; ring_nf; simp
  have hh := congrArg Complex.re eq
  rw [show (2:ℂ)^(t:ℂ) = (↑((2:ℝ)^t) : ℂ) by rw [Complex.ofReal_cpow (by norm_num)]; norm_num,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hh
  exact pos_of_mul_pos_right (hh.symm ▸ mul_pos ht (equal_slopes_pos ht)) (by positivity)

def tail (U V X : ℝ) (s : ℂ) := ∫ x in Ioi X, (D_inf U V x : ℂ) * power s x

theorem truncation_tail (hu : 0 < U) (hv : 0 < V) (hx : 0 < X)
    {s : ℂ} (hs : 0 < s.re) (hz : riemannZeta s = 0) : H (D_X U V X) s = -tail U V X s := by
  have hi := (carry_integral_analytic hu hv hs).1
  have he := integral_add_compl (measurableSet_Iio (a := X)) hi
  rw [compl_Iio, step_restrict hx] at he
  have hc : H (D_X U V X) s = ∫ x in Iio X, (D_inf U V x : ℂ) * power s x
      ∂volume.restrict (Ioi 0) := by
    rw [← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by by_cases h : x < X <;> simp [D_X, h, indicator]
  rw [hc, eq_neg_iff_add_eq_zero, tail, he]; exact carry_vanishes hu hv hs hz

/-- Even cutoff identity with actual ordered alternating sums, not a `tsum`
    of the conditionally convergent series. -/
theorem eta_even_cut {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    (∑ n ∈ Finset.range (2*N), (-1:ℂ)^n * ((n:ℂ)+1)^(-s)) =
      s * (H (D_inf (1/2) (1/2)) s - tail (1/2) (1/2) (2*N) s) := by
  have hi := (carry_integral_analytic (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) hs).1
  let f (x : ℝ) := (D_inf (1/2) (1/2) x : ℂ)*power s x
  have split (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      (∫ u in Ico x y, f u) + tail (1/2) (1/2) y s = tail (1/2) (1/2) x s := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy]
    exact intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hx))
      (hi.mono_set (Ioi_subset_Ioi (hx.trans hxy)))
  induction N with
  | zero => simp [tail,H]
  | succ n ih =>
    let x : ℝ := 2*n
    have hx : 0 ≤ x := by unfold x; positivity
    have hfloor (u : ℝ) (hu : u ∈ Ico x (x+2)) : ⌊1/2*u⌋ = (n:ℤ) := by
      rw [Int.floor_eq_iff,Int.cast_natCast]; unfold x at hu; constructor <;> linarith [hu.1,hu.2]
    have h1 := split x (x+1) hx (by linarith)
    have h2 := split (x+1) (x+2) (by positivity) (by linarith)
    have hz : (∫ u in Ico x (x+1), f u) = 0 := by
      have he : ∀ᵐ u ∂volume.restrict (Ico x (x+1)), f u = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
        have hh := hfloor u ⟨hu.1,by linarith [hu.2]⟩
        have hh' : ⌊u⌋ = 2*(n:ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; exact hu
        norm_num [f,D_inf,hh,hh']
        left; ring
      rw [integral_congr_ae he]; simp
    have ho : (∫ u in Ico (x+1) (x+2), f u) = ∫ u in Ico (x+1) (x+2), power s u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      have hh := hfloor u ⟨by linarith [hu.1],hu.2⟩
      have hh' : ⌊u⌋ = 2*(n:ℤ)+1 := by
        rw [Int.floor_eq_iff]; push_cast; unfold x at hu; constructor <;> linarith [hu.1,hu.2]
      have hD : D_inf (1/2) (1/2) u = 1 := by
        unfold D_inf; rw [show (1:ℝ)/2+1/2 = 1 by norm_num, one_mul,hh,hh']; ring
      simp only [f,hD, Int.cast_one,one_mul]
    have he := intervalIntegral.integral_interval_add_Ioi (jump_int hs (show 0 < x+1 by positivity))
      (jump_int hs (show 0 < x+2 by positivity))
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
      jump_eval hs (by positivity),jump_eval hs (by positivity)] at he
    rw [hz,zero_add] at h1
    rw [ho,eq_sub_of_add_eq he] at h2
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw [show 2*(n:ℝ) = x from rfl,← h1,← h2]
    simp only [pow_succ, pow_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_succ, mul_add,mul_one,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_ofNat,x,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring_nf
    field_simp; ring

theorem eta_even_limit {s : ℂ} (hs : 0 < s.re) (hn : s ≠ 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2*N), (-1:ℂ)^n * ((n:ℂ)+1)^(-s))
      atTop (𝓝 ((1-(2:ℂ)^(1-s))*riemannZeta s)) := by
  let a : ℝ := 1/2
  have ht : Tendsto (fun N : ℕ => tail a a (2*N) s) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun n => by linarith [(Nat.cast_nonneg (α := ℝ) n)]) tendsto_natCast_atTop_atTop)
  have he := carry_continuation (show 0 < a by unfold a; norm_num) (show 0 < a by unfold a; norm_num) hs
  rw [dslope_of_ne _ hn, slope_def_field, coeff_one, sub_zero, div_eq_mul_inv,
    mul_assoc, ← riemannZeta_eq_inv_sub_mul hn] at he
  have ec : coeff a a s = 1-(2:ℂ)^(1-s) := by
    rw [coeff,show a+a = 1 by unfold a; norm_num,Complex.ofReal_one,Complex.one_cpow,
      show a = 1/2 from rfl,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (by norm_num) (by norm_num),
      Complex.ofReal_one, Complex.ofReal_ofNat,Complex.one_cpow,
      Complex.cpow_sub _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one]; ring
  rw [ec] at he
  simp_rw [eta_even_cut hs]
  rw [← he]
  simpa only [sub_zero] using (tendsto_const_nhds (x := H (D_inf a a) s) |>.sub ht).const_mul s

/-- Rational Landau handoff. `E` collects the elementary polynomial
    transform and the finite Euler terms. Only the actual Euler germ at
    `c > 1/2` is required. The pole is removed by a divided difference. -/
theorem landau_rational {U : ℝ → ℝ} (hm : Measurable U) (hp : ∀ x ≥ 0, 0 ≤ U x)
    {b : ℝ} (hb : 0 < b) (hi : Integrable (damp U b) ray)
    {β c : ℝ} (hc : b < c) (hc' : 1/2 < c)
    {E : ℂ → ℂ} (hE : ∀ t : ℝ, 0 < t → AnalyticAt ℂ E t)
    (he : Lap U =ᶠ[𝓝 (c : ℂ)] fun z => E z + W β z *
      (deriv riemannZeta (1/2+z)/riemannZeta (1/2+z)) + W β (1/2)/(z-1/2)) :
    ∀ t > 0, Integrable (damp U t) ray := by
  let F (z : ℂ) := E z + W β z * (deriv riemannZeta₁ (1/2+z)/riemannZeta₁ (1/2+z)) -
    dslope (W β) (1/2) z
  have hz {s : ℂ} (h : riemannZeta s ≠ 0) : riemannZeta₁ s ≠ 0 := by
    by_cases h1 : s = 1
    · rw [h1,riemannZeta₁_one]; exact one_ne_zero
    intro hh; apply h; rw [riemannZeta_eq_inv_sub_mul h1,hh,mul_zero]
  refine landau_abscissa_zero hm hp hb hi (F := F) ?_ hc ?_
  · intro t ht
    have hn : riemannZeta₁ (1/2 + (t : ℂ)) ≠ 0 := by
      apply hz
      rw [show (1/2+(t:ℂ)) = (↑(1/2+t : ℝ) : ℂ) by push_cast; rfl]
      by_cases h : 1/2+t < 1
      · exact zeta_ne_zero_real_unit_interval (by linarith) h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h)
    have h1 := differentiable_riemannZeta₁.analyticAt (1/2+(t:ℂ))
    have h2 := (h1.deriv.div h1 hn).comp (show AnalyticAt ℂ (fun z => 1/2+z) (t:ℂ) by fun_prop)
    have hw := (W_entire β).analyticAt (t:ℂ)
    exact ((hE t ht).add (hw.mul h2)).sub (hw.dslope (1/2))
  filter_upwards [he, Complex.continuous_re.continuousAt (lt_mem_nhds
    (show (1:ℝ)/2 < (c:ℂ).re from hc'))] with z he' h
  change 1/2 < z.re at h
  have h1 : 1 < ((1:ℂ)/2+z).re := by norm_num; linarith
  have h2 : (1:ℂ)/2+z ≠ 1 := by intro e; rw [e] at h1; exact lt_irrefl _ h1
  have h3 : z ≠ 1/2 := by intro e; apply h2; rw [e]; ring
  have hn := hz (riemannZeta_ne_zero_of_one_lt_re h1)
  rw [he']
  unfold F
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add h2, riemannZeta_eq_inv_sub_mul h2,
    dslope_of_ne _ h3, slope_def_field, show (1:ℂ)/2+z-1 = z-1/2 by ring]
  have := sub_ne_zero.mpr h3
  generalize (z - 1/2) = d at this ⊢
  generalize riemannZeta₁ (1/2+z) = v at hn ⊢
  field_simp; ring

theorem dyadic_block_bound (U V : ℝ) (hx : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    ‖tail U V X s‖ ≤ X^(-s.re)/s.re := by
  rw [← jump_norm hs hx]
  apply norm_integral_le_of_norm_le (jump_int hs hx).norm
  filter_upwards with x
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (carry_norm U V x)

theorem carry_zero_tendsto (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 0 < s.re)
    (hz : riemannZeta s = 0) : Tendsto (fun X => H (D_X U V X) s) atTop (𝓝 0) := by
  have h : Tendsto (fun X => tail U V X s) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  refine (show Tendsto (fun X => -tail U V X s) atTop (𝓝 0) by simpa using h.neg).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  exact (truncation_tail hu hv hX hs hz).symm

/-- A single step on a bounded block gives a difference of two exact primitives. -/
theorem step_block {s : ℂ} (hs : 0 < s.re) (hx : 0 < X) (n : ℕ) :
    IntegrableOn (step A s n) (Ioc X (2*X)) ∧
    ‖∫ x in Ioc X (2*X), step A s n x‖ ≤ 2 * (X^(-s.re)/‖s‖) := by
  let b : ℝ := (n+1)/A
  have hi {t : ℝ} (ht : 0 < t) : IntegrableOn (step A s n) (Ioi t) :=
    (jump_int hs ht).indicator measurableSet_Ici
  have bound (t : ℝ) (ht : X ≤ t) : ‖∫ x in Ioi t, step A s n x‖ ≤ X^(-s.re)/‖s‖ := by
    have hm : 0 < max t b := hx.trans_le (ht.trans (le_max_left _ _))
    have eq : (∫ x in Ioi t, step A s n x) = ∫ x in Ioi (max t b), power s x := by
      rw [step, setIntegral_indicator measurableSet_Ici, ← Ioi_inter_Ioi]
      apply setIntegral_congr_set
      exact ae_eq_set_inter (by rfl) Ioi_ae_eq_Ici.symm
    rw [eq, jump_eval hs hm, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hm, Complex.neg_re]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx (ht.trans (le_max_left _ _)) (neg_nonpos.mpr hs.le)) (norm_nonneg _)
  have h := intervalIntegral.integral_interval_add_Ioi (hi hx) (hi (show 0 < 2*X by positivity))
  rw [intervalIntegral.integral_of_le (by linarith)] at h
  refine ⟨(hi hx).mono_set Ioc_subset_Ioi_self, ?_⟩
  rw [eq_sub_of_add_eq h, two_mul (X^(-s.re)/‖s‖)]
  exact (norm_sub_le _ _).trans (add_le_add (bound X le_rfl) (bound (2*X) (by linarith)))

theorem floor_block (ha : 0 < A) {s : ℂ} (hs : 0 < s.re) (hx : 0 < X) :
    IntegrableOn (fun x : ℝ => (⌊A*x⌋ : ℂ)*power s x) (Ioc X (2*X)) ∧
    ‖∫ x in Ioc X (2*X), (⌊A*x⌋ : ℂ)*power s x‖ ≤ A*(2*X)*(2*(X^(-s.re)/‖s‖)) := by
  let R := Finset.range ⌊A*(2*X)⌋₊
  have eq : (fun x : ℝ => (⌊A*x⌋ : ℂ)*power s x) =ᵐ[volume.restrict (Ioc X (2*X))]
      fun x => ∑ n ∈ R, step A s n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
    rw [← steps_floor ha s (hx.trans hx'.1).le]
    apply tsum_eq_sum
    intro n hn
    apply indicator_of_notMem
    intro h
    have hm := (div_le_iff₀ ha).mp h
    apply hn
    rw [Finset.mem_range, ← Nat.succ_le_iff]
    apply Nat.le_floor; rw [Nat.cast_succ]
    exact hm.trans (by rw [mul_comm x]; gcongr; exact hx'.2)
  have hi := fun n (_ : n ∈ R) => (step_block (A := A) hs hx n).1
  refine ⟨(integrable_finsetSum R hi).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_finsetSum R hi]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (step_block (A := A) hs hx i).2)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

theorem dyadic_high_bound (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 0 < s.re) (hx : 0 < X) :
    ‖∫ x in Ioc X (2*X), (D_inf U V x : ℂ)*power s x‖ ≤
      8*(U+V)*X*(X^(-s.re)/‖s‖) := by
  obtain ⟨iw,hw⟩ := floor_block (add_pos hu hv) hs hx
  obtain ⟨iu,hu'⟩ := floor_block hu hs hx
  obtain ⟨iv,hv'⟩ := floor_block hv hs hx
  have hh := integral_sub (iw.sub iu) iv
  simp only [Pi.sub_apply] at hh
  simp only [D_inf,Int.cast_sub,sub_mul]
  rw [hh, integral_sub iw iu]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith))
end Mellin

def invSq (x : ℝ) := 1/x^2

theorem invSq_tail (ha : 0 < A) : IntegrableOn invSq (Ioi A) ∧ (∫ x in Ioi A, invSq x) = 1/A := by
  have eq : invSq = fun x : ℝ => x^(-(2:ℝ)) := by
    funext x; rw [show -(2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast, invSq]; norm_num
  rw [eq]
  refine ⟨integrableOn_Ioi_rpow_of_lt (by norm_num) ha, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha, show -(2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
  ring

theorem band_integral (ha : 0 < A) (hb : 0 < β) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn invSq (Ico (m*A) (m*A*exp β)) ∧
    (∫ x in Ico (m*A) (m*A*exp β), invSq x) = slopeV A β * (1/(m:ℝ)) := by
  have hm' : 0 < m := by omega
  obtain ⟨hi,ei⟩ := invSq_tail (show 0 < m*A by positivity)
  obtain ⟨hj,ej⟩ := invSq_tail (show 0 < m*A*exp β by positivity)
  have e := intervalIntegral.integral_interval_add_Ioi hi hj
  rw [intervalIntegral.integral_of_le (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr hb.le)), ej, ei] at e
  constructor
  · rw [IntegrableOn, restrict_Ico_eq_restrict_Ioc]; exact hi.mono_set Ioc_subset_Ioi_self
  rw [integral_Ico_eq_integral_Ioc, eq_sub_of_add_eq e, slopeV, Real.exp_neg]; ring

theorem carry_band_tail (ha : 0 < A) (hb : 0 < β) (hb' : β ≤ 1/8) :
    (∫ y in Ioi (2*A), (D_inf (slopeU A β) (slopeV A β) y : ℝ)/y^2) ≤
      slopeV A β * (1 + ∑ m ∈ Finset.Icc 2 ⌊1/(1-exp (-β))⌋₊, 1/(m:ℝ)) := by
  let T := 1/slopeV A β
  let R := Finset.Icc 2 ⌊1/(1-exp (-β))⌋₊
  let f (m : ℕ) := (Ico (m*A) (m*A*exp β)).indicator invSq
  have ht : 0 < T := one_div_pos.mpr (slopeV_pos ha hb)
  have hR (m : ℕ) (h : m ∈ R) := band_integral ha hb (Finset.mem_Icc.mp h).1
  have hf (m : ℕ) (h : m ∈ R) : Integrable (f m) :=
    (hR m h).1.integrable_indicator measurableSet_Ico
  have hi : Integrable ((Ici T).indicator invSq) := by
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
    exact (invSq_tail ht).1
  have hsum := integrable_finsetSum R hf
  rw [← integral_indicator measurableSet_Ioi]
  refine (integral_mono_of_nonneg ?_ (hi.add hsum) ?_).trans ?_
  · apply ae_of_all; intro y
    apply indicator_nonneg; intro z _
    rcases carry_mem_zero_one (slopeU A β) (slopeV A β) z with h|h <;> rw [h] <;> positivity
  · apply ae_of_all; intro y
    have hn (m : ℕ) (_ : m ∈ R) : 0 ≤ f m y := indicator_nonneg
      (fun z _ => by unfold invSq; positivity) _
    have ht' : 0 ≤ (Ici T).indicator invSq y := indicator_nonneg
      (fun z _ => by unfold invSq; positivity) _
    have hs := Finset.sum_nonneg hn
    simp only [Pi.add_apply]
    by_cases hy : y ∈ Ioi (2*A)
    · rw [indicator_of_mem hy]
      rcases carry_mem_zero_one (slopeU A β) (slopeV A β) y with h|h
      · simpa [h] using add_nonneg ht' hs
      rw [h,Int.cast_one]
      rcases le_or_gt T y with hty|hty
      · rw [indicator_of_mem (show y ∈ Ici T from hty)]; exact le_add_of_nonneg_right hs
      change 2*A < y at hy
      obtain ⟨m,hm,h1,h2⟩ := (support_bands ha hb (by linarith) hty).mp h
      have hm' : 2 ≤ m := by
        by_contra! h'
        have : m = 1 := by omega
        rw [this, Nat.cast_one, one_mul] at h2
        nlinarith [exp_lt_two hb hb']
      have h3 : m ∈ R := by
        rw [Finset.mem_Icc]; refine ⟨hm',Nat.le_floor ?_⟩
        have ht'' : T = (1/(1-exp (-β))) * A := by unfold T slopeV; rw [one_div, inv_div]; ring
        exact (le_of_mul_le_mul_right (h1.trans (hty.le.trans_eq ht'')) ha)
      have hl := Finset.single_le_sum hn h3
      unfold f at hl
      rw [indicator_of_mem (show y ∈ Ico _ _ from ⟨h1,h2⟩)] at hl
      exact hl.trans (le_add_of_nonneg_left ht')
    · rw [indicator_of_notMem hy]; exact add_nonneg ht' hs
  · simp only [Pi.add_apply]; rw [integral_add hi hsum, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      (invSq_tail ht).2, integral_finsetSum R hf]
    have eq (m : ℕ) (h : m ∈ R) : (∫ x, f m x) = slopeV A β * (1/(m:ℝ)) := by
      unfold f; rw [integral_indicator measurableSet_Ico, (hR m h).2]
    rw [Finset.sum_congr rfl eq, ← Finset.mul_sum]
    simp [T,R,mul_add]

/-! Energy: use contraction under `X ↦ 2X` rather than rearrange a triple series.
    `K` may be a multiple of `1+k`, for buckets of height `16^k`.
    The L² sampling estimate follows from a reciprocal-spacing zero count. -/

section Energy

def block (U V X : ℝ) (s : ℂ) := ∫ x in Ioc X (2*X), (D_inf U V x : ℂ)*power s x
def B (U V X : ℝ) (s : ℂ) := X^s.re * ‖block U V X s‖
def S (U V X : ℝ) (s : ℂ) := X^s.re * ‖tail U V X s‖

open scoped ComplexConjugate

/-- The denominator in the Gram matrix is a pure reciprocal spacing count. -/
def gapWeight (s t : ℂ) := 2/‖s + conj t + 1‖

theorem gapWeight_symm (s t : ℂ) : gapWeight s t = gapWeight t s := by
  unfold gapWeight
  rw [← Complex.norm_conj (s + conj t + 1)]; simp [add_comm]

theorem gram_jump {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) (hx : 0 < X) :
    IntegrableOn (fun x => power s x * conj (power t x)) (Ioc X (2*X)) ∧
    ‖∫ x in Ioc X (2*X), power s x * conj (power t x)‖ ≤
      2 * (X^(-(s + conj t + 1).re)/‖s + conj t + 1‖) := by
  let u := s + conj t + 1
  have hu : 0 < u.re := by simp [u]; linarith
  have h := step_block (A := 1/X) hu hx 0
  have eq : (fun x => power s x * conj (power t x)) =ᵐ[volume.restrict (Ioc X (2*X))]
      step (1/X) u 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
    have hp := hx.trans hx'.1
    have he : (conj (power t x)) = (x : ℂ)^(conj (-t-1)) := by
      rw [power, Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hp.le]; exact Real.pi_pos.ne),
        Complex.conj_ofReal]
    rw [he,step,indicator_of_mem (by simpa using hx'.1.le),power,power,← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr hp.ne')]
    simp only [map_sub,map_neg,map_one,u]; congr 1; ring
  rw [integral_congr_ae eq]; exact ⟨h.1.congr eq.symm,h.2⟩

def wave (X : ℝ) (a s : ℂ) (x : ℝ) := (conj a * (↑(X^s.re : ℝ) : ℂ)) * power s x

theorem gram_entry {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) (hx : 0 < X) (a b : ℂ) :
    IntegrableOn (fun x => wave X a s x * conj (wave X b t x)) (Ioc X (2*X)) ∧
    ‖∫ x in Ioc X (2*X), wave X a s x * conj (wave X b t x)‖ ≤
      (‖a‖^2 + ‖b‖^2) / 2 * (gapWeight s t / X) := by
  have eq : (fun x => wave X a s x * conj (wave X b t x)) = fun x =>
      ((conj a * (↑(X^s.re : ℝ) : ℂ)) * conj (conj b * (↑(X^t.re : ℝ) : ℂ))) *
        (power s x * conj (power t x)) := by
    funext x; unfold wave; rw [map_mul, mul_mul_mul_comm]
  rw [eq,integral_const_mul]
  obtain ⟨hi,hb⟩ := gram_jump hs ht hx
  refine ⟨hi.const_mul _, ?_⟩
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have he : (s + conj t + 1).re = s.re + t.re + 1 := by simp
  rw [Real.rpow_neg hx.le, he, Real.rpow_add_one hx.ne', Real.rpow_add hx]
  calc
    _ = (‖a‖ * ‖b‖) * (gapWeight s t / X) := by
      unfold gapWeight
      have hn : 0 < ‖s+conj t+1‖ := norm_pos_iff.mpr (fun h => by rw [h] at he; simp at he; linarith)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
      (by unfold gapWeight; positivity)

variable {K : ℝ} {r : Finset ℕ} {z : ℕ → ℂ}

theorem gram_total (hz : ∀ i ∈ r, 0 < (z i).re) (hx : 0 < X)
    (hc : ∀ i ∈ r, ∑ j ∈ r, gapWeight (z i) (z j) ≤ K^2) (a : ℕ → ℂ) :
    let g (x : ℝ) := ∑ i ∈ r, wave X (a i) (z i) x
    IntegrableOn (fun x => ‖g x‖^2) (Ioc X (2*X)) ∧
    (∫ x in Ioc X (2*X), ‖g x‖^2) ≤ (∑ i ∈ r, ‖a i‖^2) * (K^2/X) := by
  intro g
  let μ := volume.restrict (Ioc X (2*X))
  let f (i j : ℕ) (x : ℝ) := wave X (a i) (z i) x * conj (wave X (a j) (z j) x)
  have hi (i : ℕ) (h : i ∈ r) (j : ℕ) (h' : j ∈ r) : Integrable (f i j) μ :=
    (gram_entry (hz i h) (hz j h') hx _ _).1
  have eq : (fun x => (↑(‖g x‖^2 : ℝ) : ℂ)) = fun x => ∑ i ∈ r, ∑ j ∈ r, f i j x := by
    funext x; rw [Complex.ofReal_pow,← Complex.mul_conj']
    simp only [g, f, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsum := fun i h => integrable_finsetSum r (hi i h)
  have it : Integrable (fun x => ‖g x‖^2) μ := by
    have h := integrable_finsetSum r hsum
    rw [← eq] at h
    exact h.re.congr (ae_of_all _ fun x => Complex.ofReal_re _)
  refine ⟨it, ?_⟩
  have hpos : 0 ≤ ∫ x, ‖g x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  change (∫ x, ‖g x‖^2 ∂μ) ≤ _
  rw [← Real.norm_of_nonneg hpos, ← Complex.norm_real, ← integral_complex_ofReal, eq,
      integral_finsetSum r hsum]
  let d (i j : ℕ) := ‖a i‖^2 * (gapWeight (z i) (z j)/X)
  calc
    _ ≤ ∑ i ∈ r, ∑ j ∈ r, (d i j + d j i)/2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i hi'
      rw [integral_finsetSum r (hi i hi')]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      refine (gram_entry (hz i hi') (hz j hj) hx (a i) (a j)).2.trans ?_
      unfold d; rw [gapWeight_symm (z j)]; apply le_of_eq; ring
    _ = ∑ i ∈ r, ∑ j ∈ r, d i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => d j i)]; ring
    _ ≤ _ := by
      rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i hi'
      unfold d; rw [← Finset.mul_sum, ← Finset.sum_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hc i hi') hx.le) (sq_nonneg _)

theorem sampling_from_count (U V : ℝ) (hz : ∀ i ∈ r, 0 < (z i).re)
    (hc : ∀ i ∈ r, ∑ j ∈ r, gapWeight (z i) (z j) ≤ K^2) (hx : 0 < X) :
    ∑ i ∈ r, B U V X (z i)^2 ≤ K^2 := by
  let μ := volume.restrict (Ioc X (2*X))
  let f (x : ℝ) := (D_inf U V x : ℂ)
  let a (i : ℕ) := (↑(X^(z i).re : ℝ) : ℂ) * block U V X (z i)
  let g (x : ℝ) := ∑ i ∈ r, wave X (a i) (z i) x
  let L := ∑ i ∈ r, ‖a i‖^2
  have eq : ∑ i ∈ r, B U V X (z i)^2 = L := by
    apply Finset.sum_congr rfl; intro i _
    simp [a,B,abs_of_pos (Real.rpow_pos_of_pos hx _)]
  rw [eq]
  have im : Measurable f := (measurable_of_countable (fun n : ℤ => (n : ℂ))).comp (carry_meas U V)
  have hi (i : ℕ) (hi' : i ∈ r) : Integrable (fun x => f x * wave X (a i) (z i) x) μ := by
    have hj : Integrable (power (z i)) μ := (jump_int (hz i hi') hx).mono_set Ioc_subset_Ioi_self
    exact (hj.const_mul _).bdd_mul im.aestronglyMeasurable (ae_of_all _ (carry_norm U V))
  have he : (∫ x, f x * g x ∂μ) = (L:ℂ) := by
    simp only [g,Finset.mul_sum]
    rw [integral_finsetSum r hi]
    unfold L; rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [wave, mul_left_comm (f _), integral_const_mul]
    rw [Complex.ofReal_pow,← Complex.mul_conj',mul_comm (a i),mul_assoc]
    rfl
  obtain ⟨ig,hg⟩ := gram_total hz hx hc a
  change Integrable (fun x => ‖g x‖^2) μ at ig
  change (∫ x, ‖g x‖^2 ∂μ) ≤ L * (K^2/X) at hg
  have hL : 0 ≤ L := by unfold L; positivity
  rcases hL.eq_or_lt with h|h
  · rw [← h]; positivity
  let c := L/X
  have hc' : 0 < c := div_pos h hx
  have ht : Integrable (fun _ => c^2) μ := integrable_const _
  have hbound : ∀ᵐ x ∂μ, ‖(↑(2*c : ℝ) : ℂ)*(f x*g x)‖ ≤ c^2 + ‖g x‖^2 := by
    apply ae_of_all; intro x
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (carry_norm U V x))
      (by positivity : 0 ≤ 2*c)).trans (by nlinarith [sq_nonneg (c-‖g x‖)])
  have hh := norm_integral_le_of_norm_le (ht.add ig) hbound
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,he,← Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    integral_add ht ig] at hh
  have hh' : (∫ _x, c^2 ∂μ) = X*c^2 := by
    unfold μ; rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]; ring
  rw [hh'] at hh
  apply le_of_mul_le_mul_left _ hc'
  have aux : X*c^2 = c*L := by unfold c; field_simp
  have aux' : L*(K^2/X) = c*K^2 := by unfold c; ring
  linarith only [hh,hg,aux,aux']

theorem contraction {f : ℝ → ℝ} {K b M : ℝ} (hk : 1 ≤ K)
    (hm : ∀ x ≥ 1, f x ≤ M)
    (h : ∀ x ≥ 1, K*f x ≤ b + (K-1)*f (2*x)) (hx : 1 ≤ X) : f X ≤ b := by
  let R := f '' Ici 1
  have hb : BddAbove R := ⟨M, by rintro _ ⟨x,hx',rfl⟩; exact hm x hx'⟩
  have hk' : 0 < K := by linarith
  have hsup : sSup R ≤ (b+(K-1)*sSup R)/K := by
    refine csSup_le ⟨f X, X, hx, rfl⟩ ?_
    rintro _ ⟨x,hx',rfl⟩
    change 1 ≤ x at hx'
    rw [le_div_iff₀ hk', mul_comm]
    exact (h x hx').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_csSup hb (show f (2*x) ∈ R from ⟨2*x,by rw [mem_Ici]; linarith,rfl⟩)) (by linarith)))
  rw [le_div_iff₀ hk'] at hsup
  exact (le_csSup hb (show f X ∈ R from ⟨X,hx,rfl⟩)).trans (by linarith)

structure Sample (U V K : ℝ) (k : ℕ) (r : Finset ℕ) (z : ℕ → ℂ) : Prop where
  size : 1 ≤ K
  count : (r.card : ℝ) ≤ K^2*((2:ℝ)^k)^4
  zero : ∀ i ∈ r, riemannZeta (z i) = 0
  pos : ∀ i ∈ r, 0 < (z i).re
  gap : ∀ i ∈ r, K*(2:ℝ)^(-(z i).re) ≤ K-1
  height : ∀ i ∈ r, 8*(U+V)*((2:ℝ)^k)^4 ≤ K*‖z i‖
  spacing : ∀ i ∈ r, ∑ j ∈ r, gapWeight (z i) (z j) ≤ K^2

variable {k : ℕ} {w : ℕ → ℂ}

theorem Sample.low (h : Sample U V K k r z) (X : ℝ) (hx : 1 ≤ X) :
    ∑ i ∈ r, B U V X (z i)^2 ≤ K^2 :=
  sampling_from_count U V h.pos h.spacing (by linarith)

theorem scaled_trivial (U V : ℝ) {s : ℂ} (hs : 0 < s.re) (hx : 0 < X) :
    S U V X s ≤ 1/s.re := by
  refine (mul_le_mul_of_nonneg_left (dyadic_block_bound U V hx hs) (by positivity : 0 ≤ X^s.re)).trans ?_
  rw [← mul_div_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

theorem step_tail (hu : 0 < U) (hv : 0 < V) {s : ℂ} (hs : 0 < s.re) (hx : 0 < X) :
    S U V X s ≤ B U V X s + (2:ℝ)^(-s.re) * S U V (2*X) s := by
  have hi := (carry_integral_analytic hu hv hs).1
  have he := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hx.le))
    (hi.mono_set (Ioi_subset_Ioi (show 0 ≤ 2*X by positivity)))
  rw [intervalIntegral.integral_of_le (by linarith)] at he
  have eq : tail U V X s = block U V X s + tail U V (2*X) s := he.symm
  unfold S B
  rw [eq, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le, ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<2), neg_add_cancel, Real.rpow_zero,
    one_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

theorem square_step {a b c : ℝ} (hk : 1 ≤ K) (ha : 0 ≤ a)
    (h : K*a ≤ K*b+(K-1)*c) : K*a^2 ≤ K^2*b^2+(K-1)*c^2 := by
  have hp : 0 < K := by linarith
  apply le_of_mul_le_mul_left _ hp
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ K*a) h 2
  linarith only [hh, mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (K*b-c))]

theorem Sample.tail_sq (h : Sample U V K k r z) (hu : 0 < U) (hv : 0 < V) (hx : 1 ≤ X) :
    ∑ i ∈ r, S U V X (z i)^2 ≤ K^4 := by
  have hk := h.size
  refine contraction (f := fun t => ∑ i ∈ r, S U V t (z i)^2) h.size
    (M := ∑ i ∈ r, (1/(z i).re)^2) ?_ ?_ hx
  · intro t ht; apply Finset.sum_le_sum; intro i hi
    have ht' : 0 < t := by linarith
    exact pow_le_pow_left₀ (by unfold S; positivity) (scaled_trivial U V (h.pos i hi) ht') 2
  intro t ht
  have ht' : 0 < t := by linarith
  calc
    _ = ∑ i ∈ r, K * S U V t (z i)^2 := Finset.mul_sum ..
    _ ≤ ∑ i ∈ r, (K^2*B U V t (z i)^2 + (K-1)*S U V (2*t) (z i)^2) := by
      apply Finset.sum_le_sum; intro i hi
      apply square_step hk (by unfold S; positivity)
      refine (mul_le_mul_of_nonneg_left (step_tail hu hv (h.pos i hi) ht') (by linarith : 0 ≤ K)).trans ?_
      rw [mul_add, ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h.gap i hi) (by unfold S; positivity))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      apply add_le_add _ le_rfl
      exact (mul_le_mul_of_nonneg_left (h.low t ht) (sq_nonneg K)).trans (by apply le_of_eq; ring)

theorem Sample.block_sq (h : Sample U V K k r z) (hu : 0 < U) (hv : 0 < V) (hx : 1 ≤ X) :
    ∑ i ∈ r, B U V X (z i)^2 ≤ K^4 * X / ((2:ℝ)^k)^2 := by
  have hk := h.size
  have hk' : 0 < K := by linarith
  have hx' : 0 < X := by linarith
  rcases le_total (((2:ℝ)^k)^2) X with hX|hX
  · refine (h.low X hx).trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul (pow_le_pow_right₀ hk (by decide : 2 ≤ 4)) hX (by positivity) (by positivity)
  have hbound (i : ℕ) (hi : i ∈ r) : B U V X (z i) ≤ K*X / ((2:ℝ)^k)^4 := by
    have hp := h.pos i hi
    have hn : 0 < ‖z i‖ := norm_pos_iff.mpr (by intro e; rw [e] at hp; exact lt_irrefl _ hp)
    unfold B block
    refine (mul_le_mul_of_nonneg_left (dyadic_high_bound hu hv hp hx') (by positivity : 0 ≤ X^(z i).re)).trans ?_
    rw [Real.rpow_neg hx'.le]
    have hh := h.height i hi
    field_simp; linarith
  refine (Finset.sum_le_card_nsmul r _ ((K*X / ((2:ℝ)^k)^4)^2)
    (fun i hi => pow_le_pow_left₀ (by unfold B; positivity) (hbound i hi) 2)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.count (sq_nonneg _)).trans ?_
  field_simp; exact hX

def P (U V X : ℝ) (r : Finset ℕ) (z w : ℕ → ℂ) := ∑ i ∈ r, S U V X (z i)*S U V X (w i)

theorem cauchy_aux {f g : ℕ → ℝ} {a b d : ℝ} (hf : ∑ i ∈ r, f i ^ 2 ≤ a)
    (hg : ∑ i ∈ r, g i ^ 2 ≤ b) (hd : 0 ≤ d) (he : a*b = d^2) : ∑ i ∈ r, f i * g i ≤ d := by
  have h := (Finset.sum_mul_sq_le_sq_mul_sq r f g).trans
    (mul_le_mul hf hg (by positivity) (le_trans (by positivity) hf))
  nlinarith

theorem cross_estimate (h : Sample U V K k r z) (g : Sample U V K k r w)
    (hu : 0 < U) (hv : 0 < V) (hx : 1 ≤ X) :
    ∑ i ∈ r, B U V X (z i)*S U V X (w i) ≤ K^4 * √X / (2:ℝ)^k := by
  apply cauchy_aux (h.block_sq hu hv hx) (g.tail_sq hu hv hx) (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X)]; ring

theorem pair_step {s t : ℂ} (hu : 0 < U) (hv : 0 < V) (hs : 0 < s.re) (ht : 0 < t.re)
    (he : s.re + t.re = 1) (hx : 0 < X) :
    S U V X s*S U V X t ≤ B U V X s*S U V X t + B U V X t*S U V X s +
      (1/2)*(S U V (2*X) s*S U V (2*X) t) := by
  have h1 := step_tail hu hv hs hx
  have h2 := step_tail hu hv ht hx
  have h5 : (2:ℝ)^(-s.re) * (2:ℝ)^(-t.re) = 1/2 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← neg_add, he, Real.rpow_neg_one,one_div]
  by_cases hb : S U V X s ≤ B U V X s
  · have := mul_le_mul_of_nonneg_right hb (show 0 ≤ S U V X t by unfold S; positivity)
    exact this.trans ((le_add_of_nonneg_right (by unfold S B; positivity)).trans
      (le_add_of_nonneg_right (by unfold S; positivity)))
  have hm := mul_le_mul (sub_le_iff_le_add'.mpr h2) (sub_le_iff_le_add'.mpr h1)
    (sub_nonneg.mpr (not_le.mp hb).le) (by unfold S; positivity)
  rw [mul_mul_mul_comm ((2:ℝ)^(-t.re)), mul_comm ((2:ℝ)^(-t.re)), h5] at hm
  linarith only [hm, show 0 ≤ B U V X t * B U V X s by unfold B; positivity]

theorem pair_estimate (h : Sample U V K k r z) (g : Sample U V K k r w)
    (he : ∀ i ∈ r, (z i).re + (w i).re = 1)
    (hu : 0 < U) (hv : 0 < V) (hx : 1 ≤ X) :
    P U V X r z w / √X ≤ 8*K^4 / (2:ℝ)^k := by
  refine contraction (f := fun t => P U V t r z w / √t) (K := 4) (by norm_num)
    (M := K^4) ?_ ?_ hx
  · intro t ht
    have hl := cauchy_aux (h.tail_sq hu hv ht) (g.tail_sq hu hv ht)
      (show 0 ≤ K^4 by positivity) (by ring)
    have : 0 < t := by linarith
    exact (div_le_self (show 0 ≤ P U V t r z w by unfold P S; positivity) (Real.one_le_sqrt.mpr ht)).trans hl
  intro t ht
  have ht' : 0 < t := by linarith
  have hpair := Finset.sum_le_sum (s := r) (fun i hi => pair_step hu hv (h.pos i hi) (g.pos i hi)
    (he i hi) ht')
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hpair
  have hsum : P U V t r z w ≤ K^4 * √t / (2:ℝ)^k + K^4 * √t / (2:ℝ)^k +
      (1/2)*P U V (2*t) r z w := hpair.trans (add_le_add (add_le_add
        (cross_estimate h g hu hv ht) (cross_estimate g h hu hv ht)) le_rfl)
  have hnn : 0 ≤ P U V (2*t) r z w := by unfold P S; positivity
  have hrt : 2 * √(2*t) ≤ 3 * √t := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) (by positivity)
  have hpart : 2*(P U V (2*t) r z w / √t) ≤ 3*(P U V (2*t) r z w / √(2*t)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hrt hnn]
  refine le_trans ?_ (add_le_add le_rfl (show 2*(P U V (2*t) r z w / √t) ≤ (4-1)*(P U V (2*t) r z w / √(2*t)) by
    rw [show (4:ℝ)-1 = 3 by norm_num]; exact hpart))
  have hdiv := div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg t)
  rw [add_div,add_div, div_right_comm _ ((2:ℝ)^k), mul_div_cancel_right₀ _ (by positivity)] at hdiv
  simp only [div_eq_mul_inv] at hdiv ⊢
  linarith only [hdiv]

def bucket (U V X : ℝ) (r : Finset ℕ) (z w : ℕ → ℂ) : ℂ :=
  ∑ i ∈ r, H (D_X U V X) (z i) * starRingEnd ℂ (H (D_X U V X) (w i))

theorem bucket_bound (h : Sample U V K k r z) (g : Sample U V K k r w)
    (he : ∀ i ∈ r, (z i).re + (w i).re = 1)
    (hu : 0 < U) (hv : 0 < V) (hx : 1 ≤ X) :
    ‖bucket U V X r z w‖ ≤ 8*K^4 / (2:ℝ)^k := by
  have hx' : 0 < X := by linarith
  have h1 : X*‖bucket U V X r z w‖ ≤ P U V X r z w := by
    unfold bucket P
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hx'.le).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i hi
    rw [norm_mul, Complex.norm_conj, truncation_tail hu hv hx' (h.pos i hi) (h.zero i hi),
      truncation_tail hu hv hx' (g.pos i hi) (g.zero i hi), norm_neg, norm_neg, S, S,
      mul_mul_mul_comm, ← Real.rpow_add hx', he i hi, Real.rpow_one]
  have hh : √X ≤ X := Real.sqrt_le_iff.mpr ⟨hx'.le,by nlinarith⟩
  refine le_trans ?_ (pair_estimate h g he hu hv hx)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans h1

theorem bucket_dom (C : ℝ) : Summable (fun k : ℕ => 8*(C*((k:ℝ)+1))^4/(2:ℝ)^k) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 4
    (show ‖(1/2:ℝ)‖ < 1 by norm_num))
  refine (h.mul_left (16*C^4)).congr ?_
  intro k; simp only [Nat.cast_add, Nat.cast_one, pow_succ (1/2:ℝ),div_pow, one_pow]; ring

/-- Group the explicit formula into height buckets with multiplicities.
    The two lists can be off the critical line. No positivity of energy is used. -/
theorem carry_self_energy_tendsto_zero (hu : 0 < U) (hv : 0 < V)
    {r : ℕ → Finset ℕ} {z w : ℕ → ℕ → ℂ} {C : ℝ} {WQ : ℝ → ℝ}
    (h : ∀ k : ℕ, Sample U V (C*(k+1)) k (r k) (z k))
    (g : ∀ k : ℕ, Sample U V (C*(k+1)) k (r k) (w k))
    (he : ∀ k, ∀ i ∈ r k, (z k i).re + (w k i).re = 1)
    (formula : ∀ᶠ X in atTop, WQ X = (∑' k, bucket U V X (r k) (z k) (w k)).re / 2) :
    Tendsto WQ atTop (𝓝 0) := by
  have ht (k : ℕ) : Tendsto (fun X => bucket U V X (r k) (z k) (w k)) atTop (𝓝 0) := by
    have hh (i : ℕ) (hi : i ∈ r k) : Tendsto (fun X => H (D_X U V X) (z k i) *
        starRingEnd ℂ (H (D_X U V X) (w k i))) atTop (𝓝 0) := by
      have hz := carry_zero_tendsto hu hv ((h k).pos i hi) ((h k).zero i hi)
      have hw := carry_zero_tendsto hu hv ((g k).pos i hi) ((g k).zero i hi)
      simpa only [Function.comp_def, zero_mul] using hz.mul (Complex.continuous_conj.continuousAt.tendsto.comp hw)
    simpa only [bucket,Finset.sum_const_zero] using tendsto_finsetSum (r k) hh
  have hall : Tendsto (fun X => ∑' k, bucket U V X (r k) (z k) (w k)) atTop (𝓝 0) := by
    have H := tendsto_tsum_of_dominated_convergence (f := fun X k => bucket U V X (r k) (z k) (w k))
      (g := fun _ => (0:ℂ)) (bucket_dom C) ht (by
        filter_upwards [eventually_ge_atTop 1] with X hx k
        exact bucket_bound (h k) (g k) (he k) hu hv hx)
    simpa using H
  have hfinal : Tendsto (fun X => (∑' k, bucket U V X (r k) (z k) (w k)).re / 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re,zero_div] using
      (Complex.continuous_re.continuousAt.tendsto.comp hall).div_const (2:ℝ)
  exact hfinal.congr' (formula.mono fun X hX => hX.symm)
end Energy

/-- Weighted local different cancellation. Places are grouped by rational
    prime; take the finite set of primes containing ramification and all
    nonzero contacts. `a` is the scalar archimedean term, `r₂` the scalar
    squared-profile mass. The local contact rule is an input. -/
theorem ramified_descent_exact {P V : Type} (primes : Finset P) (places : P → Finset V)
    (n δ : V → ℝ) (c : P → ℝ) (localCost : P → V → ℝ) {e D a b r r₂ : ℝ}
    (he : e ≠ 0) (hn : ∀ p ∈ primes, ∑ v ∈ places p, n v = 1)
    (hd : D = ∑ p ∈ primes, ∑ v ∈ places p, n v * δ v)
    (hc : ∀ p ∈ primes, ∀ v ∈ places p, localCost p v = e*c p + e*δ v*r₂/2) :
    e*a + (e*b)*(e*r)/e + D*(e*r₂)/2 -
      (∑ p ∈ primes, ∑ v ∈ places p, n v * localCost p v) =
      e*(a + b*r - ∑ p ∈ primes, c p) := by
  have h (p : P) (hp : p ∈ primes) :
      ∑ v ∈ places p, n v * localCost p v = e*c p + (∑ v ∈ places p, n v * δ v)*(e*r₂/2) := by
    calc
      _ = ∑ v ∈ places p, (n v * (e*c p) + n v * δ v * (e*r₂/2)) := by
        apply Finset.sum_congr rfl; intro v hv; rw [hc p hp v hv]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hn p hp, one_mul]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hd]
  field_simp; ring

end Shtukas.Stage3e
