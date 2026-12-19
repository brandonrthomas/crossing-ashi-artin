module
public import Shtukas.Stage3aMinimalArtinHost

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-! Stage 3e: positive Laplace continuation and the damped harmonic test.
The transform uses Lebesgue measure on the positive ray. The density
reduction lets the Mathlib moment theorem handle all orders at once.
The pole statements are analytic implications, not Artin inputs. -/

noncomputable section
namespace Shtukas.Stage3e
open MeasureTheory Set Filter Topology
open scoped ENNReal

open ProbabilityTheory

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

def Lap (U : ℝ → ℝ) (z : ℂ) := ∫ x, (U x : ℂ) * Complex.exp (-z * x) ∂ray

def damp (U : ℝ → ℝ) (s : ℝ) (x : ℝ) := U x * Real.exp (-s * x)

def mass (U : ℝ → ℝ) := ray.withDensity (fun x => ENNReal.ofReal (U x))

theorem ray_pos : ∀ᵐ x ∂ray, 0 < x := ae_restrict_mem measurableSet_Ioi

section
variable {U : ℝ → ℝ} (hm : Measurable U) (hp : ∀ x ≥ 0, 0 ≤ U x)
include hm hp

theorem damp_iff {t : ℝ} : Integrable (damp U t) ray ↔
    t ∈ integrableExpSet Neg.neg (mass U) := by
  change _ ↔ Integrable (fun x => Real.exp (t * -x)) (mass U)
  unfold mass
  rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ray_pos] with x hx
  simp [damp, ENNReal.toReal_ofReal (hp x hx.le)]

theorem Lap_eq : Lap U = complexMGF Neg.neg (mass U) := by
  ext1 z
  unfold Lap complexMGF mass
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ray_pos] with x hx
  simp [ENNReal.toReal_ofReal (hp x hx.le), Complex.real_smul]

theorem inside {s t : ℝ} (hi : ∀ v > s, Integrable (damp U v) ray) (ht : s < t) :
    t ∈ interior (integrableExpSet Neg.neg (mass U)) :=
  mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset (lt_mem_nhds ht)
    fun v hv => (damp_iff hm hp).mp (hi v hv)

theorem Lap_analytic {s : ℝ} (hi : ∀ v > s, Integrable (damp U v) ray) {z : ℂ}
    (hz : s < z.re) : AnalyticAt ℂ (Lap U) z := by
  rw [Lap_eq hm hp]
  exact analyticAt_complexMGF (inside hm hp hi hz)

theorem laplace_moments {s t : ℝ} (hi : ∀ v > s, Integrable (damp U v) ray)
    (ht : s < t) (n : ℕ) : iteratedDeriv n (Lap U) t =
      ∫ x, ((-x : ℝ) : ℂ)^n * Complex.exp (t * ((-x : ℝ) : ℂ)) ∂mass U := by
  rw [Lap_eq hm hp]
  exact iteratedDeriv_complexMGF (inside hm hp hi ht) n

/-- A Taylor disk centered at `t` reaches left by `d`. The given right
    half-plane is one of actual absolute convergence, not of formal integrals. -/
theorem landau_nonneg_laplace {s t d r : ℝ} (hi : ∀ v > s, Integrable (damp U v) ray)
    (ht : s < t) (hd : 0 < d) (hr : d < r) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (Metric.ball (t : ℂ) r)) (he : F =ᶠ[𝓝 (t : ℂ)] Lap U) :
    Integrable (damp U (t-d)) ray := by
  let μ := mass U
  have hx : ∀ᵐ x ∂μ, 0 < x := ray_pos.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  let f (n : ℕ) (x : ℝ) := (d*x)^n / n.factorial * Real.exp (t * -x)
  have fn (n : ℕ) : 0 ≤ᵐ[μ] f n := by
    filter_upwards [hx] with x h
    change 0 ≤ f n x
    unfold f
    positivity
  have fi (n : ℕ) : Integrable (f n) μ := by
    apply ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet (inside hm hp hi ht) n).const_mul
      ((-d)^n / n.factorial)).congr
    exact ae_of_all _ fun x => by dsimp [f]; rw [← mul_div_right_comm, ← mul_assoc, ← mul_pow, neg_mul_neg]; ring
  have hz : (↑(t-d) : ℂ) ∈ Metric.ball (t : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hd]
    exact hr
  have hs : Summable fun n => ∫ x, f n x ∂μ := by
    apply Complex.summable_ofReal.mp
    refine (Complex.hasSum_taylorSeries_on_ball hf hz).summable.congr ?_
    intro n
    rw [he.iteratedDeriv_eq n, laplace_moments hm hp hi ht, ← integral_complex_ofReal]
    simp only [smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [f, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_exp, sub_sub_cancel_left]
      rw [← mul_assoc ((- (d : ℂ))^n), ← mul_pow, neg_mul_neg]
      ring
  apply (damp_iff hm hp).mpr -- use the density in the reverse direction
  change Integrable (fun x : ℝ => Real.exp ((t-d) * -x)) μ
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr ?_⟩
  have hsum (x : ℝ) : HasSum (fun n => f n x) (Real.exp ((t-d) * -x)) := by
    rw [show (t-d)* -x = d*x + t* -x by ring, Real.exp_add,  congrFun Real.exp_eq_exp_ℝ (d*x)]
    exact (NormedSpace.expSeries_div_hasSum_exp (d*x)).mul_right _
  calc
    _ = ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hx] with x h
      rw [← (hsum x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ (hsum x).summable]
      intro n; dsimp [f]; positivity
    _ = ∑' n, ENNReal.ofReal (∫ x, f n x ∂μ) := by
      rw [lintegral_tsum (fun n => (fi n).aemeasurable.ennreal_ofReal)]
      exact tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (fi n) (fn n)).symm
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (fn n)) hs]
      exact ENNReal.ofReal_lt_top
end

theorem damp_mono {U : ℝ → ℝ} (hm : Measurable U) {s t : ℝ} (hst : s ≤ t)
    (hi : Integrable (damp U s) ray) : Integrable (damp U t) ray := by
  refine hi.mono (by unfold damp; fun_prop) ?_
  filter_upwards [ray_pos] with x hx
  simp only [damp, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hst) hx.le)) (abs_nonneg _)

/-- Only germ agreement at one point to the right is needed. -/
theorem landau_abscissa_zero {U : ℝ → ℝ} (hm : Measurable U) (hp : ∀ x ≥ 0, 0 ≤ U x)
    {b : ℝ} (hb : 0 < b) (hi : Integrable (damp U b) ray)
    {F : ℂ → ℂ} (hf : ∀ t : ℝ, 0 < t → AnalyticAt ℂ F t)
    {c : ℝ} (hc : b < c) (he : F =ᶠ[𝓝 (c : ℂ)] Lap U) :
    ∀ t > 0, Integrable (damp U t) ray := by
  let S := {t : ℝ | 0 < t ∧ Integrable (damp U t) ray}
  let s := sInf S
  have sb : s ≤ b := csInf_le ⟨0, fun _ h => h.1.le⟩ (show b ∈ S from ⟨hb, hi⟩)
  have hs (t : ℝ) (ht : s < t) : Integrable (damp U t) ray := by
    obtain ⟨a,ha,hat⟩ := exists_lt_of_csInf_lt (s := S) ⟨b, hb, hi⟩ ht
    exact damp_mono hm hat.le ha.2
  suffices s ≤ 0 from fun t ht => hs t (this.trans_lt ht)
  by_contra! h
  obtain ⟨r,hr,hrF⟩ := Metric.eventually_nhds_iff.mp (hf s h).eventually_analyticAt
  obtain ⟨d,hd,hdr⟩ := exists_between (lt_min h (show 0 < r/4 by positivity))
  rw [lt_min_iff] at hdr
  let t := s + d
  have ht : s < t := by unfold t; linarith
  have hball : Metric.ball (t : ℂ) (3*d) ⊆ Metric.ball (s : ℂ) r := by
    apply Metric.ball_subset_ball'
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht)]
    unfold t; linarith
  let B := Metric.ball (t : ℂ) d
  let R := Complex.ofReal '' Ioi s
  have hbR : (t : ℂ) ∈ B := Metric.mem_ball_self hd
  have hbF : AnalyticOnNhd ℂ F (Metric.ball (t : ℂ) (3*d)) :=
    fun _ hz => hrF (hball hz)
  have han : AnalyticOnNhd ℂ F (R ∪ B) := by
    rintro z (⟨v,hv,rfl⟩|hz)
    · exact hf v (h.trans hv)
    · exact hbF _ (Metric.ball_subset_ball (by linarith : d ≤ 3*d) hz)
  have hal : AnalyticOnNhd ℂ (Lap U) (R ∪ B) := by
    rintro z (⟨v,hv,rfl⟩|hz)
    · exact Lap_analytic hm hp hs hv
    apply Lap_analytic hm hp hs
    have hl := (abs_lt.mp ((Complex.abs_re_le_norm (z - t)).trans_lt
      (show ‖z - t‖ < d by simpa [B, Metric.mem_ball, dist_eq_norm] using hz))).1
    simp only [Complex.sub_re, Complex.ofReal_re, t] at hl
    linarith
  have conn : IsPreconnected (R ∪ B) := IsPreconnected.union (t : ℂ) ⟨t,ht,rfl⟩ hbR
    (isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn)
    (convex_ball (t : ℂ) d).isPreconnected
  have hg : F =ᶠ[𝓝 (t : ℂ)] Lap U := by
    filter_upwards [Metric.ball_mem_nhds (t : ℂ) hd] with z hz
    exact han.eqOn_of_preconnected_of_eventuallyEq hal conn
      (Or.inl ⟨c,sb.trans_lt hc,rfl⟩) he (Or.inr hz)
  have hu := landau_nonneg_laplace hm hp hs ht (show 0 < 2*d by positivity)
    (by linarith : 2*d < 3*d) hbF.differentiableOn hg
  have hh : t-2*d ∈ S := ⟨by unfold t; linarith, hu⟩
  have : s ≤ t-2*d := csInf_le ⟨0, fun _ hh' => hh'.1.le⟩ hh
  unfold t at this; linarith

section Harmonic
open Real (exp log)

def harm (e u : ℝ) := exp (-e*u) / (1+u)
def G₀ (e : ℝ) := ∫ u, harm e u ∂ray
def weight (e v : ℝ) := exp (-v) * G₀ (2*e+v)
def dual (e v : ℝ) := exp (-v) / (e+v)

theorem harm_int {e : ℝ} (he : 0 < e) : Integrable (harm e) ray := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).mono' (by apply Measurable.aestronglyMeasurable; unfold harm; fun_prop) ?_
  filter_upwards [ray_pos] with x hx
  rw [harm, Real.norm_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by linarith)

theorem dual_int {e : ℝ} (he : 0 < e) : Integrable (dual e) ray := by
  refine ((integrableOn_exp_neg_Ioi 0).div_const e).mono' (by apply Measurable.aestronglyMeasurable; unfold dual; fun_prop) ?_
  filter_upwards [ray_pos] with x hx
  rw [dual, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) he (by linarith)

theorem ray_pair : ∀ᵐ z ∂ray.prod ray, 0 < z.1 ∧ 0 < z.2 := by
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [ray_pos] with x hx
  filter_upwards [ray_pos] with y hy
  exact ⟨hx,hy⟩

theorem cross_int {f g : ℝ → ℝ} (hf : Integrable f ray) (hg : Integrable g ray) :
    Integrable (Function.uncurry fun u v => f u * (g v * exp (-u*v))) (ray.prod ray) := by
  refine (hf.mul_prod hg).mono ?_ ?_
  · simpa only [Function.uncurry_def, ← mul_assoc] using
      (hf.mul_prod hg).aestronglyMeasurable.fun_mul
        (show AEStronglyMeasurable (fun z : ℝ × ℝ => exp (-z.1*z.2)) (ray.prod ray) by fun_prop)
  filter_upwards [ray_pair] with z hz
  simp only [Function.uncurry_def, ← mul_assoc,
    norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1.le) hz.2.le))

theorem cross_swap {f g : ℝ → ℝ} (hf : Integrable f ray) (hg : Integrable g ray) :
    (∫ u, f u * (∫ v, g v * exp (-u*v) ∂ray) ∂ray) =
     ∫ v, g v * (∫ u, f u * exp (-v*u) ∂ray) ∂ray := by
  simp only [← integral_const_mul]
  rw [integral_integral_swap (cross_int hf hg)]
  exact integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun u => by
    dsimp; rw [show -u*v = -v*u by ring]; ring))

theorem ray_exp {t : ℝ} (ht : 0 < t) : (∫ x, exp (-t*x) ∂ray) = 1/t := by
  rw [ray, integral_exp_mul_Ioi (neg_neg_of_pos ht)]; simp

theorem dual_G {e : ℝ} (he : 0 < e) : G₀ e = ∫ v, dual e v ∂ray := by
  have eval (a b : ℝ) (h : 0 < a+b) : (∫ x, exp (-a*x) * exp (-b*x) ∂ray) = 1/(a+b) := by
    simp_rw [← Real.exp_add, ← add_mul, ← neg_add]
    exact ray_exp h
  refine Eq.trans ?_ ((cross_swap (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0)
    (integrableOn_exp_mul_Ioi (by norm_num : -(1:ℝ) < 0) 0)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ray_pos] with x hx
    rw [eval 1 x (by positivity), harm, ← mul_div_assoc, mul_one]
  · apply integral_congr_ae
    filter_upwards [ray_pos] with x hx
    rw [eval e x (by positivity), dual, neg_one_mul, ← mul_div_assoc, mul_one]

theorem harmonic_kernel_laplace {e x : ℝ} (he : 0 < e) (hx : 0 ≤ x) :
    (∫ u, harm e (u+x) * harm e u ∂ray) = ∫ v, weight e v * exp (-(e+v)*x) ∂ray := by
  let g (v : ℝ) := exp (-e*x) * exp (-(1+x)*v)
  have hg : Integrable g ray := (integrableOn_exp_mul_Ioi (by linarith : -(1+x)<0) 0).const_mul _
  refine Eq.trans ?_ ((cross_swap (harm_int (show 0 < 2*e by positivity)) hg).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ray_pos] with u hu
    simp only [g, mul_assoc]
    rw [integral_const_mul]
    simp only [← Real.exp_add, ← add_mul, ← neg_add]
    rw [ray_exp (by positivity)]
    unfold harm
    rw [div_mul_div_comm, ← Real.exp_add, mul_one_div, div_mul_div_comm, ← Real.exp_add]
    ring_nf
  · apply integral_congr_ae
    filter_upwards [ray_pos] with v hv
    have ee : (∫ u, harm (2*e) u * exp (-v*u) ∂ray) = G₀ (2*e+v) := by
      unfold G₀ harm
      simp_rw [div_mul_eq_mul_div, ← Real.exp_add, ← add_mul, ← neg_add]
    unfold g; rw [ee, weight, mul_right_comm _ (G₀ _), ← Real.exp_add, ← Real.exp_add]
    ring_nf

theorem weight_nonneg (e : ℝ) : 0 ≤ᵐ[ray] weight e := by
  apply ae_of_all
  intro v
  change 0 ≤ exp (-v) * G₀ _
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [ray_pos] with x hx
  change 0 ≤ harm _ x
  unfold harm; positivity

theorem weight_int {e : ℝ} (he : 0 < e) : Integrable (weight e) ray := by
  refine (cross_int (integrableOn_exp_neg_Ioi 0)
    (harm_int (show 0 < 2*e by positivity))).integral_prod_left.congr ?_
  apply ae_of_all; intro v
  simp only [Function.uncurry_apply_pair, weight, G₀, harm, integral_const_mul,
    div_mul_eq_mul_div, ← Real.exp_add, ← add_mul, ← neg_add]

theorem weight_bound {e : ℝ} (he : 0 < e) :
    (∫ v, weight e v ∂ray) = (∫ u, exp (-(2*e)*u) / (1+u)^2 ∂ray) ∧
    (∫ v, weight e v ∂ray) ≤ 1 := by
  have heq := (harmonic_kernel_laplace he le_rfl).symm
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero, harm, div_mul_div_comm,
    ← Real.exp_add, ← two_mul, ← mul_assoc, mul_neg] at heq
  simp only [← sq] at heq
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun y : ℝ => - (1+y)⁻¹) (1/(1+x)^2) x := by
    have h := (((hasDerivAt_id' x).const_add 1).inv (by change (0:ℝ) < x at hx; positivity)).neg
    simpa [Pi.neg_def, Pi.inv_def, neg_div] using h
  have ht : Tendsto (fun y : ℝ => -(1+y)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).neg (α := ℝ)
  have hc : ContinuousWithinAt (fun y : ℝ => -(1+y)⁻¹) (Ici 0) 0 := by fun_prop (disch := norm_num)
  have hp (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : 0 ≤ 1/(1+x)^2 := by positivity
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd hp ht
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp ht
  refine ⟨heq, heq.le.trans ?_⟩
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) (by simpa using hh.le)
  · filter_upwards with x; dsimp; positivity
  · filter_upwards [ray_pos] with x hx
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (sq_nonneg _)

/-- Symmetrize in the dual Laplace variables. The denominator `2e+v+u`
    is exactly the sum of the other two denominators. -/
theorem half_square_pair {e : ℝ} (he : 0 < e) :
    Integrable (fun v => weight e v / (e+v)) ray ∧
    (∫ v, weight e v / (e+v) ∂ray) = G₀ e ^ 2 / 2 := by
  let f (z : ℝ × ℝ) := dual e z.1 * dual (2*e+z.1) z.2
  have hi : Integrable f (ray.prod ray) := by
    refine ((dual_int he).mul_prod (dual_int he)).mono' (by
      apply Measurable.aestronglyMeasurable; unfold f dual; fun_prop) ?_
    filter_upwards [ray_pair] with z hz
    obtain ⟨ha,hb⟩ := hz
    unfold f dual
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr; linarith
  have eq : (fun v => weight e v / (e+v)) =ᵐ[ray] fun v => ∫ u, f (v,u) ∂ray := by
    filter_upwards [ray_pos] with v hv
    dsimp [f, weight]
    rw [dual_G (show 0 < 2*e+v by positivity), integral_const_mul]
    unfold dual; ring
  refine ⟨hi.integral_prod_left.congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, ← integral_prod _ hi, dual_G he, sq,
    ← integral_prod_mul (μ := ray) (ν := ray)]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_two, ← integral_prod_swap f]
  conv_lhs => rhs; rw [integral_prod_swap f]
  rw [← integral_add (show Integrable (fun z : ℝ × ℝ => f z.swap) (ray.prod ray) from hi.swap) hi]
  apply integral_congr_ae
  filter_upwards [ray_pair] with z hz
  obtain ⟨ha,hb⟩ := hz
  dsimp [f,dual]
  rw [show 2*e+z.2+z.1 = 2*e+z.1+z.2 by ring]
  field_simp; ring

theorem half_square_identity {e : ℝ} (he : 0 < e) :
    (∫ v, weight e v / (e+v) ∂ray) = G₀ e ^ 2 / 2 := (half_square_pair he).2

theorem B_log_bound {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) : |G₀ e - log (1/e)| ≤ 2 := by
  let f (v : ℝ) := 1/(e+v)
  have hi : IntegrableOn (dual e) (Ioi 0) := dual_int he
  have hj := hi.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
  have h0 : (0:ℝ) ≤ 1 := zero_le_one
  have ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have fi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg he hx.1))
  have lo := intervalIntegral.integral_mono_on h0 (fi.sub (intervalIntegrable_const (c := (1:ℝ)))) ii
    (fun v hvv => by
      change 1/(e+v) - 1 ≤ exp (-v)/(e+v)
      have hv : 0 ≤ v := hvv.1
      field_simp; linarith [Real.add_one_le_exp (-v)])
  have up := intervalIntegral.integral_mono_on h0 ii fi (fun v hv =>
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1))
      (add_nonneg he.le hv.1))
  rw [intervalIntegral.integral_sub fi intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul] at lo
  have val : (∫ v in (0:ℝ)..1, f v) = log (e+1) + log (1/e) := by
    rw [show f = fun v => (fun t => 1/t) (e+v) from rfl,
      intervalIntegral.integral_comp_add_left (fun t => 1/t) e, add_zero,
      integral_one_div, Real.log_div (by positivity) he.ne', one_div, Real.log_inv, sub_eq_add_neg]
    rw [uIcc_of_le (by linarith)]
    exact fun h => he.not_ge h.1
  have lower : 0 ≤ ∫ v in Ioi 1, dual e v := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx; have := h0.trans (le_of_lt hx); unfold dual; positivity
  have upper : (∫ v in Ioi 1, dual e v) ≤ 1 := by
    refine (integral_mono_ae hj (integrableOn_exp_neg_Ioi 1) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with x hx
      exact div_le_self (by positivity) (by change 1 < x at hx; linarith)
    rw [integral_exp_neg_Ioi]; exact Real.exp_le_one_iff.mpr (by norm_num)
  rw [dual_G he, ray, ← intervalIntegral.integral_interval_add_Ioi hi hj, abs_le]
  constructor <;> linarith [Real.log_nonneg (show 1 ≤ e+1 by linarith),
    Real.log_le_sub_one_of_pos (show 0 < e+1 by positivity)]

def J (e : ℝ) (Q : ℂ → ℂ) (γ : ℝ) :=
  ∫ v, (weight e v : ℂ) * Q (↑(e+v) + γ * Complex.I) ∂ray

theorem residue_extraction {e γ M : ℝ} (he : 0 < e) {Q : ℂ → ℂ} {a : ℂ}
    (hm : Measurable fun r : ℝ => Q (r + γ * Complex.I)) (hM : 0 ≤ M)
    (hr : ∀ r : ℝ, 0 < r → ‖Q (r + γ * Complex.I) - a / r‖ ≤ M) :
    ‖J e Q γ - (↑(G₀ e ^ 2 / 2 : ℝ) : ℂ) * a‖ ≤ M := by
  let f (v : ℝ) := (weight e v : ℂ) * Q (↑(e+v) + γ * Complex.I)
  let p (v : ℝ) := (↑(weight e v / (e+v)) : ℂ) * a
  have ip : Integrable p ray := ((half_square_pair he).1.ofReal).mul_const a
  have b : ∀ᵐ v ∂ray, ‖f v - p v‖ ≤ weight e v * M := by
    filter_upwards [ray_pos, weight_nonneg e] with v hv hw
    change 0 ≤ weight e v at hw
    unfold f p
    rw [Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hr _ (by positivity)) hw
  have im := (weight_int he).mul_const M
  have ir : Integrable (fun v => f v - p v) ray := by
    apply im.mono' _ b
    have iq := (hm.comp (measurable_const.add measurable_id : Measurable (fun v => e+v)))
    exact (((weight_int he).ofReal (𝕜 := ℂ)).aestronglyMeasurable.fun_mul
      iq.aestronglyMeasurable).fun_sub ip.aestronglyMeasurable
  have iF : Integrable f ray := (ir.add ip).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  have h := norm_integral_le_of_norm_le im b
  rw [integral_sub iF ip] at h
  have ep : (∫ v, p v ∂ray) = (↑(G₀ e ^ 2 / 2 : ℝ) : ℂ) * a := by
    unfold p; rw [integral_mul_const, integral_complex_ofReal, half_square_identity he]
  rw [ep, integral_mul_const] at h
  exact h.trans (mul_le_of_le_one_left hM (weight_bound he).2)

theorem damped_harmonic_pole_exclusion {γ M C w m : ℝ} {Q : ℂ → ℂ}
    (hm : Measurable fun r : ℝ => Q (r + γ * Complex.I)) (hM : 0 ≤ M) (hw : 0 < w)
    (hr : ∀ r : ℝ, 0 < r → ‖Q (r + γ * Complex.I) - (↑(-w*m) : ℂ) / r‖ ≤ M)
    (hu : ∀ᶠ e in 𝓝[>] (0:ℝ), (J e Q γ).re ≤ C * G₀ e) : 0 ≤ m := by
  by_contra! hn
  have ha : 0 < -w*m := mul_pos_of_neg_of_neg (by linarith) hn
  have ht : Tendsto (fun e : ℝ => log (1/e)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, h, he, he', hl, hl'⟩ := (hu.and (hpos.and ((eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and ((ht.eventually (eventually_gt_atTop 3)).and
      (ht.eventually (eventually_gt_atTop (2*(C+M)/(-w*m)+2))))))).exists
  have hb := (abs_le.mp (B_log_bound he he')).1
  have h1 : 1 < G₀ e := by linarith
  have h2 := (div_lt_iff₀ ha).mp (show 2*(C+M)/(-w*m) < G₀ e by linarith)
  have h3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (residue_extraction he hm hM hr))).1
  simp only [Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < G₀ e by linarith)]
end Harmonic

/-- Divided difference defines both removable values without a branch. -/
def window (β : ℝ) := dslope (fun t : ℂ => 1 - Complex.exp (-t*β)) 0
def W (β : ℝ) (z : ℂ) := window β (1/2 + z) * window β (1/2 - z)

theorem window_formula (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    window β z = (1 - Complex.exp (-z*β))/z := by
  simp [window, dslope_of_ne _ hz, slope_def_field]

theorem window_zero (β : ℝ) : window β 0 = β := by
  rw [window, dslope_same]
  simp

theorem W_entire (β : ℝ) : Differentiable ℂ (W β) := by
  have h : Differentiable ℂ (window β) := fun z =>
    ((show AnalyticAt ℂ (fun t : ℂ => 1 - Complex.exp (-t*β)) z by fun_prop).dslope 0).differentiableAt
  unfold W; fun_prop

theorem window_ne {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : 0 < z.re) : window β z ≠ 0 := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [window_formula β hn]
  refine div_ne_zero (sub_ne_zero.mpr ?_) hn
  intro h
  have : ‖Complex.exp (-z*β)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re, Complex.neg_re]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hz) hb
  rw [← h, norm_one] at this; exact lt_irrefl _ this

theorem W_ne_zero_strip {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : |z.re| < 1/2) : W β z ≠ 0 := by
  apply mul_ne_zero <;> apply window_ne hb <;> norm_num <;> linarith [(abs_lt.mp hz).1,(abs_lt.mp hz).2]

theorem W_imag_pos {β : ℝ} (hb : 0 < β) (γ : ℝ) : 0 < (W β (γ*Complex.I)).re := by
  have hp : 0 < ((1/2 : ℂ) + γ * Complex.I).re := by norm_num
  have hn : ((1/2 : ℂ) + γ * Complex.I) ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl _ hp
  have hm : ((1/2 : ℂ) - γ * Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h : window β (1/2 - γ*Complex.I) = starRingEnd ℂ (window β (1/2 + γ*Complex.I)) := by
    rw [window_formula β hm, window_formula β hn]
    simp [← Complex.exp_conj, sub_eq_add_neg, map_ofNat]
  rw [W, h, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_pos.mpr (window_ne hb hp)

theorem abs_laplace {U q : ℝ → ℝ} (hm : Measurable q) {C : ℝ}
    (hq : ∀ x ≥ 0, |q x| ≤ C * (1+x) + U x)
    (hi : ∀ v > 0, Integrable (damp U v) ray) {v : ℝ} (hv : 0 < v) :
    Integrable (damp q v) ray := by
  have ht : v ∈ interior (integrableExpSet Neg.neg ray) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (lt_mem_nhds hv)
    intro t h
    change Integrable (fun x => Real.exp (t * -x)) ray
    simpa [ray, IntegrableOn] using integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0
  have hh := (integrable_of_mem_integrableExpSet (interior_subset ht)).sub
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1)
  refine ((hh.const_mul C).add (hi v hv)).mono' (by unfold damp; fun_prop) ?_
  filter_upwards [ray_pos] with x hx
  simp only [Pi.add_apply, Pi.sub_apply,damp, norm_mul, Real.norm_eq_abs, Real.abs_exp, pow_one, neg_mul, mul_neg]
  linarith [mul_le_mul_of_nonneg_right (hq x hx.le) (Real.exp_pos (-(v*x))).le]

theorem Lap_int {q : ℝ → ℝ} (hm : Measurable q) {z : ℂ} (hi : Integrable (damp q z.re) ray) :
    Integrable (fun x : ℝ => (q x : ℂ) * Complex.exp (-z*x)) ray := by
  apply hi.mono (by fun_prop)
  filter_upwards with x
  simp [damp, Complex.norm_exp]

theorem signed_analytic {q : ℝ → ℝ} (hm : Measurable q)
    (hi : ∀ v > 0, Integrable (damp q v) ray) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (Lap q) z := by
  let a (x : ℝ) := |q x|
  let b (x : ℝ) := q x + a x
  have ha : Measurable a := hm.abs
  have hb : Measurable b := hm.add ha
  have ia (v : ℝ) (hv : 0 < v) : Integrable (damp a v) ray := by
    exact (hi v hv).abs.congr (ae_of_all _ fun x => by simp [damp,a,abs_mul])
  have ib (v : ℝ) (hv : 0 < v) : Integrable (damp b v) ray := by
    exact ((hi v hv).add (ia v hv)).congr (ae_of_all _ fun x => by simp [damp,b,add_mul])
  have he : Lap q =ᶠ[𝓝 z] fun w => Lap b w - Lap a w := by
    filter_upwards [Complex.continuous_re.continuousAt (lt_mem_nhds hz)] with w hw
    unfold Lap
    rw [← integral_sub (Lap_int hb (ib _ hw)) (Lap_int ha (ia _ hw))]
    simp [b,add_mul]
  have bp (x : ℝ) (_ : 0 ≤ x) : 0 ≤ b x := by dsimp [b,a]; linarith [neg_le_abs (q x)]
  exact ((Lap_analytic hb bp ib hz).sub (Lap_analytic ha (fun _ _ => abs_nonneg _) ia hz)).congr he.symm

variable {ι : Type} [Fintype ι]
def Qsum (χ : ι → ℂ) (q : ι → ℝ → ℝ) (z : ℂ) := ∑ i, χ i * Lap (q i) z

theorem Q_holomorphic (χ : ι → ℂ) {q : ι → ℝ → ℝ} (hm : ∀ i, Measurable (q i))
    (hi : ∀ i, ∀ v > 0, Integrable (damp (q i) v) ray) :
    DifferentiableOn ℂ (Qsum χ q) {z | 0 < z.re} := by
  intro z hz
  exact (Finset.analyticAt_fun_sum Finset.univ (f := fun i w => χ i * Lap (q i) w)
    fun i _ => analyticAt_const.mul (signed_analytic (hm i) (hi i) hz)).differentiableAt.differentiableWithinAt

/-- The continuation is only required to match on punctured germs;
    `A` absorbs regular corrections, including finite Euler factors. -/
theorem open_strip_pole_free_of_abs_laplace {χ : ι → ℂ} {q : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (q i)) (hi : ∀ i, ∀ v > 0, Integrable (damp (q i) v) ray)
    {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1/2)
    {A D : ℂ → ℂ} (ha : AnalyticAt ℂ A z)
    (he : D =ᶠ[𝓝[≠] z] fun w => (Qsum χ q w + A w) / W β w) : 0 ≤ meromorphicOrderAt D z := by
  have hq := (Q_holomorphic χ hm hi).analyticAt (Complex.continuous_re.continuousAt (lt_mem_nhds hz))
  rw [meromorphicOrderAt_congr he]
  exact ((hq.add ha).div ((W_entire β).analyticAt _) (W_ne_zero_strip hb
    (by rwa [abs_of_pos hz]))).meromorphicOrderAt_nonneg

theorem eta_series_pos {t : ℝ} (ht : 0 < t) : ∃ L : ℝ, 0 < L ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1:ℝ)^n * ((n:ℝ)+1)^(-t)) atTop (𝓝 L) := by
  let f (n : ℕ) := ((n:ℝ)+1)^(-t)
  have hm : Antitone f := fun _ _ h => Real.rpow_le_rpow_of_nonpos (by positivity)
    (by gcongr) (by linarith)
  have ht' : Tendsto f atTop (𝓝 0) := (tendsto_rpow_neg_atTop ht).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨L,hL⟩ := hm.tendsto_alternating_series_of_tendsto_zero ht'
  refine ⟨L,lt_of_lt_of_le ?_ (hm.alternating_series_le_tendsto hL 1),hL⟩
  have h : f 1 < f 0 := Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
  norm_num [Finset.sum_range_succ]; linarith

theorem W_half (β : ℝ) : W β (1/2) = β*(1 - Complex.exp (-β)) ∧ W β (-1/2) = W β (1/2) := by
  have h : (1:ℂ)/2 + 1/2 = 1 := by ring
  rw [W,W,h,sub_self,window_zero,window_formula _ one_ne_zero,neg_div,add_neg_cancel,
    sub_neg_eq_add,h,window_zero,window_formula _ one_ne_zero]
  simp [mul_comm]

def centered (q : ℝ → ℝ) (b x : ℝ) := q x - b*Real.exp (-x/2)

theorem centered_int {U q : ℝ → ℝ} (hm : Measurable q) {C : ℝ}
    (hq : ∀ x ≥ 0, |q x| ≤ C * (1+x) + U x)
    (hi : ∀ v > 0, Integrable (damp U v) ray) (b : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (damp (centered q b) v) ray := by
  apply abs_laplace (C := C+|b|) (by unfold centered; fun_prop) _ hi hv
  intro x hx
  refine (abs_sub _ _).trans ((add_le_add (hq _ hx) (show |b*Real.exp (-x/2)| ≤ |b| from ?_)).trans ?_)
  · rw [abs_mul,Real.abs_exp]
    exact mul_le_of_le_one_right (abs_nonneg b) (Real.exp_le_one_iff.mpr (by linarith))
  · nlinarith [abs_nonneg b]

/-- Match a single Euler germ and propagate it throughout the half-plane.
    `A` is allowed to have a pole at 1/2, but not at the target. -/
theorem continuation_pole_free {χ : ι → ℂ} {q : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (q i)) (hi : ∀ i, ∀ v > 0, Integrable (damp (q i) v) ray)
    {β : ℝ} (hb : 0 < β) {A D : ℂ → ℂ}
    (hD : MeromorphicOn D {w | 0 < w.re}) (hA : MeromorphicOn A {w | 0 < w.re})
    {p : ℂ} (hp : 0 < p.re)
    (he : D =ᶠ[𝓝[≠] p] fun w => (Qsum χ q w + A w) / W β w)
    {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1/2) (ha : AnalyticAt ℂ A z) :
    0 ≤ meromorphicOrderAt D z := by
  have hq := (Q_holomorphic χ hm hi).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hw : MeromorphicOn (W β) {w | 0 < w.re} := fun w _ => ((W_entire β).analyticAt w).meromorphicAt
  have hd := hD.sub ((hq.meromorphicOn.fun_add hA).fun_div hw)
  refine open_strip_pole_free_of_abs_laplace (χ := χ) hm hi hb hz hz' ha ?_
  have h0 := hd.meromorphicOrderAt_eq_top_of_isPreconnected (convex_halfSpace_re_gt 0).isPreconnected
    (show p ∈ {w : ℂ | 0 < w.re} from hp) (show z ∈ {w : ℂ | 0 < w.re} from hz)
    (meromorphicOrderAt_eq_top_iff.mpr (he.mono fun _ h => sub_eq_zero.mpr h))
  exact (meromorphicOrderAt_eq_top_iff.mp h0).mono fun _ h => sub_eq_zero.mp h

/-- `bad` is the open-strip divisor, with the dual included if needed. -/
theorem reflected_location {bad : ℂ → Prop}
    (hr : ∀ z, bad z → bad (-z))
    (h : ∀ z : ℂ, 0 < z.re → z.re < 1/2 → ¬ bad z)
    {z : ℂ} (hz : |z.re| < 1/2) (hb : bad z) : z.re = 0 := by
  rcases lt_trichotomy z.re 0 with hl|hl|hl
  · exact False.elim (h (-z) (by simp [hl]) (by simp; linarith [(abs_lt.mp hz).1]) (hr _ hb))
  · exact hl
  exact False.elim (h _ hl (abs_lt.mp hz).2 hb)

/-- Fubini on the centered profile, with one exponential majorant. -/
theorem J_of_Lap {q : ℝ → ℝ} (hm : Measurable q) {e : ℝ} (he : 0 < e)
    (hi : Integrable (damp q e) ray) (γ : ℝ) :
    J e (Lap q) γ = ∫ x : ℝ, ((∫ u, harm e (u+x)*harm e u ∂ray : ℝ) : ℂ) *
      ((q x : ℂ) * Complex.exp (-(γ*Complex.I)*x)) ∂ray := by
  let f (v x : ℝ) := (weight e v : ℂ)*((q x : ℂ)*Complex.exp (-(↑(e+v)+γ*Complex.I)*x))
  have hf : Integrable (Function.uncurry f) (ray.prod ray) := by
    apply ((weight_int he).mul_prod hi).mono
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (weight e z.1 : ℂ)) (ray.prod ray) :=
        ((weight_int he).ofReal (𝕜 := ℂ)).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst ..)
      apply h1.fun_mul
      apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [ray_pair] with z hz
    simp only [Function.uncurry_def, f, norm_mul, Complex.norm_real, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, mul_zero,zero_mul,sub_zero, add_zero, damp,
      Real.norm_eq_abs, Real.abs_exp]
    gcongr <;> linarith [hz.1,hz.2]
  unfold J Lap
  simp only [← integral_const_mul]
  rw [integral_integral_swap hf]
  apply integral_congr_ae
  filter_upwards [ray_pos] with x hx
  rw [harmonic_kernel_laplace he hx.le, ← integral_complex_ofReal, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  unfold f
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,neg_add,add_mul,Complex.exp_add]
  ring

/-- The two terms of (7), with `scale = E/(2d)`. The regular term
    is not dropped: its contribution to the upper bound is absorbed
    using the weight estimate. -/
theorem phase_average_order {γ M M₀ C N scale β m : ℝ} {Q Q₀ : ℂ → ℂ}
    (hm : Measurable fun r : ℝ => Q (r + γ * Complex.I))
    (hm₀ : Measurable fun r : ℝ => Q₀ r)
    (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hb : 0 < β) (hC : 0 ≤ C) (hN : 0 ≤ N) (hs : 0 < scale)
    (hr : ∀ r : ℝ, 0 < r → ‖Q (r + γ * Complex.I) - (↑(-(W β (γ*Complex.I)).re*m) : ℂ) / r‖ ≤ M)
    (hr₀ : ∀ r : ℝ, 0 < r → ‖Q₀ r‖ ≤ M₀)
    (hu : ∀ᶠ e in 𝓝[>] (0:ℝ), N*(J e Q₀ 0).re + scale*(J e Q γ).re ≤ C*(1+G₀ e)) :
    0 ≤ m := by
  refine damped_harmonic_pole_exclusion (C := (2*C + N*M₀)/scale) hm hM (W_imag_pos hb γ) hr ?_
  have ht : Tendsto (fun e : ℝ => Real.log (1/e)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [hu,hpos,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)), ht.eventually (eventually_ge_atTop 3)] with e h he he' hl
  have h1 : 1 ≤ G₀ e := by linarith [(abs_le.mp (B_log_bound he he')).1]
  have hreg : ‖J e Q₀ 0‖ ≤ M₀ := by
    simpa using residue_extraction (γ := 0) (a := 0) (Q := Q₀) he (by simpa using hm₀) hM₀
      (by simpa using hr₀)
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans hreg)).1
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  linarith only [h, mul_le_mul_of_nonneg_left hlow hN, mul_le_mul_of_nonneg_left h1 hC,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hN hM₀)]
end Shtukas.Stage3e
