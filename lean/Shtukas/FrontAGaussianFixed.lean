module

public import Shtukas.FrontAMetricCN

@[expose] public section

/-! Probability bridge for the one-row power argument. A two-copy normalized
    convolution fixed point is already Gaussian; no independence of three flags
    is invoked. Taylor input as in P/M81645:29–50. -/

open Shtukas.AlpogeCore.Stage3 MeasureTheory ProbabilityTheory Filter Topology Complex Asymptotics Set
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA

theorem exp_second_order (v : ℝ) :
    (fun t : ℝ => cexp (-(v * t ^ 2 / 2)) - (1 - v * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have hlin : (fun x : ℂ => cexp x - (1 + x)) =o[𝓝 0] fun x => x := by
    simpa [sub_sub] using (Complex.hasDerivAt_exp 0).isLittleO
  have hlim : Tendsto (fun t : ℝ => -((v : ℂ) * t ^ 2 / 2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hO : (fun t : ℝ => -((v : ℂ) * t ^ 2 / 2)) =O[𝓝 0] fun t => t ^ 2 :=
    IsBigO.of_bound |v| (Eventually.of_forall fun t => by
      simp only [norm_neg, norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      have : 0 ≤ |v| * |t| ^ 2 := by positivity
      linarith)
  exact (hlin.comp_tendsto hlim).trans_isBigO hO

theorem charFun_centered_expansion (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) :
    (fun t : ℝ => charFun ν t - cexp (-((∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2))) =o[𝓝 0] fun t => t ^ 2 := by
  have hT (t : ℝ) : taylorWithinEval (charFun ν) 2 Set.univ 0 t = 1 - (∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2 := by
    have := taylorWithinEval_charFun_two_zero (P := ν) (X := id) aemeasurable_id (by simpa using h2) t
    simpa [h0] using this
  have htay : (fun t : ℝ => charFun ν t - (1 - (∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
    simpa only [hT, sub_zero] using taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (n := 2) h2)
  exact (htay.sub (exp_second_order (∫ x, x ^ 2 ∂ν))).congr_left fun t => by ring

/-- Squaring along the dyadic scale determines the characteristic function from
    its second-order jet. -/
theorem char_fixed_point {φ : ℝ → ℂ} (hφ : ∀ t, ‖φ t‖ ≤ 1) {v : ℝ} (hv : 0 ≤ v) {c : ℝ}
    (hc : 0 < c) (hcs : c^2 = 1/2) (hrecur : ∀ t, φ t = φ (c*t)^2)
    (ho : (fun t : ℝ => φ t - cexp (-(v * t ^ 2 / 2))) =o[𝓝 0] fun t => t ^ 2) :
    ∀ t : ℝ, φ t = cexp (-(v * t ^ 2 / 2)) := by
  let g : ℝ → ℂ := fun t => cexp (-(v * t^2/2))
  have hg (t : ℝ) : ‖g t‖ ≤ 1 := by
    rw [show g t = ((-(v*t^2/2) : ℝ) : ℂ).exp by push_cast; rfl, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hg' (t : ℝ) : g t = g (c*t)^2 := by
    simp only [g,pow_two,← Complex.exp_add]
    congr 1
    have hh : (c:ℂ)^2 = 1/2 := by simpa using congrArg Complex.ofReal hcs
    push_cast
    calc _ = (2:ℂ) * (-((v:ℂ)*(c:ℂ)^2*(t:ℂ)^2/2)) := by rw [hh]; ring
      _ = _ := by ring
  have step (t : ℝ) : ‖φ t - g t‖ ≤ 2 * ‖φ (c*t) - g (c*t)‖ := by
    rw [hrecur t, hg' t, sq_sub_sq, norm_mul, mul_comm]
    have hh : ‖φ (c*t) + g (c*t)‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [hφ (c*t), hg (c*t)])
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg (φ (c*t) - g (c*t)))).trans_eq (mul_comm _ _)
  have iterate (n : ℕ) (t : ℝ) : ‖φ t - g t‖ ≤ (2:ℝ)^n * ‖φ (c^n*t) - g (c^n*t)‖ := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      refine (step t).trans ((mul_le_mul_of_nonneg_left (ih (c*t)) (by norm_num)).trans ?_)
      rw [pow_succ c n, pow_succ (2:ℝ) n, mul_assoc (c^n) c t]
      linarith
  intro t
  have h0 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := c)
    (show |c| < 1 by rw [abs_of_pos hc]; nlinarith)).mul_const t
  have hlim : Tendsto (fun n : ℕ => c^n*t) atTop (𝓝 0) := by simpa using h0
  have hl (ε : ℝ) (hε : 0 < ε) : ‖φ t - g t‖ ≤ ε * t^2 := by
    obtain ⟨n, hn⟩ := (hlim.eventually (ho.bound hε)).exists
    refine (iterate n t).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have he : (2:ℝ)^n * (c^n*t)^2 = t^2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hcs, ← mul_assoc, ← mul_pow]
      norm_num
    linarith [congrArg (ε * ·) he]
  have : ‖φ t - g t‖ ≤ 0 := by
    apply le_of_forall_pos_le_add fun ε hε => ?_
    have h := hl (ε/(t^2+1)) (by positivity)
    have hh : ε / (t^2+1) * t^2 ≤ ε := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith
    simpa using h.trans hh
  have e : φ t - g t = 0 := norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
  exact sub_eq_zero.mp e

/-- One-dimensional Gaussian characterization by a single two-copy test. -/
theorem gaussian_of_two_copy (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (hm : ∫ t, t ∂ν = 0) {c : ℝ} (hc : 0 < c) (hcs : c^2 = 1/2)
    (hp : ν = (ν.prod ν).map (fun p => c*(p.1+p.2))) :
    ν = gaussianReal 0 (∫ x, x^2 ∂ν).toNNReal := by
  have hrecur (t : ℝ) : charFun ν t = charFun ν (c*t)^2 := by
    nth_rw 1 [hp]
    rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop),charFun_apply_real,pow_two,
      ← integral_prod_mul]
    exact integral_congr_ae (.of_forall fun (p : ℝ × ℝ) => by dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
  have hv : 0 ≤ ∫ x, x^2 ∂ν := integral_nonneg fun x => sq_nonneg x
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, Real.coe_toNNReal _ hv]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  exact char_fixed_point norm_charFun_le_one hv hc hcs hrecur (charFun_centered_expansion ν h2 hm) t

section Bivariate
variable {L : Type*} [CompleteValuedLattice L]

private def triMap (p q r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (q • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem dual_expansion (f : StrongDual ℝ (ℝ × ℝ)) (x : ℝ × ℝ) :
    f x = f (1,0)*x.1+f (0,1)*x.2 := by
  have e : x = x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  calc f x = f (x.1 • ((1,0) : ℝ × ℝ) + x.2 • (0,1)) := congrArg f e
    _ = _ := by simp only [map_add,_root_.map_smul,smul_eq_mul]; ring

private theorem charFun_stdGaussian_dual (f : StrongDual ℝ ℝ) :
    charFunDual stdGaussian f = cexp (-((f 1 ^ 2 : ℝ) / 2)) := by
  have hL (x : ℝ) : f x = f 1 * x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h : charFunDual stdGaussian f = charFun stdGaussian (f 1) := by
    rw [charFunDual_apply,charFun_apply_real]
    congr with x
    rw [hL x, ofReal_mul]
  rw [h,stdGaussian,charFun_gaussianReal]
  simp

theorem charFun_triangularGaussian (p q r : ℝ) (f : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (triangularGaussian p q r) f =
      cexp (-(((f (1,0)*p+f (0,1)*q)^2+(f (0,1)*r)^2 : ℝ)/2)) := by
  change charFunDual (stdPair.map (triMap p q r)) f = _
  rw [charFunDual_map,stdPair,charFunDual_prod,charFun_stdGaussian_dual,charFun_stdGaussian_dual]
  have h₁ : ((f.comp (triMap p q r)).comp (.inl ℝ ℝ ℝ)) 1 = f (1,0)*p+f (0,1)*q := by
    simpa [triMap] using dual_expansion f (p,q)
  have h₂ : ((f.comp (triMap p q r)).comp (.inr ℝ ℝ ℝ)) 1 = f (0,1)*r := by
    simpa [triMap] using dual_expansion f (0,r)
  rw [h₁,h₂,← Complex.exp_add]; push_cast; congr 1; ring

private theorem pairMoment_psd (x y : L2Filtration L) : ∃ p q r,
    p^2 = pairMoment x x ∧ p*q = pairMoment x y ∧ q^2+r^2 = pairMoment y y := by
  have ha : 0 ≤ pairMoment x x := by rw [pairMoment_self]; exact integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ pairMoment y y := by rw [pairMoment_self]; exact integral_nonneg fun _ => sq_nonneg _
  have hh (t : ℝ) : 0 ≤ pairMoment x x*(t*t) + (2*pairMoment x y)*t + pairMoment y y := by
    have h : 0 ≤ ∫ z, (t^2*z.1^2+1*z.2^2+(2*t)*(z.1*z.2)) ∂jointLaw x y :=
      integral_nonneg fun z => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t*z.1+z.2)]
    rw [integral_joint_quad] at h
    nlinarith
  have h := discrim_le_zero hh
  unfold discrim at h
  by_cases e : pairMoment x x = 0
  · exact ⟨0,0,√(pairMoment y y),by simp [e],by rw [e] at h; nlinarith,by simp [Real.sq_sqrt hb]⟩
  let p := √(pairMoment x x)
  have pp : p^2 = pairMoment x x := Real.sq_sqrt ha
  have hp : 0 < p := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm e))
  let q := pairMoment x y / p
  have pq : p*q = pairMoment x y := mul_div_cancel₀ _ hp.ne'
  rw [← pq, ← pp] at h
  have hq : q^2 ≤ pairMoment y y := by
    apply le_of_mul_le_mul_left _ (show 0 < p^2 by positivity)
    nlinarith
  exact ⟨p,q,√(pairMoment y y-q^2),pp,pq,by rw [Real.sq_sqrt (sub_nonneg.mpr hq)]; ring⟩

/-- Precise analytic end of the normality reduction; the assumption `hf` is
    equality with the normalized two-copy convolution, not `normal` itself. -/
theorem joint_normal_of_fixed_point (x y : L2Filtration L) (hm : totalMass L = 1)
    (hx : filtrationMean x = 0) (hy : filtrationMean y = 0) {c : ℝ} (hc : 0 < c) (hcs : c^2 = 1/2)
    (hf : jointLaw x y = ((jointLaw x y).prod (jointLaw x y)).map (fun p => c • (p.1 + p.2))) :
    ∃ p q r, jointLaw x y = triangularGaussian p q r := by
  let μ := jointLaw x y
  have : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.mpr ((jointLaw_total x y).trans hm)
  obtain ⟨p,q,r,hp,hq,hr⟩ := pairMoment_psd x y
  refine ⟨p,q,r,Measure.ext_of_charFunDual (funext fun f => ?_)⟩
  let ν := μ.map f
  have : IsProbabilityMeasure ν := ⟨by
    change (μ.map f) univ = 1
    rw [Measure.map_apply f.continuous.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let a : ℝ := f (1,0)
  let b : ℝ := f (0,1)
  have he (z : ℝ × ℝ) : f z = a*z.1+b*z.2 := dual_expansion f z
  have m (u : ℝ → ℝ) (hu : Measurable u) : (∫ s, u s ∂ν) = ∫ z, u (f z) ∂μ :=
    integral_map f.continuous.aemeasurable hu.aestronglyMeasurable
  have h2 : MemLp id 2 ν := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id f.continuous.aemeasurable).mpr
    change MemLp (fun z => f z) 2 μ
    simp_rw [he]
    exact ((fst_memLp x y).const_mul a).add ((snd_memLp x y).const_mul b)
  have hmean : ∫ s, s ∂ν = 0 := by
    rw [m (fun s => s) measurable_id]
    simp only [he]
    rw [integral_add (((fst_memLp x y).integrable one_le_two).const_mul a)
      (((snd_memLp x y).integrable one_le_two).const_mul b), integral_const_mul,integral_const_mul]
    have hfst : ∫ s, s.1 ∂μ = filtrationMean x := by
      rw [filtrationMean,← jointLaw_fst x y, integral_map (by fun_prop) (by fun_prop)]
    rw [hfst,integral_joint_snd x y,hx,hy]; ring
  have hfixed : ν = (ν.prod ν).map (fun s => c*(s.1+s.2)) := by
    change μ.map f = _
    conv_lhs => rw [show μ = _ from hf]
    rw [Measure.map_map f.continuous.measurable (by fun_prop), Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext z
    simp [map_smul,smul_eq_mul]; ring
  have hvar : ∫ s, s^2 ∂ν = (a*p+b*q)^2+(b*r)^2 := by
    rw [m _ (by fun_prop)]
    calc _ = ∫ z, (a^2*z.1^2+b^2*z.2^2+(2*a*b)*(z.1*z.2)) ∂μ :=
          integral_congr_ae (.of_forall fun z => by rw [he]; ring)
      _ = _ := by rw [integral_joint_quad x y,←hp,←hq,←hr]; ring
  have law := gaussian_of_two_copy ν h2 hmean hc hcs hfixed
  rw [charFunDual_eq_charFun_map_one, show μ.map f = ν from rfl, law,
    charFun_gaussianReal,hvar, Real.coe_toNNReal _ (by positivity),charFun_triangularGaussian]
  push_cast
  congr 1
  change _ = -(((a*(p:ℂ)+b*(q:ℂ))^2+(b*(r:ℂ))^2)/2)
  ring
end Bivariate

end Shtukas.FrontA
