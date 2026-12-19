module

public import Shtukas.FrontAConeMetric
public import Shtukas.AlpogeStage3Arakelov
public import Shtukas.PruningLift
public import Shtukas.PruningScale

@[expose] public section

/-! `filtrationMetric` and `halfCN` are imported (proved on every complete valued
    lattice). This module derives compatible distances and the two-sided lift isometry
    using only the promoted Gram law. P/M78255:29–38. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set ProbabilityTheory
open PartitionFiltration
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA

section Quantiles
variable {N : Type} [SizedAlphabet N] [DecidableEq N] {I : Finset N} {x y : PartitionFiltration N}

abbrev entropyFull (I : Finset N) := blockEntropy I (blockKer I)

private theorem threshold_nonempty_bounded (hx : IsLocal x I) {r : ℝ} (hr : r ∈ Ioc 0 (entropyFull I)) :
    {t | r ≤ blockEntropy I (x.withBlock I t)}.Nonempty ∧
      BddAbove {t | r ≤ blockEntropy I (x.withBlock I t)} := by
  obtain ⟨l,hl⟩ := hx.low
  obtain ⟨u,hu⟩ := hx.high
  refine ⟨⟨l, by simpa [withBlock,hl] using hr.2⟩,⟨u,?_⟩⟩
  intro t ht
  by_contra! h
  have e := top_le_iff.mp (hu.ge.trans (hx.mono h.le))
  have ht' : blockEntropy I ⊤ = 0 := by
    have tt (v w : Config N) : (⊤ : Partition N) v w := trivial
    simp [blockEntropy,tt]
  exact hr.1.not_ge (by simpa [withBlock,e,ht'] using ht)

private theorem quantile_bounded (hx : IsLocal x I) {l u : ℝ} (hl : x l = ⊥) (hu : x u = ⊤)
    {r : ℝ} (hr : r ∈ Ioc 0 (entropyFull I)) : l ≤ x.quantile I r ∧ x.quantile I r ≤ u := by
  have h := threshold_nonempty_bounded hx hr
  refine ⟨le_csSup h.2 (by simpa [withBlock,hl] using hr.2), csSup_le h.1 fun t ht => ?_⟩
  by_contra! h'
  have e := top_le_iff.mp (hu.ge.trans (hx.mono h'.le))
  have tt (v w : Config N) : (⊤ : Partition N) v w := trivial
  have ht' : blockEntropy I (⊤ : Partition N) = 0 := by simp [blockEntropy,tt]
  exact hr.1.not_ge (by simpa [withBlock,e,ht'] using ht)

private theorem quantile_monoOn (hx : IsLocal x I) : AntitoneOn (x.quantile I) (Ioc 0 (entropyFull I)) := by
  intro r hr s hs h
  exact csSup_le_csSup (threshold_nonempty_bounded hx hr).2 (threshold_nonempty_bounded hx hs).1
    fun _ ht => h.trans ht

private theorem quantile_ext_bdd (hx : IsLocal x I) : ∃ q : ℝ → ℝ, ∃ B : ℝ,
    Measurable q ∧ (∀ r, |q r| ≤ B) ∧ EqOn q (x.quantile I) (Ioc 0 (entropyFull I)) := by
  obtain ⟨l,hl⟩ := hx.low
  obtain ⟨u,hu⟩ := hx.high
  let q (r : ℝ) := if r ≤ 0 then u else if r ≤ entropyFull I then x.quantile I r else min l u
  have hq : Antitone q := by
    intro r s h
    by_cases hs : s ≤ 0
    · simp [q,hs,h.trans hs]
    by_cases hr : r ≤ 0
    · simp only [q,ite_eq_left hr,ite_eq_right hs]
      split
      next h' => exact (quantile_bounded hx hl hu ⟨lt_of_not_ge hs,h'⟩).2
      next => exact min_le_right ..
    by_cases hs' : s ≤ entropyFull I
    · have hr' := h.trans hs'
      simp only [q,ite_eq_right hs,ite_eq_right hr,ite_eq_left hs',ite_eq_left hr']
      exact quantile_monoOn hx ⟨lt_of_not_ge hr,hr'⟩ ⟨lt_of_not_ge hs,hs'⟩ h
    simp only [q,ite_eq_right hs,ite_eq_right hr,ite_eq_right hs']
    split
    next hr' => exact (min_le_left _ _).trans (quantile_bounded hx hl hu ⟨lt_of_not_ge hr,hr'⟩).1
    next => rfl
  refine ⟨q,max |l| |u|,hq.measurable,fun r => ?_,fun r hr => by simp [q,hr.1.not_ge,hr.2]⟩
  dsimp [q]; split_ifs with h₁ h₂
  · exact le_max_right ..
  · have h := quantile_bounded hx hl hu ⟨lt_of_not_ge h₁,h₂⟩
    exact abs_le.2 ⟨by linarith [neg_abs_le l,le_max_left |l| |u|,h.1],
      h.2.trans ((le_abs_self _).trans (le_max_right ..))⟩
  · rw [min_def]; split <;> first | exact le_max_left .. | exact le_max_right ..

theorem gram_product_integrable (hx : IsLocal x I) (hy : IsLocal y I) :
    IntervalIntegrable (fun h => x.quantile I h * y.quantile I h) volume 0 (entropyFull I) := by
  obtain ⟨f,Bf,hfm,hfb,hf⟩ := quantile_ext_bdd hx
  obtain ⟨g,Bg,hgm,hgb,hg⟩ := quantile_ext_bdd hy
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (blockEntropy_nonneg _ _)]
  refine (Measure.integrableOn_of_bounded (M := Bf*Bg) (by simp)
    (hfm.mul hgm).aestronglyMeasurable (ae_of_all _ fun r => ?_)).congr_fun (fun r hr => ?_) measurableSet_Ioc
  · rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hfb r) (hgb r) (abs_nonneg _) ((abs_nonneg _).trans (hfb r))
  · rw [Pi.mul_apply,hf hr,hg hr]

theorem gram_comm : gram I x y = gram I y x := by simp only [gram, mul_comm]

theorem gram_quad (hx : IsLocal x I) (hy : IsLocal y I) (a b c : ℝ) :
    ∫ h in (0:ℝ)..entropyFull I, (a*(x.quantile I h)^2 + b*(y.quantile I h)^2 + c*(x.quantile I h*y.quantile I h)) =
      a*gram I x x + b*gram I y y + c*gram I x y := by
  have i₁ := (gram_product_integrable hx hx).const_mul a
  have i₂ := (gram_product_integrable hy hy).const_mul b
  have i₃ := (gram_product_integrable hx hy).const_mul c
  simp only [pow_two]
  have i₁₂ : IntervalIntegrable (fun h => a*(x.quantile I h*x.quantile I h) + b*(y.quantile I h*y.quantile I h))
      volume 0 (entropyFull I) := i₁.add i₂
  rw [intervalIntegral.integral_add i₁₂ i₃, intervalIntegral.integral_add i₁ i₂]
  simp only [intervalIntegral.integral_const_mul, gram]

theorem gram_nonneg : 0 ≤ gram I x x :=
  intervalIntegral.integral_nonneg (blockEntropy_nonneg _ _) fun _ _ => mul_self_nonneg _

theorem gram_cauchy (hx : IsLocal x I) (hy : IsLocal y I) :
    gram I x y ^ 2 ≤ gram I x x * gram I y y := by
  have h (t : ℝ) : 0 ≤ gram I x x * (t*t) + (2*gram I x y)*t + gram I y y := by
    have hn : 0 ≤ ∫ h in (0:ℝ)..entropyFull I,
        (t^2*(x.quantile I h)^2 + 1*(y.quantile I h)^2 + (2*t)*(x.quantile I h*y.quantile I h)) := by
      refine intervalIntegral.integral_nonneg (blockEntropy_nonneg _ _) fun h _ => ?_
      nlinarith [sq_nonneg (t*x.quantile I h + y.quantile I h)]
    rw [gram_quad hx hy] at hn
    nlinarith
  have hh := discrim_le_zero h
  rw [discrim] at hh
  nlinarith

theorem gram_triple (hx : IsLocal x I) (hy : IsLocal y I) :
    ∃ p q r, p^2 = gram I x x ∧ p*q = gram I x y ∧ q^2+r^2 = gram I y y := by
  by_cases hx0 : gram I x x = 0
  · have hxy := gram_cauchy hx hy
    rw [hx0, zero_mul] at hxy
    refine ⟨0, 0, √(gram I y y), by simp [hx0], by nlinarith, ?_⟩
    simp [Real.sq_sqrt (gram_nonneg (I := I) (x := y))]
  let p := √(gram I x x)
  have pp : p^2 = gram I x x := Real.sq_sqrt gram_nonneg
  have hp : 0 < p := Real.sqrt_pos.mpr (lt_of_le_of_ne gram_nonneg (Ne.symm hx0))
  let q := gram I x y / p
  have pq : p*q = gram I x y := mul_div_cancel₀ _ hp.ne'
  have hq : q^2 ≤ gram I y y := by
    have hh := gram_cauchy hx hy
    rw [← pq, mul_pow, ← pp] at hh
    exact le_of_mul_le_mul_left hh (by positivity)
  exact ⟨p,q,√(gram I y y-q^2),pp,pq,by rw [Real.sq_sqrt (sub_nonneg.mpr hq)]; ring⟩

theorem gramDist_sq (hx : IsLocal x I) (hy : IsLocal y I) :
    gramDist I x y^2 = gram I x x + gram I y y - 2*gram I x y := by
  rw [gramDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (blockEntropy_nonneg _ _) fun _ _ => sq_nonneg _)]
  calc _ = ∫ h in (0:ℝ)..entropyFull I,
        (1*(x.quantile I h)^2 + 1*(y.quantile I h)^2 + (-2)*(x.quantile I h*y.quantile I h)) := by
        exact intervalIntegral.integral_congr fun _ _ => by ring
    _ = _ := by rw [gram_quad hx hy]; ring
end Quantiles

section Gaussian

def stdGaussian : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure stdGaussian := by unfold stdGaussian; infer_instance

def stdPair : Measure (ℝ × ℝ) := stdGaussian.prod stdGaussian
instance : IsProbabilityMeasure stdPair := by unfold stdPair; infer_instance

def triangularGaussian (p q r : ℝ) : Measure (ℝ × ℝ) :=
  stdPair.map fun z => (p*z.1,q*z.1+r*z.2)
instance (p q r : ℝ) : IsFiniteMeasure (triangularGaussian p q r) := by unfold triangularGaussian; infer_instance

theorem triangularGaussian_quadrant (p q r a b : ℝ) :
    (triangularGaussian p q r).real (Ici a ×ˢ Ici b) = gaussianLaw p q r a b := by
  rw [triangularGaussian, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  rfl

theorem stdGaussian_mean : ∫ x, x ∂stdGaussian = 0 := integral_id_gaussianReal

theorem stdGaussian_sq : ∫ x, x^2 ∂stdGaussian = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  simp only [id_eq, Pi.pow_apply] at h
  rw [integral_id_gaussianReal] at h
  simpa [stdGaussian] using h.symm

theorem stdPair_quad (a b c : ℝ) : ∫ z, (a*z.1^2 + b*z.2^2 + c*(z.1*z.2)) ∂stdPair = a+b := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h' := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two
  have h₁ : Integrable (fun z : ℝ × ℝ => a*z.1^2) stdPair := (h.comp_fst stdGaussian).const_mul a
  have h₂ : Integrable (fun z : ℝ × ℝ => b*z.2^2) stdPair := (h.comp_snd stdGaussian).const_mul b
  have h₃ : Integrable (fun z : ℝ × ℝ => c*(z.1*z.2)) stdPair := (h'.mul_prod h').const_mul c
  have h₁₂ : Integrable (fun z : ℝ × ℝ => a*z.1^2+b*z.2^2) stdPair := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [stdPair, integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun x : ℝ => x^2),
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), stdGaussian_sq, stdGaussian_mean]
  simp

theorem triangularGaussian_cross (p q r : ℝ) : ∫ z, z.1*z.2 ∂triangularGaussian p q r = p*q := by
  rw [triangularGaussian, integral_map (by fun_prop) (by fun_prop)]
  convert stdPair_quad (p*q) 0 (p*r) using 1
  · exact integral_congr_ae (.of_forall fun z => by ring)
  · ring

theorem triangularGaussian_difference_sq (p q r : ℝ) :
    ∫ z, (z.1-z.2)^2 ∂triangularGaussian p q r = p^2 + (q^2+r^2) - 2*(p*q) := by
  rw [triangularGaussian, integral_map (by fun_prop) (by fun_prop)]
  convert stdPair_quad ((p-q)^2) (r^2) (-2*(p-q)*r) using 1
  · exact integral_congr_ae (.of_forall fun z => by ring)
  · ring
end Gaussian

section Chain
variable {N : Type} [SizedAlphabet N] [DecidableEq N] {K : Type} [Field K]
  {M : RankedModuleSpace.{0} K} {F : PartitionFiltration N → M.F}
  {I : Finset N} {x y : PartitionFiltration N}

theorem compatible_jointLaw (chain : GramLaw IsAdmissible F) (h : Compatible I x y) {p q r : ℝ}
    (hp : p^2 = gram I x x) (hq : p*q = gram I x y) (hr : q^2+r^2 = gram I y y) :
    jointLaw (F x) (F y) = triangularGaussian p q r := by
  apply jointLaw_ext
  intro a b
  rw [triangularGaussian_quadrant]
  exact (chain I x y ⟨I,h.1⟩ ⟨I,h.2.1⟩ h p q r hp hq hr a b).symm

theorem compatible_pairMoment (chain : GramLaw IsAdmissible F) (h : Compatible I x y) :
    pairMoment (F x) (F y) = gram I x y := by
  obtain ⟨p,q,r,hp,hq,hr⟩ := gram_triple h.1 h.2.1
  rw [pairMoment, compatible_jointLaw chain h hp hq hr, triangularGaussian_cross, hq]

theorem compatible_distance (chain : GramLaw IsAdmissible F) (h : Compatible I x y) :
    L2Filtration.l2dist (F x) (F y) = gramDist I x y := by
  obtain ⟨p,q,r,hp,hq,hr⟩ := gram_triple h.1 h.2.1
  rw [← sq_eq_sq₀ (L2Filtration.l2dist_nonneg _ _) (show 0 ≤ gramDist I x y from Real.sqrt_nonneg _),
    l2dist_sq_joint, compatible_jointLaw chain h hp hq hr, triangularGaussian_difference_sq,
    gramDist_sq h.1 h.2.1, hp, hq, hr]

theorem liftIsometry_of_chain (chain : GramLaw IsAdmissible F) (ϱ : ℝ≥0)
    (hx : IsLocal x I) (hy : IsLocal y I) :
    L2Filtration.l2dist (F (x.lift ϱ I)) (F (y.lift ϱ I)) = L2Filtration.l2dist (F x) (F y) :=
  Pruning.Lifts.isometry_of_chain_dist F halfCN (fun _ _ _ h => compatible_distance chain h) hx hy ϱ

end Chain

end Shtukas.FrontA
