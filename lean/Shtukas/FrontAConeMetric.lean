module

public import Shtukas.FrontAL2Metric
public import Shtukas.FrontACutSum
public import Shtukas.PruningPower

@[expose] public section

/-! Cone geometry by restriction to principal ideals. The key comparison is
    `(X|S + Y|S) ≤ (X + Y)|S` on cuts and additivity of the mean of the cut sum.
    This avoids extending a finite-flag CN inequality by metric completion. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set
open ValuedLattice L2Filtration
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA

namespace LayerCake
def centeredIndicator (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem centeredIndicator_eq (s : ℝ) : centeredIndicator s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [centeredIndicator, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_centeredIndicator_eq (s a : ℝ) : |centeredIndicator s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [centeredIndicator, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_Ioc_indicator (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_Ioc_indicator (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_centeredIndicator (s : ℝ) : Integrable (centeredIndicator s) := by
  rw [centeredIndicator_eq]; exact (integrable_Ioc_indicator _ _).sub (integrable_Ioc_indicator _ _)

theorem integral_centeredIndicator (s : ℝ) : ∫ a, centeredIndicator s a = s := by
  rw [centeredIndicator_eq, integral_sub (integrable_Ioc_indicator _ _) (integrable_Ioc_indicator _ _), integral_Ioc_indicator, integral_Ioc_indicator, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_centeredIndicator (s : ℝ) : ∫ a, |centeredIndicator s a| = |s| := by
  simp only [abs_centeredIndicator_eq]
  rw [integral_add (integrable_Ioc_indicator _ _) (integrable_Ioc_indicator _ _), integral_Ioc_indicator, integral_Ioc_indicator, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_weighted_centered (hf : Measurable f) (hg : Measurable g) (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * centeredIndicator (f q.1) q.2) (μ.prod volume) := by
  have hmeas : Measurable fun q : Ω × ℝ => g q.1 * centeredIndicator (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (integrable_centeredIndicator (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, integral_abs_centeredIndicator]
  simpa only [abs_mul] using int.abs

omit [SFinite μ] in
private theorem integral_weighted_centered (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * centeredIndicator (f ω) a ∂μ := by
  have int : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [centeredIndicator, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [centeredIndicator, h])

theorem integrable_weighted_tails (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [integral_weighted_centered hf hg']
  exact (integrable_weighted_centered hf hg int).integral_prod_right

theorem integral_weighted_tails (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  simp only [integral_weighted_centered hf hg']
  rw [← integral_integral_swap (integrable_weighted_centered hf hg int)]
  simp only [integral_const_mul, integral_centeredIndicator]
end Weighted
end LayerCake

open LayerCake
variable {L : Type*} [CompleteValuedLattice L]

/-- The rank expectation; no normalization of the total mass. -/
def filtrationMean (x : L2Filtration L) : ℝ := ∫ a, a ∂marginal x

def pairMoment (x y : L2Filtration L) : ℝ := ∫ p, p.1 * p.2 ∂jointLaw x y

theorem pairMoment_integrable (x y : L2Filtration L) :
    Integrable (fun p => p.1 * p.2) (jointLaw x y) :=
  (fst_memLp x y).integrable_mul (snd_memLp x y)

theorem pairMoment_comm (x y : L2Filtration L) : pairMoment x y = pairMoment y x := by
  rw [pairMoment, pairMoment, jointLaw_swap x y, integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun p => mul_comm p.1 p.2)

theorem jointLaw_diag (x : L2Filtration L) : jointLaw x x = (marginal x).map fun a => (a,a) := by
  apply jointLaw_ext
  intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    show (fun t : ℝ => (t,t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) by ext; simp [max_le_iff],
    marginal_tail, x.anti.map_sup]

theorem pairMoment_self (x : L2Filtration L) : pairMoment x x = ∫ a, a^2 ∂marginal x := by
  rw [pairMoment, jointLaw_diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem joint_fst_sq (x y : L2Filtration L) : ∫ p, p.1^2 ∂jointLaw x y = pairMoment x x := by
  rw [pairMoment_self, ← jointLaw_fst x y, integral_map (by fun_prop) (by fun_prop)]

theorem joint_snd_sq (x y : L2Filtration L) : ∫ p, p.2^2 ∂jointLaw x y = pairMoment y y := by
  rw [pairMoment_self, ← jointLaw_snd x y, integral_map (by fun_prop) (by fun_prop)]

theorem integral_joint_quad (x y : L2Filtration L) (a b c : ℝ) :
    ∫ p, (a*p.1^2 + b*p.2^2 + c*(p.1*p.2)) ∂jointLaw x y =
      a*pairMoment x x + b*pairMoment y y + c*pairMoment x y := by
  have h₁ := (fst_memLp x y).integrable_sq.const_mul a
  have h₂ := (snd_memLp x y).integrable_sq.const_mul b
  have h₃ : Integrable (fun p : ℝ × ℝ => a*p.1^2 + b*p.2^2) (jointLaw x y) := h₁.add h₂
  rw [integral_add h₃ ((pairMoment_integrable x y).const_mul c), integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul, joint_fst_sq, joint_snd_sq]
  rfl

theorem l2dist_sq_polar (x y : L2Filtration L) :
    l2dist x y ^ 2 = pairMoment x x + pairMoment y y - 2 * pairMoment x y := by
  rw [l2dist_sq_joint]
  calc _ = ∫ p, (1*p.1^2 + 1*p.2^2 + -2*(p.1*p.2)) ∂jointLaw x y := by
        exact integral_congr_ae (.of_forall fun p => by ring)
    _ = _ := by rw [integral_joint_quad]; ring

theorem jointLaw_smul (s t : ℝ≥0) (x y : L2Filtration L) :
    jointLaw (smul s x) (smul t y) = (jointLaw x y).map fun p => ((s : ℝ)*p.1, (t : ℝ)*p.2) := by
  apply jointLaw_ext
  intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have cut (s : ℝ≥0) (a : ℝ) (u : L2Filtration L) : ∃ c : WithBot ℝ,
       ((fun z : ℝ => (s:ℝ)*z) ⁻¹' Ici a = upperRay c ∧ (smul s u).step a = cutBot u c) ∨
       ((fun z : ℝ => (s:ℝ)*z) ⁻¹' Ici a = ∅ ∧ (smul s u).step a = ⊥) := by
    by_cases hs : s = 0
    · subst s
      refine ⟨⊥, ?_⟩
      rw [smul_zero_eq]
      change _ ∨ (_ ∧ (if a ≤ 0 then ⊤ else ⊥) = ⊥)
      by_cases ha : a ≤ 0
      · left; constructor
        · ext z; simp [ha]
        · exact ite_eq_left ha
      · right; constructor
        · ext z; simp [ha]
        · exact ite_eq_right ha
    · have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_of_ne_zero hs)
      refine ⟨((a / s : ℝ) : WithBot ℝ), Or.inl ⟨?_, smul_step hs u a⟩⟩
      ext z; simp [div_le_iff₀' hs']
  have pre : (fun p : ℝ × ℝ => ((s:ℝ)*p.1, (t:ℝ)*p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ((fun z : ℝ => (s:ℝ)*z) ⁻¹' Ici a) ×ˢ ((fun z : ℝ => (t:ℝ)*z) ⁻¹' Ici b) := rfl
  rw [pre]
  rcases cut s a x with ⟨i, ⟨hi, hsi⟩ | ⟨hi, hsi⟩⟩ <;>
    rcases cut t b y with ⟨j, ⟨hj, htj⟩ | ⟨hj, htj⟩⟩ <;>
    rw [hi, hj, hsi, htj]
  · exact jointLaw_upperBox x y (i,j)
  all_goals simp [CompleteValuedLattice.val_bot]

theorem pairMoment_smul (s t : ℝ≥0) (x y : L2Filtration L) :
    pairMoment (smul s x) (smul t y) = (s : ℝ) * (t : ℝ) * pairMoment x y := by
  rw [pairMoment, jointLaw_smul, integral_map (by fun_prop) (by fun_prop), pairMoment, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => by ring)

theorem pairMoment_smul_right (t : ℝ≥0) (x y : L2Filtration L) :
    pairMoment x (smul t y) = (t : ℝ) * pairMoment x y := by
  simpa only [NNReal.coe_one, one_mul, L2Filtration.one_smul] using pairMoment_smul 1 t x y

theorem pairMoment_const_zero (x : L2Filtration L) : pairMoment x (const 0) = 0 := by
  simpa [smul_zero_eq] using pairMoment_smul_right 0 x x

theorem l2dist_zero_sq (x : L2Filtration L) : l2dist x (const 0) ^ 2 = pairMoment x x := by
  rw [l2dist_sq_polar, pairMoment_const_zero, pairMoment_const_zero]; ring

theorem pairMoment_eq_polar (x y : L2Filtration L) : pairMoment x y =
    (l2dist x (const 0)^2 + l2dist y (const 0)^2 - l2dist x y ^ 2)/2 := by
  rw [l2dist_zero_sq, l2dist_zero_sq, l2dist_sq_polar]; ring

theorem l2dist_smul (t : ℝ≥0) (x y : L2Filtration L) :
    l2dist (smul t x) (smul t y) = (t : ℝ) * l2dist x y := by
  rw [← sq_eq_sq₀ (l2dist_nonneg _ _) (mul_nonneg t.coe_nonneg (l2dist_nonneg _ _)),
    mul_pow, l2dist_sq_polar, l2dist_sq_polar, pairMoment_smul, pairMoment_smul, pairMoment_smul]
  ring

theorem smul_smul (s t : ℝ≥0) (x : L2Filtration L) : smul s (smul t x) = smul (s*t) x := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, smul_zero_eq, smul_zero_eq]
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [mul_zero, smul_zero_eq]
    ext a
    rw [smul_step hs]
    have hpos : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_of_ne_zero hs)
    change (if a / (s : ℝ) ≤ 0 then (⊤ : L) else ⊥) = (if a ≤ 0 then ⊤ else ⊥)
    simp [div_le_iff₀ hpos]
  · ext a
    rw [smul_step hs, smul_step ht, smul_step (mul_ne_zero hs ht), NNReal.coe_mul, div_div]

theorem pairMoment_cutSum_self (x y : L2Filtration L) :
    pairMoment (cutSum x y) (cutSum x y) = pairMoment x x + pairMoment y y + 2 * pairMoment x y := by
  rw [pairMoment_self,marginal_cutSum,integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ p, (1*p.1^2 + 1*p.2^2 + 2*(p.1*p.2)) ∂jointLaw x y := by
        exact integral_congr_ae (.of_forall fun p => by ring)
    _ = _ := by rw [integral_joint_quad]; ring

theorem filtrationMean_cutSum (x y : L2Filtration L) : filtrationMean (cutSum x y) = filtrationMean x + filtrationMean y := by
  rw [filtrationMean, marginal_cutSum, integral_map (by fun_prop) (by fun_prop),
    integral_add ((fst_memLp x y).integrable one_le_two) ((snd_memLp x y).integrable one_le_two),
    filtrationMean, filtrationMean, ← jointLaw_fst x y, ← jointLaw_snd x y,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

instance principalValued (S : L) : CompleteValuedLattice (Set.Iic S) where
  __ := (inferInstance : CompleteLattice (Set.Iic S))
  val a := val (a : L)
  modular a b := ValuedLattice.modular (a : L) (b : L)
  strict _ _ h := ValuedLattice.strict (L := L) h
  up a h _ := ⟨⨆ n, a n, le_iSup a, by
    rw [Set.Iic.coe_iSup]; exact val_mono_seq _ h⟩
  down a h _ := ⟨⨅ n, a n, iInf_le a, by
    rw [Set.Iic.coe_iInf, inf_eq_right.mpr (iInf_le_of_le 0 (a 0).2)]
    exact val_anti_seq _ h⟩
  val_bot := CompleteValuedLattice.val_bot (L := L)

/-- Meet a filtration with S, now in the complete valued lattice `[⊥,S]`. -/
def restrictCuts (x : L2Filtration L) (S : L) : L2Filtration (Set.Iic S) where
  step a := ⟨S ⊓ x.step a, inf_le_left⟩
  anti _ _ h := inf_le_inf_left _ (x.anti h)
  left a := by
    apply Subtype.ext
    rw [iInf_subtype', Set.Iic.coe_iInf]
    change S ⊓ x.step a = S ⊓ (⨅ b : Iio a, S ⊓ x.step b)
    have : Nonempty (Iio a) := nonempty_Iio_subtype
    rw [x.left a, iInf_subtype', inf_iInf, inf_iInf]
    simp only [inf_left_idem]
  top := by
    apply Subtype.ext
    rw [Set.Iic.coe_iSup, Set.Iic.coe_top]
    change (⨆ a, S ⊓ x.step a) = S
    rw [← inf_iSup_directed x.anti.directed_le, x.top, inf_top_eq]
  bot := by
    apply Subtype.ext
    rw [Set.Iic.coe_iInf, Set.Iic.coe_bot]
    change S ⊓ (⨅ a, S ⊓ x.step a) = ⊥
    rw [← inf_iInf, x.bot, inf_bot_eq, inf_bot_eq]
  intPos := by
    change IntegrableOn (fun a => a * val (S ⊓ x.step a)) (Ioi 0)
    refine Integrable.mono' x.intPos (measurable_id.mul (antitone_sliceVal S x).measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ha.le (val_nonneg' _))]
    exact mul_le_mul_of_nonneg_left (val_mono inf_le_right) ha.le
  intNeg := by
    change IntegrableOn (fun a => a * (val S - val (S ⊓ x.step a))) (Iio 0)
    refine Integrable.mono' x.intNeg.neg
      (measurable_id.mul (measurable_const.sub (antitone_sliceVal S x).measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (sub_nonneg.mpr (val_mono inf_le_left)))]
    change -(a * (val S - val (S ⊓ x.step a))) ≤ -(a * (totalMass L - val (x.step a)))
    have hh := val_inf_diff_le S (le_top : x.step a ≤ ⊤)
    rw [inf_top_eq] at hh
    simpa only [neg_mul,totalMass] using mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr ha.le)

theorem restrict_cutSum_le (x y : L2Filtration L) (S : L) (c : ℝ) :
    (cutSum (restrictCuts x S) (restrictCuts y S)).step c ≤ (restrictCuts (cutSum x y) S).step c := by
  change ((cutSum (restrictCuts x S) (restrictCuts y S)).step c : L) ≤ S ⊓ sumStep x y c
  refine le_inf ((cutSum (restrictCuts x S) (restrictCuts y S)).step c).2 ?_
  refine le_iInf₂ fun d hd => ?_
  have h : (cutSum (restrictCuts x S) (restrictCuts y S)).step c ≤
      ⨆ a, (restrictCuts x S).step a ⊓ (restrictCuts y S).step (d-a) := iInf₂_le d hd
  have h' : ((cutSum (restrictCuts x S) (restrictCuts y S)).step c : L) ≤
      ((⨆ a, (restrictCuts x S).step a ⊓ (restrictCuts y S).step (d-a) : Set.Iic S) : L) := h
  rw [Set.Iic.coe_iSup] at h'
  exact h'.trans (iSup_le fun a => le_iSup_of_le a (inf_le_inf
    (inf_le_right : S ⊓ x.step a ≤ x.step a) (inf_le_right : S ⊓ y.step (d-a) ≤ y.step (d-a))))

theorem marginal_restrictCuts (x : L2Filtration L) (S : L) : marginal (restrictCuts x S) = slice x S :=
  marginal_ext _ fun a => slice_tail x S a

/-- Layer-cake formula for the first moment in a principal ideal. -/
theorem filtrationMean_tails (x : L2Filtration L) :
    Integrable (fun a => val (x.step a) - if a ≤ 0 then totalMass L else 0) ∧
    filtrationMean x = ∫ a, (val (x.step a) - if a ≤ 0 then totalMass L else 0) := by
  have hi := (marginal_memLp x).integrable one_le_two
  have f (a : ℝ) : (∫ t, (1 : ℝ) * (if a ≤ t then 1 else 0) ∂marginal x) = val (x.step a) := by
    rw [← marginal_tail, ← integral_indicator_one measurableSet_Ici]
    simp [indicator]
  have h₁ := integrable_weighted_tails (μ := marginal x) (f := id) (g := fun _ => 1)
    measurable_id measurable_const (integrable_const _) (by simpa using hi)
  have h₂ := integral_weighted_tails (μ := marginal x) (f := id) (g := fun _ => 1)
    measurable_id measurable_const (integrable_const _) (by simpa using hi)
  simp only [id_eq, f, integral_const, smul_eq_mul, mul_one, marginal_total] at h₁ h₂
  exact ⟨h₁, by simpa [filtrationMean] using h₂.symm⟩

theorem filtrationMean_mono {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) :
    filtrationMean x ≤ filtrationMean y := by
  rw [(filtrationMean_tails x).2, (filtrationMean_tails y).2]
  exact integral_mono (filtrationMean_tails x).1 (filtrationMean_tails y).1
    fun a => sub_le_sub_right (val_mono (h a)) _

theorem restrictMean_super (x y : L2Filtration L) (S : L) :
    filtrationMean (restrictCuts x S) + filtrationMean (restrictCuts y S) ≤
      filtrationMean (restrictCuts (cutSum x y) S) := by
  rw [← filtrationMean_cutSum]
  exact filtrationMean_mono (restrict_cutSum_le x y S)

theorem snd_restrict_jointLaw (z x : L2Filtration L) (a : ℝ) :
    ((jointLaw z x).restrict (Ici a ×ˢ univ)).map Prod.snd = slice x (z.step a) := by
  apply Measure.ext_of_Ici
  intro b
  apply (measureReal_eq_measureReal_iff).mp
  rw [map_measureReal_apply measurable_snd measurableSet_Ici,
    measureReal_restrict_apply (measurable_snd measurableSet_Ici), slice_tail,
    show (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ici b ∩ (Ici a ×ˢ univ) = Ici a ×ˢ Ici b by
      ext p; simp [and_comm, Prod.le_def], jointLaw_quadrant]

theorem integral_joint_tail (z x : L2Filtration L) (a : ℝ) :
    ∫ p, p.2 * (if a ≤ p.1 then 1 else 0) ∂jointLaw z x = filtrationMean (restrictCuts x (z.step a)) := by
  rw [filtrationMean, marginal_restrictCuts, ← snd_restrict_jointLaw, integral_map (by fun_prop) (by fun_prop),
    ← integral_indicator (measurableSet_Ici.prod MeasurableSet.univ)]
  exact integral_congr_ae (.of_forall fun p => by by_cases h : a ≤ p.1 <;> simp [indicator,h])

theorem integral_joint_snd (z x : L2Filtration L) : ∫ p, p.2 ∂jointLaw z x = filtrationMean x := by
  rw [filtrationMean, ← jointLaw_snd z x, integral_map (by fun_prop) (by fun_prop)]

theorem pairMoment_tails (z x : L2Filtration L) :
    Integrable (fun a => filtrationMean (restrictCuts x (z.step a)) - if a ≤ 0 then filtrationMean x else 0) ∧
    pairMoment z x = ∫ a, (filtrationMean (restrictCuts x (z.step a)) - if a ≤ 0 then filtrationMean x else 0) := by
  have hi := (snd_memLp z x).integrable one_le_two
  have hj : Integrable (fun p => p.2*p.1) (jointLaw z x) := by
    simpa only [mul_comm] using pairMoment_integrable z x
  have h₁ := integrable_weighted_tails measurable_fst measurable_snd hi hj
  have h₂ := integral_weighted_tails measurable_fst measurable_snd hi hj
  simp only [integral_joint_tail, integral_joint_snd] at h₁ h₂
  exact ⟨h₁, by simpa only [pairMoment, mul_comm] using h₂.symm⟩

/-- Superadditivity without a finite-step restriction, using the order comparison in
    principal ideals and exact additivity of the unrestricted first moment. -/
theorem pairMoment_cutSum_super (z x y : L2Filtration L) :
    pairMoment z x + pairMoment z y ≤ pairMoment z (cutSum x y) := by
  rw [(pairMoment_tails z x).2, (pairMoment_tails z y).2, (pairMoment_tails z (cutSum x y)).2,
    ← integral_add (pairMoment_tails z x).1 (pairMoment_tails z y).1]
  refine integral_mono ((pairMoment_tails z x).1.add (pairMoment_tails z y).1)
    (pairMoment_tails z (cutSum x y)).1 fun a => ?_
  have h := restrictMean_super x y (z.step a)
  simp only [filtrationMean_cutSum]
  split_ifs <;> linarith

/-- The explicit cut sum, halved, satisfies the exact closed half-CN inequality. -/
theorem halfCN_explicit (x y : L2Filtration L) :
    GeodesicIneq l2dist x y (1/2) (smul (1/2) (cutSum x y)) := by
  intro _ z
  rw [l2dist_sq_polar, l2dist_sq_polar z x, l2dist_sq_polar z y, l2dist_sq_polar x y,
    pairMoment_smul, pairMoment_smul_right, pairMoment_cutSum_self]
  norm_num
  linarith [pairMoment_cutSum_super z x y]

theorem halfCN (x y : L2Filtration L) : ∃ m, GeodesicIneq l2dist x y (1/2) m := ⟨_, halfCN_explicit x y⟩

theorem box_eq_cutSum (x y : L2Filtration L) : box x y = cutSum x y := by
  have hm : GeodesicIneq l2dist x y (1/2) (mid x y) := by
    rw [mid, geodesicPt_eq_choose _ _ _ _ (halfCN x y)]
    exact (halfCN x y).choose_spec
  have e : mid x y = smul (1/2) (cutSum x y) :=
    geodesicIneq_half_unique hm (halfCN_explicit x y)
  rw [box, e, smul_smul, show (2 : ℝ≥0)*(1/2) = 1 by norm_num, L2Filtration.one_smul]

theorem box_comm (x y : L2Filtration L) : box x y = box y x := by
  rw [box_eq_cutSum, box_eq_cutSum, cutSum_comm]

/-- The concrete `ConeRules` demanded by `Pruning.Normal.force`. -/
theorem filtrationConeRules :
    Pruning.Normal.ConeRules (box (L := L)) pairMoment where
  symm := pairMoment_comm
  energy x y := by rw [box_eq_cutSum, pairMoment_cutSum_self]
  super z x y := by rw [box_eq_cutSum]; exact pairMoment_cutSum_super z x y
  separate x y h := by
    apply l2dist_separate
    have e := l2dist_sq_polar x y
    nlinarith [l2dist_nonneg x y]

end Shtukas.FrontA
