module

public import Shtukas.FrontAJointLaw

@[expose] public section

/-! Distance formula, separation and triangle inequality for L²-filtrations.
    P/M60512:14–119, P/M95757:24–91,116–120, P/M53332:19–28. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set
open ValuedLattice L2Filtration
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA
variable {L : Type*} [CompleteValuedLattice L]

theorem jointLaw_Ici_Iio (x y : L2Filtration L) (a b : ℝ) :
    jointLaw x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := jointLaw x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, jointLaw_fst_tail, jointLaw_quadrant] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_rel_cuts (x y : L2Filtration L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    val_mono (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem lintegral_rel_cuts (x y : L2Filtration L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointLaw x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := jointLaw x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← jointLaw_Ici_Iio]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem difference_memLp (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointLaw x y) :=
  (fst_memLp x y).sub (snd_memLp x y)

theorem integrable_pos_diff (x y : L2Filtration L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (jointLaw x y) :=
  (((difference_memLp x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_pos_diff (x y : L2Filtration L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointLaw x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointLaw x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_pos_diff x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_rel_cuts (x y : L2Filtration L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_rel_cuts x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => rel_nonneg _ _), lintegral_rel_cuts, ← ofReal_integral_pos_diff]
  exact ENNReal.ofReal_lt_top

theorem ofReal_crossRank (x y : L2Filtration L) (r : ℝ) :
    ENNReal.ofReal (crossRank x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel_cuts x y r) (.of_forall fun _ => rel_nonneg _ _)

theorem crossRank_integral (x y : L2Filtration L) (r : ℝ) : crossRank x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointLaw x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (crossRank_nonneg x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [ofReal_crossRank, lintegral_rel_cuts]
  exact (ofReal_integral_pos_diff x y r).symm

theorem antitone_crossRank (x y : L2Filtration L) : Antitone (crossRank x y) := fun r r' h =>
  integral_mono (integrable_rel_cuts x y r') (integrable_rel_cuts x y r) fun a =>
    rel_anti_right _ (y.anti (sub_le_sub_left h a))

theorem lintegral_pos_ramp (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_sq_pos_diff (x y : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (jointLaw x y) :=
  (difference_memLp x y).pos_part.integrable_sq.div_const 2

theorem lintegral_crossRank (x y : L2Filtration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (crossRank x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointLaw x y) := by
  simp only [ofReal_crossRank, lintegral_rel_cuts]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_pos_diff x y) (.of_forall fun p => by positivity)]
  simp only [lintegral_pos_ramp]

theorem integrableOn_crossRank (x y : L2Filtration L) : IntegrableOn (crossRank x y) (Ioi 0) := by
  refine ⟨(antitone_crossRank x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (crossRank_nonneg x y)), lintegral_crossRank]
  exact ENNReal.ofReal_lt_top

theorem integral_crossRank (x y : L2Filtration L) :
    ∫ r in Ioi (0:ℝ), crossRank x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointLaw x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (crossRank_nonneg x y)) (integral_nonneg fun p => by positivity),
    ← lintegral_crossRank, ofReal_integral_eq_lintegral_ofReal (integrableOn_crossRank x y) (.of_forall (crossRank_nonneg x y))]

theorem l2dist_sq_crossRank (x y : L2Filtration L) :
    l2dist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), crossRank x y r) + ∫ r in Ioi (0:ℝ), crossRank y x r) := by
  rw [l2dist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (crossRank_nonneg _ _ _) (crossRank_nonneg _ _ _))),
    integral_add (integrableOn_crossRank x y) (integrableOn_crossRank y x)]

theorem l2dist_sq_joint (x y : L2Filtration L) : l2dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointLaw x y := by
  have int := integrable_sq_pos_diff y x
  rw [jointLaw_swap x y] at int
  have hint : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (jointLaw x y) := int.comp_measurable measurable_swap
  rw [l2dist_sq_crossRank, integral_crossRank, integral_crossRank, jointLaw_swap x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_sq_pos_diff x y) hint, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

theorem crossRank_triangle (x y z : L2Filtration L) (r r' : ℝ) : crossRank x z (r + r') ≤ crossRank x y r + crossRank y z r' := by
  have shift : crossRank y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_rel_cuts y z r').comp_sub_right r
  rw [shift, crossRank, crossRank, ← integral_add (integrable_rel_cuts x y r) int]
  refine integral_mono (integrable_rel_cuts x z _) ((integrable_rel_cuts x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_triangle _ _ _

theorem integral_crossRank_le (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), crossRank x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), crossRank x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), crossRank y z r := by
  have int : ∀ (x y : L2Filtration L) {s : ℝ}, 0 < s → IntegrableOn (fun r => crossRank x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (crossRank x y) 0 hs).2 (by simpa using integrableOn_crossRank x y)
  have scale : ∀ (x y : L2Filtration L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), crossRank x y r = ∫ r in Ioi (0:ℝ), crossRank x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (crossRank x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrableOn_crossRank x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := crossRank_triangle x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem l2dist_sq_le (x y z : L2Filtration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    l2dist x z ^ 2 ≤ s⁻¹ * l2dist x y ^ 2 + t⁻¹ * l2dist y z ^ 2 := by
  have h₁ := integral_crossRank_le x y z hs ht h
  have h₂ := integral_crossRank_le z y x ht hs (by linarith)
  simp only [l2dist_sq_crossRank]
  linarith

theorem l2dist_triangle (x y z : L2Filtration L) : l2dist x z ≤ l2dist x y + l2dist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = l2dist x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = l2dist y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [l2dist_nonneg x y]
  have b₀ : 0 < b := by linarith [l2dist_nonneg y z]
  have le : l2dist x z ^ 2 ≤ (a + b) ^ 2 :=
    calc l2dist x z ^ 2 ≤ (a / (a + b))⁻¹ * l2dist x y ^ 2 + (b / (a + b))⁻¹ * l2dist y z ^ 2 :=
          l2dist_sq_le x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact l2dist_nonneg _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_rankDist_cuts (x y : L2Filtration L) : Measurable fun a => rankDist (x.step a) (y.step a) := by
  simpa only [rankDist_eq_rel, sub_zero] using (measurable_rel_cuts x y 0).fun_add (measurable_rel_cuts y x 0)

theorem lintegral_rankDist (x y : L2Filtration L) :
    ∫⁻ a, ENNReal.ofReal (rankDist (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointLaw x y := by
  have h₁ := lintegral_rel_cuts x y 0
  have h₂ := lintegral_rel_cuts y x 0
  have m₁ := measurable_rel_cuts x y 0
  rw [jointLaw_swap x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [rankDist_eq_rel, fun a b => ENNReal.ofReal_add (rel_nonneg (L := L) a b) (rel_nonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem rankDist_integrable (x y : L2Filtration L) : Integrable fun a => rankDist (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_rel_cuts x y 0).add (integrable_rel_cuts y x 0)
  simpa only [rankDist_eq_rel, sub_zero] using int

theorem rankDist_integral (x y : L2Filtration L) : ∫ a, rankDist (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointLaw x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => rankDist_nonneg _ _) (rankDist_integrable x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), lintegral_rankDist]

theorem ext_of_dense_cuts {x y : L2Filtration L} {D : Set ℝ} (hd : Dense D)
    (h : ∀ a ∈ D, x.step a = y.step a) : x = y := by
  ext a
  have one (u v : L2Filtration L) (e : ∀ t ∈ D, u.step t ≤ v.step t) : u.step a ≤ v.step a := by
    rw [v.left]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨t,htD,ht⟩ := hd.exists_between hb
    exact ((u.anti ht.2.le).trans (e t htD)).trans (v.anti ht.1.le)
  exact le_antisymm (one x y fun t ht => (h t ht).le) (one y x fun t ht => (h t ht).ge)

theorem l2dist_separate {x y : L2Filtration L} (h : l2dist x y = 0) : x = y := by
  have hsq : ∫ p, (p.1 - p.2)^2 ∂jointLaw x y = 0 := by rw [← l2dist_sq_joint, h, zero_pow (by decide : 2 ≠ 0)]
  rw [integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) (difference_memLp x y).integrable_sq] at hsq
  have hav : (fun p : ℝ × ℝ => |p.1 - p.2|) =ᵐ[jointLaw x y] 0 := by
    filter_upwards [hsq] with p hp
    have e : p.1 - p.2 = 0 := by simpa using hp
    change |p.1 - p.2| = 0
    simp [e]
  have h0 : ∫ a, rankDist (x.step a) (y.step a) = 0 := by
    rw [rankDist_integral, integral_congr_ae hav, Pi.zero_def, integral_zero]
  rw [integral_eq_zero_iff_of_nonneg (fun a => rankDist_nonneg _ _) (rankDist_integrable x y)] at h0
  exact ext_of_dense_cuts (Measure.dense_of_ae h0) fun a ha => rankDist_separate ha

instance filtrationMetric : MetricSpace (L2Filtration L) where
  dist := l2dist
  dist_self := l2dist_self
  dist_comm := l2dist_comm
  dist_triangle := l2dist_triangle
  eq_of_dist_eq_zero := l2dist_separate

theorem dist_eq_l2dist (x y : L2Filtration L) : dist x y = l2dist x y := rfl

end Shtukas.FrontA
