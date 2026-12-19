module

public import Shtukas.Stage3iBVCells

@[expose] public section

/-!
# Product probability space of independent cell draws

`unitLaw` is Lebesgue measure on `(0, 1]` and `cellLaw Ix = Measure.pi (fun _ => unitLaw)` is the
product probability measure on `Ix → ℝ`, one independent uniform draw per labelled cell.
Expectations of functions of one coordinate are the one-dimensional integrals; for two distinct
coordinates they factor (independence of the coordinates under `Measure.pi`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Filter ProbabilityTheory

noncomputable section

/-- Lebesgue measure on `(0, 1]`. -/
def unitLaw : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance unitLaw_isProbability : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw, Real.volume_Ioc]⟩

/-- Independent uniform draws indexed by `Ix`. -/
def cellLaw (Ix : Type*) [Fintype Ix] : Measure (Ix → ℝ) := Measure.pi fun _ : Ix => unitLaw

instance cellLaw_isProbability (Ix : Type*) [Fintype Ix] : IsProbabilityMeasure (cellLaw Ix) := by
  unfold cellLaw; infer_instance

variable {Ix : Type*} [Fintype Ix]

theorem expect_eval (c : Ix) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω c) ∂(cellLaw Ix) = ∫ u, f u ∂unitLaw := by
  have h := measurePreserving_eval (fun _ : Ix => unitLaw) c
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem expect_pair {c c' : Ix} (hcc : c ≠ c') {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    ∫ ω, f (ω c) * g (ω c') ∂(cellLaw Ix) = (∫ u, f u ∂unitLaw) * ∫ u, g u ∂unitLaw := by
  have hind : iIndepFun (fun i (ω : Ix → ℝ) => ω i) (cellLaw Ix) :=
    iIndepFun_pi (X := fun _ (u : ℝ) => u) (fun _ => measurable_id.aemeasurable)
  have h2 := (hind.indepFun hcc).comp hf hg
  have h3 := h2.integral_mul_eq_mul_integral
    (hf.comp (measurable_pi_apply c)).aestronglyMeasurable
    (hg.comp (measurable_pi_apply c')).aestronglyMeasurable
  have e1 := expect_eval c hf
  have e2 := expect_eval c' hg
  simp only [Function.comp_def, Pi.mul_apply] at h3
  rw [h3, e1, e2]

section Sampler

variable {h : ℝ → ℝ} {a b : ℝ}

/-- The random cell profile `m 1_{[lo u, hi u)}(t)`. -/
def CellSampler.rand (s : CellSampler h a b) (u t : ℝ) : ℝ :=
  s.m * (Ico (s.lo u) (s.hi u)).indicator (fun _ => (1 : ℝ)) t

namespace CellSampler

variable (s : CellSampler h a b)

theorem rand_nonneg (u t : ℝ) : 0 ≤ s.rand u t :=
  mul_nonneg s.m_nonneg (indicator_nonneg (fun _ _ => zero_le_one) t)

theorem rand_le (u t : ℝ) : s.rand u t ≤ s.m := by
  unfold rand
  calc s.m * (Ico (s.lo u) (s.hi u)).indicator (fun _ => (1 : ℝ)) t ≤ s.m * 1 :=
        mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => zero_le_one) t |>.trans
          (by simp)) s.m_nonneg
    _ = s.m := mul_one _

theorem rand_of_not_mem {u t : ℝ} (ht : t ∉ Ico a b) : s.rand u t = 0 := by
  unfold rand
  rw [indicator_of_notMem (show t ∉ Ico (s.lo u) (s.hi u) from fun h' =>
    ht ⟨(s.a_le_lo u).trans h'.1, h'.2.trans_le (s.hi_le_b u)⟩), mul_zero]

theorem rand_apply (u t : ℝ) :
    s.rand u t = if s.lo u ≤ t ∧ t < s.hi u then s.m else 0 := by
  unfold rand
  by_cases h' : s.lo u ≤ t ∧ t < s.hi u
  · rw [ite_eq_left h', indicator_of_mem (show t ∈ Ico (s.lo u) (s.hi u) from h'), mul_one]
  · rw [ite_eq_right h', indicator_of_notMem (show t ∉ Ico (s.lo u) (s.hi u) from h'), mul_zero]

theorem measurable_rand_joint {Ω : Type*} [MeasurableSpace Ω] {U T : Ω → ℝ}
    (hU : Measurable U) (hT : Measurable T) : Measurable fun x => s.rand (U x) (T x) := by
  simp_rw [s.rand_apply]
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le (s.lo_meas.comp hU) hT).inter (measurableSet_lt hT (s.hi_meas.comp hU))

theorem measurable_rand (t : ℝ) : Measurable fun u => s.rand u t :=
  s.measurable_rand_joint measurable_id measurable_const

/-- The expected random profile is the cell profile off the endpoints. -/
theorem expect_rand {t : ℝ} (hta : t ≠ a) (htb : t ≠ b) : ∫ u, s.rand u t ∂unitLaw = h t := by
  have hS : MeasurableSet {u | s.lo u ≤ t ∧ t < s.hi u} :=
    (measurableSet_le s.lo_meas measurable_const).inter (measurableSet_lt measurable_const s.hi_meas)
  have heq : (fun u => s.rand u t) = {u | s.lo u ≤ t ∧ t < s.hi u}.indicator (fun _ => s.m) := by
    funext u
    rw [s.rand_apply]
    by_cases h' : s.lo u ≤ t ∧ t < s.hi u
    · rw [ite_eq_left h', indicator_of_mem (show u ∈ {u | s.lo u ≤ t ∧ t < s.hi u} from h')]
    · rw [ite_eq_right h', indicator_of_notMem (show u ∉ {u | s.lo u ≤ t ∧ t < s.hi u} from h')]
  rw [heq, integral_indicator_const _ hS, smul_eq_mul, ← s.expect t hta htb, mul_comm]
  congr 1
  unfold unitLaw
  rw [measureReal_restrict_apply hS]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- A random interval is shorter than any delay exceeding the cell length. -/
theorem rand_mul_shift {d : ℝ} (hd : b - a < d) (u t : ℝ) :
    s.rand u t * s.rand u (t + d) = 0 := by
  rw [s.rand_apply, s.rand_apply]
  by_cases h1 : s.lo u ≤ t ∧ t < s.hi u
  · rw [ite_eq_right (fun h2 : s.lo u ≤ t + d ∧ t + d < s.hi u => by
      have := s.a_le_lo u; have := s.hi_le_b u; linarith [h1.1, h2.2]), mul_zero]
  · rw [ite_eq_right h1, zero_mul]

theorem integral_rand (u : ℝ) : ∫ t, s.rand u t = s.m * (s.hi u - s.lo u) := by
  unfold rand
  rw [integral_const_mul, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
    Real.volume_real_Ico_of_le (s.lo_le_hi u)]

theorem integrable_rand (u : ℝ) : Integrable (fun t => s.rand u t) := by
  unfold rand
  exact ((integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by simp [Real.volume_Ico]))).const_mul s.m

end CellSampler

end Sampler

section Fubini

/-- A measurable function on `Ω × ℝ`, bounded by `M` and supported in `Ω × [lo, hi]`, is
integrable for any finite measure on `Ω`. -/
theorem integrable_of_window {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : Ω × ℝ → ℝ} (hG : Measurable G) {M lo hi : ℝ}
    (hb : ∀ x, |G x| ≤ M) (hs : ∀ x, x.2 ∉ Icc lo hi → G x = 0) :
    Integrable G (μ.prod volume) := by
  have hset : MeasurableSet (univ ×ˢ Icc lo hi : Set (Ω × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hfin : (μ.prod volume) (univ ×ˢ Icc lo hi) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (by simp [Real.volume_Icc])
  have hint : Integrable ((univ ×ˢ Icc lo hi).indicator fun _ => M) (μ.prod volume) :=
    (integrable_indicator_iff hset).mpr (integrableOn_const hfin.ne)
  refine hint.mono' hG.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x.2 ∈ Icc lo hi
  · rw [indicator_of_mem (show x ∈ univ ×ˢ Icc lo hi from ⟨mem_univ _, hx⟩)]
    exact hb x
  · rw [hs x hx, abs_zero, indicator_of_notMem (show x ∉ univ ×ˢ Icc lo hi from fun h => hx h.2)]

end Fubini

end

end Shtukas.Stage3i
