module

public import Shtukas.FrontAJointLaw

@[expose] public section

/-! The cut sum before its identification with the metric box. Two-chain rectangle
    calculus: P/M73108:15–108 and P/M02502:17–76,94–144. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set
open ValuedLattice L2Filtration
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA
variable {L : Type*} [CompleteValuedLattice L]

/-- Left regularization of the lattice join along the line of slope −1. -/
def sumStep (x y : L2Filtration L) (c : ℝ) : L :=
  ⨅ d ∈ Iio c, ⨆ a, x.step a ⊓ y.step (d - a)

theorem sumStep_anti (x y : L2Filtration L) : Antitone (sumStep x y) :=
  fun _ _ h => biInf_mono fun _ h' => (mem_Iio.mp h').trans_le h

theorem sumStep_left (x y : L2Filtration L) (c : ℝ) : sumStep x y c = ⨅ b ∈ Iio c, sumStep x y b := by
  refine le_antisymm (le_iInf₂ fun b hb => sumStep_anti x y hb.le) (le_iInf₂ fun d hd => ?_)
  obtain ⟨b,hdb,hbc⟩ := exists_between (mem_Iio.mp hd)
  exact iInf₂_le_of_le b hbc (iInf₂_le d hdb)

theorem sumStep_lower (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ sumStep x y (a+b) := by
  refine le_iInf₂ fun d hd => le_iSup_of_le a (inf_le_inf_left _ (y.anti ?_))
  linarith [mem_Iio.mp hd]

theorem sumStep_upper (x y : L2Filtration L) {a b c : ℝ} (h : a+b < c) :
    sumStep x y c ≤ x.step a ⊔ y.step b := by
  refine iInf₂_le_of_le (a+b) h (iSup_le fun t => ?_)
  rcases le_total a t with ha|ha
  · exact inf_le_left.trans ((x.anti ha).trans le_sup_left)
  · exact inf_le_right.trans ((y.anti (by linarith)).trans le_sup_right)

private theorem sumStep_pos_le (x y : L2Filtration L) {a : ℝ} (ha : 0 < a) :
    val (sumStep x y a) ≤ val ((smul 4 x).step a) + val ((smul 4 y).step a) := by
  rw [smul_step (by norm_num : (4 : ℝ≥0) ≠ 0), smul_step (by norm_num : (4 : ℝ≥0) ≠ 0)]
  push_cast
  have h := val_mono (sumStep_upper (a := a/4) (b := a/4) x y (by linarith : a/4+a/4 < a))
  linarith [modular (x.step (a/4)) (y.step (a/4)), val_nonneg' (x.step (a/4) ⊓ y.step (a/4))]

private theorem sumStep_neg_le (x y : L2Filtration L) (a : ℝ) :
    totalMass L - val (sumStep x y a) ≤
      (totalMass L - val ((smul 2 x).step a)) + (totalMass L - val ((smul 2 y).step a)) := by
  rw [smul_step (by norm_num : (2 : ℝ≥0) ≠ 0), smul_step (by norm_num : (2 : ℝ≥0) ≠ 0)]
  push_cast
  have h := val_mono (sumStep_lower x y (a/2) (a/2))
  rw [show a/2 + a/2 = a by ring] at h
  linarith [modular (x.step (a/2)) (y.step (a/2)), val_le_totalMass (x.step (a/2) ⊔ y.step (a/2))]

theorem sumStep_valid (x y : L2Filtration L) : IsL2Filtration (sumStep x y) := by
  refine ⟨sumStep_anti x y, sumStep_left x y, ?_, ?_, ?_, ?_⟩
  · have h (u : L2Filtration L) : Tendsto (fun a => totalMass L - val (u.step a)) atBot (𝓝 0) := by
      simpa [totalMass] using (sliceVal_atBot ⊤ u).const_sub (totalMass L)
    have lim := (h (smul 2 x)).add (h (smul 2 y))
    rw [add_zero] at lim
    refine (eq_of_le_of_val_ge le_top ?_)
    have hb := ge_of_tendsto' lim fun a => (sub_le_sub_left (val_mono (le_iSup (sumStep x y) a)) _).trans
      (sumStep_neg_le x y a)
    exact sub_nonpos.mp hb
  · have h (u : L2Filtration L) : Tendsto (fun a => val (u.step a)) atTop (𝓝 0) := by
      simpa using sliceVal_atTop ⊤ u
    have lim := (h (smul 4 x)).add (h (smul 4 y))
    rw [add_zero] at lim
    refine (eq_of_le_of_val_ge bot_le ?_).symm
    rw [CompleteValuedLattice.val_bot]
    exact ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun a ha =>
      (val_mono (iInf_le (sumStep x y) a)).trans (sumStep_pos_le x y ha))
  · refine Integrable.mono' ((smul 4 x).intPos.add (smul 4 y).intPos)
      (measurable_id.mul (val_mono.comp_antitone (sumStep_anti x y)).measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ha.le (val_nonneg' _))]
    simpa [Pi.add_apply, mul_add] using mul_le_mul_of_nonneg_left (sumStep_pos_le x y ha) ha.le
  · refine Integrable.mono' (((smul 2 x).intNeg.add (smul 2 y).intNeg).neg)
      (measurable_id.mul (measurable_const.sub (val_mono.comp_antitone (sumStep_anti x y)).measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (sub_nonneg.mpr (val_le_totalMass _)))]
    simpa [Pi.add_apply, Pi.neg_apply, mul_add, neg_mul, add_comm] using
      mul_le_mul_of_nonneg_left (sumStep_neg_le x y a) (neg_nonneg.mpr ha.le)

def cutSum (x y : L2Filtration L) : L2Filtration L := ofValid _ (sumStep_valid x y)

theorem cutSum_step (x y : L2Filtration L) (c : ℝ) : (cutSum x y).step c = sumStep x y c := rfl

theorem cutSum_comm (x y : L2Filtration L) : cutSum x y = cutSum y x := by
  ext c
  simp only [cutSum_step,sumStep]
  congr 1; funext d; congr 1; funext hd
  refine le_antisymm (iSup_le fun a => le_iSup_of_le (d-a) ?_) (iSup_le fun a => le_iSup_of_le (d-a) ?_)
  · rw [sub_sub_cancel,inf_comm]
  · rw [sub_sub_cancel,inf_comm]

def cutBot (x : L2Filtration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem cutBot_bot (x : L2Filtration L) : cutBot x ⊥ = ⊤ := rfl
@[simp] theorem cutBot_coe (x : L2Filtration L) (a : ℝ) : cutBot x a = x.step a := rfl
theorem cutBot_anti (x : L2Filtration L) : Antitone (cutBot x) := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def upperRay (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem upperRay_bot : upperRay ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem upperRay_coe (a : ℝ) : upperRay a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem upperRay_max (a b : WithBot ℝ) : upperRay (max a b) = upperRay a ∩ upperRay b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurable_upperRay (a : WithBot ℝ) : MeasurableSet (upperRay a) := by
  induction a <;> simp

abbrev Corner := WithBot ℝ × WithBot ℝ
def upperBox (p : Corner) : Set (ℝ × ℝ) := upperRay p.1 ×ˢ upperRay p.2
def cornerCut (x y : L2Filtration L) (p : Corner) : L := cutBot x p.1 ⊓ cutBot y p.2

theorem measurable_upperBox (p : Corner) : MeasurableSet (upperBox p) := (measurable_upperRay _).prod (measurable_upperRay _)
theorem upperBox_sup (p q : Corner) : upperBox (p ⊔ q) = upperBox p ∩ upperBox q := by
  rw [upperBox, upperBox, upperBox, prod_inter_prod, ← upperRay_max, ← upperRay_max]; rfl
theorem jointLaw_upperBox (x y : L2Filtration L) (p : Corner) : (jointLaw x y).real (upperBox p) = val (cornerCut x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [upperBox, cornerCut, upperRay_bot, upperRay_coe, cutBot_bot, cutBot_coe, inf_top_eq,
    top_inf_eq, jointLaw_quadrant, jointLaw_fst_tail, jointLaw_snd_tail]
  rw [univ_prod_univ, jointLaw_total, totalMass]

theorem cornerCut_sup_inf (x y : L2Filtration L) (s t : Finset Corner) :
    s.sup (cornerCut x y) ⊓ t.sup (cornerCut x y) = (s ×ˢ t).sup fun q => cornerCut x y (q.1 ⊔ q.2) := by
  let inst := modular_of_strict_val (L := L)
  exact @Rectangles.sup_inf_sup L _ _ _ _ inst _ _ _ _ (cutBot_anti x) (cutBot_anti y) s t

theorem val_finiteUnion (x y : L2Filtration L) {J : Type*} (s : Finset J) (p : J → Corner) :
    val (s.sup fun j => cornerCut x y (p j)) = (jointLaw x y).real (⋃ j ∈ s, upperBox (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => cornerCut x y (p i)) ⊓ cornerCut x y (p j) = s.sup fun i => cornerCut x y (p i ⊔ p j) := by
      have := cornerCut_sup_inf x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, upperBox (p i)) ∩ upperBox (p j) = ⋃ i ∈ s, upperBox (p i ⊔ p j) := by
      simp only [upperBox_sup, iUnion_inter]
    have h₁ := modular (s.sup fun i => cornerCut x y (p i)) (cornerCut x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointLaw x y) (s := ⋃ i ∈ s, upperBox (p i)) (measurable_upperBox (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← jointLaw_upperBox] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def UpperUnion (x y : L2Filtration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset Corner, U = s.sup (cornerCut x y) ∧ A = ⋃ p ∈ s, upperBox p

namespace UpperUnion
variable {x y : L2Filtration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem empty : UpperUnion x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem single (p : Corner) : UpperUnion x y (cornerCut x y p) (upperBox p) := ⟨{p}, by simp, by simp⟩
theorem top : UpperUnion x y ⊤ univ := by simpa [cornerCut, upperBox] using single (x := x) (y := y) (⊥, ⊥)
theorem union (h : UpperUnion x y U A) (h' : UpperUnion x y V B) : UpperUnion x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem inter (h : UpperUnion x y U A) (h' : UpperUnion x y V B) : UpperUnion x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [cornerCut_sup_inf, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [upperBox_sup, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem val_eq (h : UpperUnion x y U A) : val U = (jointLaw x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact val_finiteUnion x y s id
theorem measurableSet (h : UpperUnion x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurable_upperBox p
theorem mem_sublattice (h : UpperUnion x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : L2Filtration L, (∀ a, z.step a ∈ 𝒜) → ∀ a, cutBot z a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end UpperUnion

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem val_iUnion_of_monotone (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (val_tendsto_iSup hu)

theorem val_iInter_of_antitone (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (val_tendsto_iInf hu)
end Limits

variable (x y : L2Filtration L)

theorem val_countableUnion {ι : Type*} [Countable ι] (f : ι → Corner) :
    (jointLaw x y).real (⋃ i, upperBox (f i)) = val (⨆ i, cornerCut x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine val_iUnion_of_monotone (fun _ _ h => biUnion_subset_biUnion_left h) (fun _ _ h => biSup_mono h) fun s => ?_
  rw [← val_finiteUnion, Finset.sup_eq_iSup]

theorem val_inter_countableUnion {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → Corner) (g : κ → Corner) :
    (jointLaw x y).real ((⋃ i, upperBox (f i)) ∩ ⋃ j, upperBox (g j)) =
      val ((⨆ i, cornerCut x y (f i)) ⊓ ⨆ j, cornerCut x y (g j)) := by
  have hm := measureReal_union_add_inter (μ := jointLaw x y) (s := ⋃ i, upperBox (f i)) (t := ⋃ j, upperBox (g j))
    (.iUnion fun _ => measurable_upperBox _)
  have hv := modular (⨆ i, cornerCut x y (f i)) (⨆ j, cornerCut x y (g j))
  have both := val_countableUnion x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, val_countableUnion, val_countableUnion] at hm
  linarith

def xyCut (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

theorem xyCut_anti : Antitone (xyCut x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

def RationalAbove (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (RationalAbove c) := Subtype.countable

def RationalAbove.realPair {c : ℝ} (q : RationalAbove c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rat_below_pair {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalAbove c, q.realPair ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem iUnion_sum_above (c : ℝ) : ⋃ q : RationalAbove c, Ici q.realPair = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), exists_rat_below_pair⟩

def openSumCut (c : ℝ) : L := ⨆ q : RationalAbove c, xyCut x y q.realPair

theorem le_openSumCut {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : xyCut x y p ≤ openSumCut x y c :=
  (exists_rat_below_pair h).elim fun q hq => le_iSup_of_le q (xyCut_anti x y hq)

theorem openSumCut_anti : Antitone (openSumCut x y) := fun _ _ h => iSup_le fun q => le_openSumCut x y (h.trans_lt q.2)

theorem val_fst_inter_sum (a c : ℝ) :
    (jointLaw x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ openSumCut x y c) := by
  have ha : (⋃ _ : Unit, upperBox (a, ⊥)) = {p : ℝ × ℝ | a ≤ p.1} := by
    ext p; simp [upperBox]
  have hc : (⋃ q : RationalAbove c, upperBox ((q.realPair.1 : WithBot ℝ), (q.realPair.2 : WithBot ℝ))) =
      {p : ℝ × ℝ | c < p.1 + p.2} := by
    rw [← iUnion_sum_above c]; simp [upperBox, Ici_prod_Ici]
  rw [← ha, ← hc, val_inter_countableUnion]
  simp [cornerCut,openSumCut,xyCut]

theorem cutSum_step_rational (c : ℝ) : (cutSum x y).step c = ⨅ c' : Iio c, openSumCut x y c' := by
  rw [cutSum_step, sumStep, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => le_openSumCut x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.realPair.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem jointLaw_left_cutSum : jointLaw x (cutSum x y) = (jointLaw x y).map fun p => (p.1, p.1 + p.2) :=
  jointLaw_ext _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), cutSum_step_rational, inf_iInf,
      ← val_iInter_of_antitone (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (openSumCut_anti x y (Subtype.coe_le_coe.2 l))) fun c' => val_fst_inter_sum x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem marginal_cutSum : marginal (cutSum x y) = (jointLaw x y).map fun p => p.1 + p.2 := by
  rw [← jointLaw_snd x (cutSum x y), jointLaw_left_cutSum, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end Shtukas.FrontA
