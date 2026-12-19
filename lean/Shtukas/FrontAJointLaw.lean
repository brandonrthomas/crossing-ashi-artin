module

public import Shtukas.FrontARankGeometry

@[expose] public section

/-! Canonical bivariate rank measure, obtained by extending the joint upper tails.
    Only a *pair* of filtrations is represented, not an arbitrary family.
    The Stieltjes and Radon–Nikodym construction follows P/M96915:13–135 and
    P/M74361:14–115; moments follow P/M81603:119–173. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set
open ValuedLattice L2Filtration
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA

namespace MeasureConstruction
theorem exists_measure_tail {F : ℝ → ℝ} {M : ℝ} (anti : Antitone F)
    (left : ∀ a, ContinuousWithinAt F (Iic a) a) (top : Tendsto F atTop (𝓝 0)) (bdd : ∀ a, F a ≤ M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = F a := by
  have nonneg : ∀ a, 0 ≤ F a := fun a => anti.le_of_tendsto top a
  let f : StieltjesFunction ℝ :=
    { toFun := fun t => F (-t)
      mono' := fun s t h => anti (neg_le_neg h)
      right_continuous' := fun t =>
        (left (-t)).comp continuous_neg.continuousWithinAt fun s hs => neg_le_neg hs }
  have : IsFiniteMeasure f.measure := f.isFiniteMeasure_of_forall_abs_le (C := M) fun t => by
    change |F (-t)| ≤ M
    rw [abs_of_nonneg (nonneg (-t))]; exact bdd _
  refine ⟨f.measure.map Neg.neg, inferInstance, fun a => ?_⟩
  rw [map_measureReal_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici, Measure.real,
    f.measure_Iic (top.comp tendsto_neg_atBot_atTop), sub_zero]
  change (ENNReal.ofReal (F (- -a))).toReal = F a
  rw [neg_neg, ENNReal.toReal_ofReal (nonneg _)]

theorem realize_rational_tails {Ω : Type*} [MeasurableSpace Ω] {E : ℚ → Set Ω} (hE : ∀ q, MeasurableSet (E q)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ ∀ ω, (∀ q q', q ≤ q' → ω ∈ E q' → ω ∈ E q) → (∃ q, ω ∈ E q) → (∃ q, ω ∉ E q) →
      ∀ q : ℚ, (ω ∈ E q → q ≤ Y ω) ∧ (q < Y ω → ω ∈ E q) := by
  classical
  let Z : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ E q then ((q : ℝ) : EReal) else ⊥
  have mZ : Measurable Z := Measurable.iSup fun q => Measurable.ite (hE q) measurable_const measurable_const
  refine ⟨fun ω => (Z ω).toReal, mZ.ereal_toReal, fun ω anti ⟨q₀, h₀⟩ ⟨q₁, h₁⟩ q => ?_⟩
  have low : ∀ q : ℚ, ω ∈ E q → ((q : ℝ) : EReal) ≤ Z ω := fun q hq => le_iSup_of_le q (by rw [ite_eq_left hq])
  have high : ∀ q : ℚ, ω ∉ E q → Z ω ≤ ((q : ℝ) : EReal) := fun q hq => iSup_le fun q' => by
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Rat.cast_le.2 (le_of_not_ge fun l => hq (anti _ _ l h)))
    · exact bot_le
  have real : ((Z ω).toReal : EReal) = Z ω := EReal.coe_toReal
    ((high q₁ h₁).trans_lt (EReal.coe_lt_top _)).ne ((EReal.bot_lt_coe _).trans_le (low q₀ h₀)).ne'
  refine ⟨fun hq => EReal.coe_le_coe_iff.1 (real ▸ low q hq), fun hq => by_contra fun h => ?_⟩
  exact hq.not_ge (EReal.coe_le_coe_iff.1 (real ▸ high q h))

def unitInterval : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsFiniteMeasure unitInterval := by unfold unitInterval; infer_instance

theorem unitInterval_sublevel {c : ℝ≥0∞} (hc : c ≤ 1) : unitInterval {u | ENNReal.ofReal u < c} = c := by
  have fin : c ≠ ∞ := (hc.trans_lt ENNReal.one_lt_top).ne
  have le : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc
  have e : {u | ENNReal.ofReal u < c} ∩ Ioo 0 1 = Ioo 0 c.toReal := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, (ENNReal.ofReal_lt_iff_lt_toReal h.2.1.le fin).1 h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le fin).2 h.2, h.1, h.2.trans_le le⟩⟩
  rw [unitInterval, Measure.restrict_apply (measurableSet_lt (by fun_prop) measurable_const), e, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_toReal fin]

def densityRegion (m μ : Measure ℝ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 < m.rnDeriv μ p.1}

theorem measurable_densityRegion (m μ : Measure ℝ) : MeasurableSet (densityRegion m μ) :=
  measurableSet_lt (by fun_prop) ((m.measurable_rnDeriv μ).comp measurable_fst)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem prod_densityRegion {m : Measure ℝ} (h : m ≤ μ) {A : Set ℝ} (hA : MeasurableSet A) :
    μ.prod unitInterval (A ×ˢ univ ∩ densityRegion m μ) = m A := by
  have := isFiniteMeasure_of_le μ h
  rw [Measure.prod_apply ((hA.prod .univ).inter (measurable_densityRegion m μ)),
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h) A, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with a ha
  by_cases haA : a ∈ A
  · rw [indicator_of_mem haA, ← unitInterval_sublevel ha]
    congr 1
    ext u
    simp [densityRegion, haA]
  · rw [indicator_of_notMem haA]
    simp [haA, preimage]

theorem ae_densityRegion_mono {m m' : Measure ℝ} (h : m ≤ m') (h' : m' ≤ μ) :
    ∀ᵐ p ∂μ.prod unitInterval, p ∈ densityRegion m μ → p ∈ densityRegion m' μ := by
  have := isFiniteMeasure_of_le μ h'
  have := isFiniteMeasure_of_le m' h
  have le : m.rnDeriv μ ≤ᵐ[μ] m'.rnDeriv μ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (m.measurable_rnDeriv μ) fun s _ _ => by
      rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h.trans h')),
        Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h')]
      exact h s
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae le] with p hp hm using lt_of_lt_of_le hm hp

theorem joint_from_slices {m : ℝ → Measure ℝ} (le : ∀ b, m b ≤ μ) (anti : Antitone m)
    (low : ∀ t, (∀ b, m b univ ≤ t) → μ univ ≤ t) (high : ∀ t, (∀ b, t ≤ m b univ) → t = 0) :
    ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ ∀ A, MeasurableSet A → ∀ b,
      m b A ≤ ν (A ×ˢ Ici b) ∧ ∀ c < b, ν (A ×ˢ Ici b) ≤ m c A := by
  set P := μ.prod unitInterval
  let E : ℚ → Set (ℝ × ℝ) := fun q => densityRegion (m q) μ
  have hE : ∀ q, MeasurableSet (E q) := fun q => measurable_densityRegion _ _
  have hP : ∀ q, P (E q) = m q univ := fun q => by simpa using prod_densityRegion (le q) .univ
  obtain ⟨Y, hYm, hY⟩ := realize_rational_tails hE
  have dec : ∀ᵐ p ∂P, ∀ q q', q ≤ q' → p ∈ E q' → p ∈ E q := by
    simp only [ae_all_iff]
    exact fun q q' h => ae_densityRegion_mono (anti (Rat.cast_le.2 h)) (le q)
  have some : ∀ᵐ p ∂P, ∃ q, p ∈ E q := by
    have full : P univ ≤ P (⋃ q, E q) := by
      have : P univ = μ univ := by simp [P, ← univ_prod_univ, unitInterval]
      refine this.le.trans (low _ fun b => ?_)
      obtain ⟨q, hq⟩ := exists_rat_lt b
      exact (anti hq.le univ).trans ((hP q).ge.trans (measure_mono (subset_iUnion E q)))
    have := (ae_eq_univ_iff_measure_eq (.iUnion fun q => (hE q).nullMeasurableSet)).2
      (le_antisymm (measure_mono (subset_univ _)) full)
    filter_upwards [this] with p hp using mem_iUnion.1 (hp.mpr (mem_univ p) : p ∈ ⋃ q, E q)
  have none : ∀ᵐ p ∂P, ∃ q, p ∉ E q := by
    have null : P (⋂ q, E q) = 0 := high _ fun b => by
      obtain ⟨q, hq⟩ := exists_rat_gt b
      exact (measure_mono (iInter_subset E q)).trans ((hP q).le.trans (anti hq.le univ))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with p hp using by simpa using hp
  have good : ∀ᵐ p ∂P, ∀ q : ℚ, (p ∈ E q → q ≤ Y p) ∧ (q < Y p → p ∈ E q) := by
    filter_upwards [dec, some, none] with p h₁ h₂ h₃ using hY p h₁ h₂ h₃
  have hpair : Measurable fun p : ℝ × ℝ => (p.1, Y p) := measurable_fst.prodMk hYm
  refine ⟨P.map fun p => (p.1, Y p), inferInstance, fun A hA b => ?_⟩
  rw [Measure.map_apply hpair (hA.prod measurableSet_Ici)]
  constructor
  ·
    obtain ⟨u, mono, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto b
    let S : ℕ → Set (ℝ × ℝ) := fun n => (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici (u n : ℝ))
    have inter : (fun p => (p.1, Y p)) ⁻¹' (A ×ˢ Ici b) = ⋂ n, S n := by
      ext p
      simp only [S, mem_preimage, mem_prod, mem_Ici, mem_iInter]
      exact ⟨fun h n => ⟨h.1, (lt n).le.trans h.2⟩, fun h => ⟨(h 0).1, le_of_tendsto' lim fun n => (h n).2⟩⟩
    have dec : Antitone S := fun i j h =>
      preimage_mono (prod_mono le_rfl (Ici_subset_Ici.2 (Rat.cast_le.2 (mono.monotone h))))
    rw [inter, dec.measure_iInter (fun n => (hpair (hA.prod measurableSet_Ici)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => (anti (lt n).le A).trans ((prod_densityRegion (le _) hA).ge.trans (measure_mono_ae ?_))
    filter_upwards [good] with p hp h using ⟨h.1.1, (hp (u n)).1 h.2⟩
  · intro c hc
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
    refine le_trans (measure_mono_ae ?_) ((prod_densityRegion (le q) hA).le.trans (anti hq.le A))
    filter_upwards [good] with p hp h using ⟨⟨h.1, trivial⟩, (hp q).2 (hq'.trans_le h.2)⟩

end MeasureConstruction

open MeasureConstruction
variable {L : Type*} [CompleteValuedLattice L]

theorem antitone_sliceVal (S : L) (x : L2Filtration L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => val_mono (inf_le_inf_left S (x.anti h))

theorem exists_val_lt_left (x : L2Filtration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := nonempty_Iio_subtype
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b :=
    Antitone.directed_ge fun b c h => x.anti (Subtype.coe_le_coe.2 h)
  have hg := val_iInf_isGLB dir
  rw [iInf_subtype'', ← x.left] at hg
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := hg.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩

theorem sliceVal_left (S : L) (x : L2Filtration L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with b hb using ht.trans_le (antitone_sliceVal S x hb)
  · obtain ⟨c, hc, lt⟩ := exists_val_lt_left x a (sub_pos.2 ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc)] with b hb
    linarith [antitone_sliceVal S x hb, val_inf_diff_le S (x.anti hc.le)]

theorem sliceVal_atTop (S : L) (x : L2Filtration L) : Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have lim := val_tendsto_iInf x.anti
  rw [x.bot, CompleteValuedLattice.val_bot] at lim
  exact squeeze_zero (fun _ => val_nonneg' _) (fun _ => val_mono inf_le_right) lim

theorem sliceVal_atBot (S : L) (x : L2Filtration L) : Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have lim := val_tendsto_iSup (a := fun a : ℝᵒᵈ => x.step (OrderDual.ofDual a)) fun _ _ h => x.anti h
  have lim' : Tendsto (fun a => val (x.step a)) atBot (𝓝 (val (⊤ : L))) := x.top ▸ lim
  have low : Tendsto (fun a => val S - (val (⊤ : L) - val (x.step a))) atBot (𝓝 (val S)) := by
    simpa using (lim'.const_sub (val (⊤ : L))).const_sub (val S)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun a => ?_) fun a => val_mono inf_le_left
  have := val_inf_diff_le S (le_top : x.step a ≤ ⊤)
  rw [inf_top_eq] at this
  dsimp only
  linarith

theorem exists_slice_diff (x : L2Filtration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  refine exists_measure_tail (M := totalMass L) (fun a b hab => ?_)
    (fun a => (sliceVal_left S x a).sub (sliceVal_left T x a))
    (by simpa using (sliceVal_atTop S x).sub (sliceVal_atTop T x)) fun a => ?_
  · have mod := modular (S ⊓ x.step b) (T ⊓ x.step a)
    have meet : S ⊓ x.step b ⊓ (T ⊓ x.step a) = T ⊓ x.step b := by
      rw [inf_inf_inf_comm, inf_eq_right.2 h, inf_eq_left.2 (x.anti hab)]
    have join : val (S ⊓ x.step b ⊔ T ⊓ x.step a) ≤ val (S ⊓ x.step a) :=
      val_mono (sup_le (inf_le_inf_left S (x.anti hab)) (inf_le_inf_right _ h))
    rw [meet] at mod
    linarith
  · linarith [val_le_totalMass (S ⊓ x.step a), val_nonneg' (T ⊓ x.step a)]

def slice (x : L2Filtration L) (S : L) : Measure ℝ := (exists_slice_diff x (bot_le : ⊥ ≤ S)).choose

instance (x : L2Filtration L) (S : L) : IsFiniteMeasure (slice x S) := (exists_slice_diff x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_tail (x : L2Filtration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  rw [slice, (exists_slice_diff x (bot_le : ⊥ ≤ S)).choose_spec.2, bot_inf_eq, CompleteValuedLattice.val_bot, sub_zero]

theorem slice_mono (x : L2Filtration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, _, hρ⟩ := exists_slice_diff x h
  have : slice x S = slice x T + ρ := Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 <| by
    rw [measureReal_add_apply, hρ, slice_tail, slice_tail, add_sub_cancel]
  exact this ▸ Measure.le_add_right le_rfl

theorem slice_total (x : L2Filtration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  have lim := tendsto_measure_Ici_atBot (slice x S)
  simp only [← ofReal_measureReal (measure_ne_top (slice x S) (Ici _)), slice_tail] at lim
  exact tendsto_nhds_unique lim (ENNReal.tendsto_ofReal (sliceVal_atBot S x))

theorem exists_jointLaw (x y : L2Filtration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  obtain ⟨ν, _, hν⟩ := joint_from_slices (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun b => slice_mono x le_top) (fun b c h => slice_mono x (y.anti h))
    (fun t ht => by
      simp only [slice_total] at ht ⊢
      simpa only [top_inf_eq] using
        le_of_tendsto' (ENNReal.tendsto_ofReal (sliceVal_atBot ⊤ y)) (by simpa only [top_inf_eq] using ht))
    (fun t ht => by
      simp only [slice_total] at ht
      simpa using
        ge_of_tendsto' (ENNReal.tendsto_ofReal (sliceVal_atTop ⊤ y)) (by simpa only [top_inf_eq] using ht))
  refine ⟨ν, ‹_›, fun a b => ?_⟩
  obtain ⟨low, high⟩ := hν (Ici a) measurableSet_Ici b
  have read : ∀ c, (slice x (y.step c)).real (Ici a) = val (x.step a ⊓ y.step c) := fun c => by
    rw [slice_tail, inf_comm]
  refine le_antisymm ?_ ((read b).ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) low))
  refine ge_of_tendsto ((sliceVal_left (x.step a) y b).mono Iio_subset_Iic_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (high c hc)).trans (read c).le

/-- The finite measure whose upper quadrants record ranks of cut intersections. -/
def jointLaw (x y : L2Filtration L) : Measure (ℝ × ℝ) := (exists_jointLaw x y).choose

def marginal (x : L2Filtration L) : Measure ℝ := (jointLaw x x).map Prod.fst

instance (x y : L2Filtration L) : IsFiniteMeasure (jointLaw x y) := (exists_jointLaw x y).choose_spec.1
instance (x : L2Filtration L) : IsFiniteMeasure (marginal x) := by unfold marginal; infer_instance
theorem jointLaw_quadrant (x y : L2Filtration L) (a b : ℝ) : (jointLaw x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_jointLaw x y).choose_spec.2 a b

theorem negativeNat_val (y : L2Filtration L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (totalMass L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := ValuedLattice.up _ mono ⟨totalMass L, by rintro _ ⟨n, rfl⟩; exact val_le_totalMass _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem negativeNat_sliceVal (S : L) (y : L2Filtration L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - totalMass L) atTop (𝓝 (val S)) := by
    simpa using ((negativeNat_val y).const_add (val S)).sub_const (totalMass L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => val_mono inf_le_left
  have := modular S (y.step (-n))
  have := val_le_totalMass (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem finiteMeasure_ext_quadrants {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem jointLaw_ext (x y : L2Filtration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointLaw x y = μ :=
  finiteMeasure_ext_quadrants fun a b => by rw [jointLaw_quadrant, h]

theorem jointLaw_swap (x y : L2Filtration L) : jointLaw y x = (jointLaw x y).map Prod.swap :=
  jointLaw_ext _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      jointLaw_quadrant, inf_comm]

private theorem tendsto_measureReal_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem iUnion_Ici_neg_nat : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem mono_Ici_neg_nat : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem jointLaw_fst_tail (x y : L2Filtration L) (a : ℝ) : (jointLaw x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_measureReal_iUnion (jointLaw x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (mono_Ici_neg_nat h)
  rw [← prod_iUnion, iUnion_Ici_neg_nat] at lim
  simp only [jointLaw_quadrant] at lim
  exact tendsto_nhds_unique lim (negativeNat_sliceVal _ y)

theorem jointLaw_snd_tail (x y : L2Filtration L) (b : ℝ) : (jointLaw x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [jointLaw_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, jointLaw_fst_tail]

private theorem mapped_fst_tail (x y : L2Filtration L) (a : ℝ) : ((jointLaw x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, jointLaw_fst_tail]

theorem marginal_tail (x : L2Filtration L) (a : ℝ) : (marginal x).real (Ici a) = val (x.step a) := mapped_fst_tail x x a

theorem marginal_total (x : L2Filtration L) : (marginal x).real univ = totalMass L := by
  have lim := tendsto_measureReal_iUnion (marginal x) mono_Ici_neg_nat
  rw [iUnion_Ici_neg_nat] at lim
  simp only [marginal_tail] at lim
  exact tendsto_nhds_unique lim (negativeNat_val x)

theorem marginal_ext (x : L2Filtration L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    (marginal x) = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [marginal_tail, h])

theorem jointLaw_fst (x y : L2Filtration L) : (jointLaw x y).map Prod.fst = (marginal x) := (marginal_ext x (mapped_fst_tail x y)).symm

theorem jointLaw_snd (x y : L2Filtration L) : (jointLaw x y).map Prod.snd = (marginal y) := by
  rw [jointLaw_swap y x, Measure.map_map measurable_snd measurable_swap]
  exact jointLaw_fst y x

theorem jointLaw_total (x y : L2Filtration L) : (jointLaw x y).real univ = totalMass L := by
  rw [← marginal_total x, ← jointLaw_fst x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem marginal_lt (x : L2Filtration L) (a : ℝ) : (marginal x).real (Iio a) = totalMass L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, marginal_total, marginal_tail]

private theorem second_moment_tail_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_two_of_rpow {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem marginal_memLp (x : L2Filtration L) : MemLp (fun a : ℝ => a) 2 (marginal x) := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 (marginal x) := by
    refine memLp_two_of_rpow m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (second_moment_tail_lt_top x.intPos fun t ht => ?_)
    rw [← marginal_tail]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 (marginal x) := by
    refine memLp_two_of_rpow m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (totalMass L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.intNeg
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (second_moment_tail_lt_top int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← marginal_lt, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem fst_memLp (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (jointLaw x y) := by
  have := marginal_memLp x
  rw [← jointLaw_fst x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem snd_memLp (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (jointLaw x y) := by
  have := marginal_memLp y
  rw [← jointLaw_snd x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end Shtukas.FrontA
