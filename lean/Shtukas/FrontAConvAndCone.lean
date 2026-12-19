module

public import Shtukas.FrontAMetricCN
public import Shtukas.FrontABoxCutsUncond

@[expose] public section

/-! Cone forcing for signed lifts, disjoint-generated blocks, and the full
    bivariate box convolution formula. P/M23182:14–190. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set
open ValuedLattice L2Filtration PartitionFiltration
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace Shtukas.FrontA

section SignedLift
open Pruning (scale_of_chain)
open Pruning.Lifts (signed compatible_shift lift_zero shift_quantile)
open Pruning.Xor (stepLocal quantile_pos)

variable {K : Type} [Field K] {M : RankedModuleSpace.{0} K}
  {F : PartitionFiltration GridAlphabet → M.F}

theorem fullBlock_compatible {I : Finset GridAlphabet} {x : PartitionFiltration GridAlphabet}
    (hx : IsLocal x I) : Compatible I (ofPartition (blockKer I)) x := by
  refine ⟨stepLocal le_rfl,hx,fun a b => ?_⟩
  simp only [withBlock, ofPartition]
  split_ifs <;> simp

theorem lift_of_chain (chain : GramLaw IsAdmissible F) (ϱ : ℝ≥0) {I : Finset GridAlphabet}
    {x : PartitionFiltration GridAlphabet} (hx : IsLocal x I) :
    F (x.lift ϱ I) = box (smul ϱ (F (ofPartition (blockKer I)))) (F x) := by
  let u := ofPartition (blockKer I)
  let z := x.lift ϱ I
  have hu := (fullBlock_compatible hx).1
  have hz : IsLocal z I := signed hx _
  have hux : Compatible I u x := fullBlock_compatible hx
  have huz : Compatible I u z := fullBlock_compatible hz
  have hzx : Compatible I z x := by
    simpa only [lift_zero hx] using compatible_shift (compatible_self hx) (ϱ : ℝ) 0
  have p (r : ℝ) (hr : r ∈ Ioc 0 (entropyFull I)) : z.quantile I r = x.quantile I r + ϱ := shift_quantile hx _ _ hr
  have o (r : ℝ) (hr : r ∈ Ioc 0 (entropyFull I)) : u.quantile I r = 1 := by
    simp [u,quantile_pos I le_rfl hr,hr.2]
  let H := entropyFull I
  have hb : 0 ≤ H := blockEntropy_nonneg _ _
  have i (a b : PartitionFiltration GridAlphabet) (ha : IsLocal a I) (hb' : IsLocal b I) :
      IntegrableOn (fun h => a.quantile I h * b.quantile I h) (Ioc 0 H) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (gram_product_integrable ha hb')
  have g (a b : PartitionFiltration GridAlphabet) :
      gram I a b = ∫ h in Ioc 0 H, a.quantile I h * b.quantile I h := intervalIntegral.integral_of_le hb
  refine Pruning.Normal.force _ _ filtrationConeRules ?_ ?_
  · rw [pairMoment_smul, pairMoment_comm (smul ϱ (F u)) (F x)]
    -- Cross term with the scaled full block, then on-flag Gram formulae.
    rw [pairMoment_smul_right, pairMoment_comm (F x) (F u),
      compatible_pairMoment chain (compatible_self hz), compatible_pairMoment chain (compatible_self hu),
      compatible_pairMoment chain (compatible_self hx), compatible_pairMoment chain hux]
    simp only [g]
    rw [← integral_const_mul, ← integral_add ((i u u hu hu).const_mul _) (i x x hx hx)]
    have hab : IntegrableOn (fun r => ((ϱ : ℝ)*(ϱ : ℝ))*(u.quantile I r*u.quantile I r) +
        x.quantile I r*x.quantile I r) (Ioc 0 H) := ((i u u hu hu).const_mul _).add (i x x hx hx)
    rw [show 2 * ((ϱ : ℝ) * ∫ h in Ioc 0 H, u.quantile I h * x.quantile I h) =
      (2*(ϱ : ℝ)) * ∫ h in Ioc 0 H, u.quantile I h * x.quantile I h by ring, ← integral_const_mul,
      ← integral_add hab ((i u x hu hx).const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by simp only [p r hr,o r hr]; ring
  · rw [pairMoment_smul_right, pairMoment_comm (F z) (F u), compatible_pairMoment chain huz,
      compatible_pairMoment chain (compatible_self hz), compatible_pairMoment chain hzx]
    simp only [g]
    rw [← integral_const_mul, ← integral_add ((i u z hu hz).const_mul _) (i z x hz hx)]
    apply le_of_eq
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by simp only [p r hr,o r hr]; ring
end SignedLift

section Convolution
variable {L : Type*} [CompleteValuedLattice L]

theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have hm := modular (u ⊓ a) (u ⊓ b)
  have hl := val_mono (le_inf_sup (a := u) (b := a) (c := b))
  rw [← inf_inf_distrib_left] at hm
  linarith

theorem marginal_box (x y : L2Filtration L) : marginal (box x y) = (jointLaw x y).map fun p => p.1 + p.2 := by
  rw [box_eq_cutSum,marginal_cutSum]

theorem box_lower (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (box x y).step (a + b) := by
  rw [box_eq_cutSum, cutSum_step]; exact sumStep_lower x y a b

open scoped Shtukas.AlpogeCore.Stage3.L2Filtration

theorem le_measureReal_iInter {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (hmeas : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem measureReal_iUnion_le {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem eq_of_marginals_and_upper_bounds {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine finiteMeasure_ext_quadrants fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (le_measureReal_iInter (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (le_measureReal_iInter (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have hu : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := hu μ
  have h₂ := hu ν
  rw [fst, snd] at h₁
  linarith

structure IndependentSublattices {L : Type*} [CompleteValuedLattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace IndependentSublattices
variable {L : Type*} [CompleteValuedLattice L] {𝒜 ℬ : Sublattice L} (h : IndependentSublattices 𝒜 ℬ)
include h

theorem mixed_distrib {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (eq_of_le_of_val_ge (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := modular (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (modular U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : L2Filtration L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem joint_eq_prod : jointLaw y z = (marginal y).prod (marginal z) :=
  jointLaw_ext y z fun a b => by rw [measureReal_prod_prod, marginal_tail, marginal_tail, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem finite_rectangle_bound {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, UpperUnion y y' (U j) (A j))
    (hV : ∀ j, UpperUnion z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ Vplus Vminus : L}
    {A₀ Bplus Bminus : Set (ℝ × ℝ)} (h₀ : UpperUnion y y' U₀ A₀) (hp : UpperUnion z z' Vplus Bplus) (hm : UpperUnion z z' Vminus Bminus)
    (hbase : U₀ ⊓ Vplus ≤ W) :
    ((jointLaw y y').prod (jointLaw z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (Bplus \ Bminus)) ≤
      rel (W ⊓ Vplus) Vminus := by
  classical
  have hmemA : ∀ {U A}, UpperUnion y y' U A → U ∈ 𝒜 := fun k => k.mem_sublattice h.bot h.top hy hy'
  have hmemB : ∀ {V B}, UpperUnion z z' V B → V ∈ ℬ := fun k => k.mem_sublattice h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ Vplus Vminus A₀ Bplus Bminus with
  | empty =>
    refine le_trans (le_of_eq ?_) (rel_mono_left (le_inf hbase inf_le_right) Vminus)
    have split := measureReal_inter_add_sdiff (μ := jointLaw z z') (s := Bplus) hm.measurableSet (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (hmemA h₀) _ (hmemB hp), h.mul _ (hmemA h₀) _ (hmemB (hp.inter hm)), h₀.val_eq,
      hp.val_eq, (hp.inter hm).val_eq, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.union (hU j)) (hp.inter (hV j)) hm
      ((h.mixed_distrib (hmemA h₀) (hmemA (hU j)) (hmemB (hp.inter (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans hbase)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have outside := ih hW' h₀ hp (hm.union (hV j)) hbase
    have hsuper := val_inf_supermodular (W ⊓ Vplus) Vminus (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside outside).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (Vplus ⊓ V j) ⊓ Vminus = W ⊓ Vplus ⊓ (Vminus ⊓ V j) by ac_rfl, ← inf_assoc W Vplus (V j)]
      linarith

theorem countable_rectangle_bound {J : Type*} [Countable J] (p q : J → Corner) {W : L}
    (hW : ∀ j, cornerCut y y' (p j) ⊓ cornerCut z z' (q j) ≤ W) :
    ((jointLaw y y').prod (jointLaw z z')).real (⋃ j, upperBox (p j) ×ˢ upperBox (q j)) ≤ val W :=
  measureReal_iUnion_le fun s => by
    have := h.finite_rectangle_bound hy hz hy' hz' s (fun j => .single (p j)) (fun j => .single (q j)) (fun j _ => hW j)
      .empty .top .empty (inf_le_left.trans bot_le)
    simpa [rel, CompleteValuedLattice.val_bot] using this

theorem conv_upper_inter_le (c c' : ℝ) :
    ((jointLaw y y').prod (jointLaw z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.countable_rectangle_bound hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [upperBox, upperRay_coe, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [cornerCut, cutBot_coe]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using box_lower y z a.1 (c - a.1))
      (by simpa using box_lower y' z' a.2 (c' - a.2))

theorem conv_upper_union_le (c c' : ℝ) :
    ((jointLaw y y').prod (jointLaw z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.countable_rectangle_bound hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, upperBox, upperRay_coe, upperRay_bot, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, upperBox, upperRay_coe, upperRay_bot, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [cornerCut] using box_lower y z a (c - a))
    · exact le_sup_of_le_right (by simpa [cornerCut] using box_lower y' z' a (c' - a))

theorem joint_box_convolution : jointLaw (y ⊞₂ z) (y' ⊞₂ z') = ((jointLaw y y').prod (jointLaw z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine eq_of_marginals_and_upper_bounds ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [jointLaw_fst, marginal_box, h.joint_eq_prod hy hz, ← jointLaw_fst y y', ← jointLaw_fst z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [jointLaw_snd, marginal_box, h.joint_eq_prod hy' hz', ← jointLaw_snd y y', ← jointLaw_snd z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), jointLaw_quadrant]
    exact h.conv_upper_inter_le hy hz hy' hz' c c'
  · have shape := ((UpperUnion.single (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).union (.single (⊥, c'))).val_eq
    simp only [cornerCut, upperBox, cutBot_coe, cutBot_bot, inf_top_eq, top_inf_eq, upperRay_coe, upperRay_bot] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.conv_upper_union_le hy hz hy' hz' c c'
end IndependentSublattices
end Convolution

section Generated
variable {K : Type} [Field K] {M : RankedModuleSpace.{0} K}
  {F : PartitionFiltration GridAlphabet → M.F}
open SubmoduleSystem

set_option linter.style.haveILetI false in
theorem tensor_unit_val (U V : M.Sub Unit) : M.val (U.tensor V) = M.val (U ⊓ V) := by
  classical
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let t : Matrix (Unit × Unit) Unit K := fun _ _ => 1
  have ht (f : Unit → M.W) (i : Unit × Unit) : matAct M.W t f i = f () := by simp [t,matAct]
  have hm : (U ⊓ V).map t = U.tensor V := by
    apply SubmoduleSystem.Sub.ext
    ext f
    change f ∈ (U.1 ⊓ V.1).map (matAct M.W t) ↔
      f ∈ ((U.tensor V : M.Sub (Unit × Unit))).1
    have h (f : Unit × Unit → M.W) : f ∈ (U.tensor V : M.Sub (Unit × Unit)).1 ↔
        (fun _ : Unit => f ((),())) ∈ U.1 ∧ (fun _ : Unit => f ((),())) ∈ V.1 := by
      simp only [Sub.tensor, Sub.prodFamily, Sub.comap]
      change f ∈ (⨅ j : Unit, U.1.comap (LinearMap.funLeft K M.W fun a => (a,j))) ⊓
          (⨅ j : Unit, V.1.comap (LinearMap.funLeft K M.W fun a => (a,j))).comap _ ↔ _
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
      have unitAll (P : Unit → Prop) : (∀ i, P i) ↔ P () := ⟨fun h => h (), fun h ⟨⟩ => h⟩
      rw [unitAll, unitAll]
      have e₁ : (LinearMap.funLeft K M.W fun a : Unit => (a, ())) f = (fun _ => f ((), ())) := by
        funext i; cases i; rfl
      rw [e₁]
      have e₂ : (LinearMap.funLeft K M.W fun a : Unit => (a, ()))
          ((matAct M.W fun (p q : Unit × Unit) => if p = q.swap then (1 : K) else 0) f) =
          (fun _ => f ((), ())) := by
        funext i; cases i
        simp [LinearMap.funLeft,matAct, Fintype.sum_prod_type]
      exact and_congr_right (fun _ => (congrArg (fun a : Unit → M.W => a ∈ V.1) e₂).to_iff)
    rw [h, Submodule.mem_map]
    constructor
    · rintro ⟨g,hg,rfl⟩
      rw [show (fun _ : Unit => matAct M.W t g ((),())) = g by funext i; cases i; exact ht g _]
      exact hg
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun _ => f ((),()),⟨h₁,h₂⟩,funext fun ⟨⟨⟩,⟨⟩⟩ => ht _ _⟩
  have hbot : (⊥ : M.Sub (Unit × Unit)).comap t = ⊥ := by
    apply SubmoduleSystem.Sub.ext
    ext f
    change matAct M.W t f ∈ (⊥ : Submodule K ((Unit × Unit) → M.W)) ↔
      f ∈ (⊥ : Submodule K (Unit → M.W))
    simp only [Submodule.mem_bot]
    refine ⟨fun h => funext fun ⟨⟩ => ?_, fun h => h.symm ▸ (LinearMap.map_zero _)⟩
    simpa only [ht, Pi.zero_apply] using congrFun h ((),())
  have he := M.rel_map t (U ⊓ V) ⊥
  rw [sup_bot_eq, hbot, hm] at he
  exact congrArg ENNReal.toReal he

def generatedUnit (I : Finset GridAlphabet) : Sublattice (M.Sub Unit) where
  carrier := {S | Generated (localGens IsAdmissible F I) Unit S}
  supClosed' _ h _ h' := .sup h h'
  infClosed' _ h _ h' := .inf h h'

theorem generatedUnit_top (I : Finset GridAlphabet) : (⊤ : M.Sub Unit) ∈ generatedUnit (F := F) I := by
  have h : (⊥ : M.Sub Unit).comap (0 : Matrix Unit Unit K) = ⊤ := by
    apply SubmoduleSystem.Sub.ext
    simp [Sub.comap,matAct_zero]
    rfl
  rw [← h]
  exact Generated.comap _ (Generated.bot _)

theorem independent_of_product (prod : ProductLaw IsAdmissible F) {I J : Finset GridAlphabet}
    (h : Disjoint I J) : IndependentSublattices (generatedUnit (F := F) I) (generatedUnit (F := F) J) where
  bot := Generated.bot _
  top := generatedUnit_top I
  bot' := Generated.bot _
  top' := generatedUnit_top J
  mul U hU V hV := (tensor_unit_val U V).symm.trans (prod I J h U V hU hV)

theorem generatedUnit_cut {I : Finset GridAlphabet} {x : PartitionFiltration GridAlphabet}
    (hx : IsLocal x I) (a : ℝ) : (F x).step a ∈ generatedUnit (F := F) I :=
  Generated.gen ⟨x,a,⟨I,hx⟩,hx,rfl⟩

theorem disjoint_local_convolution (prod : ProductLaw IsAdmissible F) {I J : Finset GridAlphabet} (hd : Disjoint I J)
    {x x' y y' : PartitionFiltration GridAlphabet}
    (hx : IsLocal x I) (hx' : IsLocal x' I) (hy : IsLocal y J) (hy' : IsLocal y' J) :
    jointLaw (box (F x) (F y)) (box (F x') (F y')) =
      ((jointLaw (F x) (F x')).prod (jointLaw (F y) (F y'))).map fun r => r.1 + r.2 :=
  (independent_of_product prod hd).joint_box_convolution
    (generatedUnit_cut hx) (generatedUnit_cut hy) (generatedUnit_cut hx') (generatedUnit_cut hy')
end Generated

end Shtukas.FrontA
