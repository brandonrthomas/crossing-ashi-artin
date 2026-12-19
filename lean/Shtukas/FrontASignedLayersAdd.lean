module

public import Shtukas.FrontANormalReplay

@[expose] public section

/-!
# Elimination of Rational Disjoint `add` from `chain + prod`

Proves unconditionally in Lean 4.37 that for any `RankedModuleSpace K` and any
`F : PartitionFiltration GridAlphabet → M.F` satisfying `GramLaw IsAdmissible F`
and `ProductLaw IsAdmissible F`, disjoint local addition is forced to be the
metric-cone box:
```lean
F (x.add y) = L2Filtration.box (F x) (F y)
```
This closes the last paper-only rational deletion left in the eight-field
minimization (§2.3, P/M64137:61–96, P/M73749:24–62, P/M46987:67–91).
-/

open Shtukas.AlpogeCore.Stage3 Shtukas.FrontA
open Filter Topology MeasureTheory Set PartitionFiltration L2Filtration
open scoped ENNReal NNReal BigOperators
set_option warn.classDefReducibility false

noncomputable section
namespace Shtukas.SevenField

section Saturation
variable {N : Type} [SizedAlphabet N] [DecidableEq N]

/-- Saturated local filtration on block `I` (cf. `P/M46987.w314403`). -/
structure SatLocal (I : Finset N) (Y : ℝ → Partition N) : Prop where
  mono : Monotone Y
  finite : (Set.range Y).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, Y s = Y t
  on : ∀ t, blockKer I ≤ Y t
  low : ∃ t, Y t = blockKer I
  high : ∃ t, Y t = ⊤

/-- Reconstruct a signed `I`-local `PartitionFiltration` from a saturated filtration. -/
def fromSat (I : Finset N) (Y : ℝ → Partition N) : PartitionFiltration N :=
  fun t => if t ≤ 0 then Y t ⊓ outsideKer I else Y t

theorem separated_block (I : Finset N) : blockKer I ⊓ outsideKer I = ⊥ := by
  refine le_bot_iff.mp fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  · exact blockKer_iff.mp e.1 n hn
  · exact outsideKer_iff.mp e.2 n hn

theorem blockKer_mono {I J : Finset N} (h : I ⊆ J) : blockKer J ≤ blockKer I :=
  fun _ _ e => blockKer_iff.mpr fun n hn => blockKer_iff.mp e n (h hn)

theorem outsideKer_mono {I J : Finset N} (h : I ⊆ J) : outsideKer I ≤ outsideKer J :=
  fun _ _ e => outsideKer_iff.mpr fun n hn => outsideKer_iff.mp e n (fun hi => hn (h hi))

theorem outsideKer_le_blockKer {I J : Finset N} (hd : Disjoint I J) :
    outsideKer I ≤ blockKer J :=
  fun _ _ e => blockKer_iff.mpr fun n hn => outsideKer_iff.mp e n (Finset.disjoint_right.mp hd hn)

theorem blockKer_union (I J : Finset N) : blockKer (I ∪ J) = blockKer I ⊓ blockKer J := by
  ext a b
  change blockKer (I ∪ J) a b ↔ blockKer I a b ∧ blockKer J a b
  simp only [blockKer_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun _ hn => h _ (Or.inl hn), fun _ hn => h _ (Or.inr hn)⟩,
    fun h _ hn => hn.elim (h.1 _) (h.2 _)⟩

omit [DecidableEq N] in
theorem satLocal_of_isLocal {I : Finset N} {x : PartitionFiltration N} (hx : x.IsLocal I) :
    SatLocal I (x.withBlock I) where
  mono _ _ h := sup_le_sup_right (hx.mono h) _
  finite := (hx.finite.image (· ⊔ blockKer I)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨x t, ⟨t, rfl⟩, rfl⟩)
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => by simp only [withBlock, h s hs]⟩
  on _ := le_sup_right
  low := hx.low.imp fun t ht => by simp [withBlock, ht]
  high := hx.high.imp fun t ht => by simp [withBlock, ht]

omit [DecidableEq N] in
theorem fromSat_withBlock {I : Finset N} {x : PartitionFiltration N} (hx : x.IsLocal I) :
    fromSat I (x.withBlock I) = x := by
  funext t
  unfold fromSat
  split_ifs with ht
  · exact (hx.neg t ht).symm
  · exact sup_eq_left.mpr (hx.pos t (not_le.mp ht))

omit [DecidableEq N] in
theorem withBlock_fromSat {I : Finset N} {Y : ℝ → Partition N} (hY : ∀ t, blockKer I ≤ Y t) :
    (fromSat I Y).withBlock I = Y := by
  funext t
  unfold withBlock fromSat
  split_ifs
  · exact Pruning.Lifts.reconstruct (hY t)
  · exact sup_eq_left.mpr (hY t)

theorem isLocal_fromSat {I : Finset N} {Y : ℝ → Partition N} (hY : SatLocal I Y) :
    (fromSat I Y).IsLocal I where
  mono a b hab := by
    unfold fromSat
    split_ifs with ha hb hb
    · exact inf_le_inf_right _ (hY.mono hab)
    · exact inf_le_left.trans (hY.mono hab)
    · exfalso; linarith
    · exact hY.mono hab
  finite := by
    refine ((hY.finite.image (· ⊓ outsideKer I)).union hY.finite).subset ?_
    rintro _ ⟨t, rfl⟩
    unfold fromSat
    split_ifs
    · exact Or.inl ⟨Y t, ⟨t, rfl⟩, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  left t := by
    obtain ⟨ε, hε, h⟩ := hY.left t
    by_cases ht : t ≤ 0
    · refine ⟨ε, hε, fun s hs => ?_⟩
      simp only [fromSat, ite_eq_left ht, ite_eq_left (hs.2.trans ht), h s hs]
    · refine ⟨min ε t, lt_min hε (not_le.mp ht), fun s hs => ?_⟩
      have hs0 : 0 < s := by linarith [hs.1, min_le_right ε t]
      have hsε : s ∈ Set.Ioc (t - ε) t := ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      simp only [fromSat, ite_eq_right ht, ite_eq_right hs0.not_ge, h s hsε]
  low := by
    obtain ⟨t, ht⟩ := hY.low
    refine ⟨min t 0, ?_⟩
    simp only [fromSat, ite_eq_left (min_le_right t 0)]
    have hle : Y (min t 0) ≤ blockKer I := (hY.mono (min_le_left t 0)).trans ht.le
    exact le_bot_iff.mp ((inf_le_inf_right _ hle).trans (separated_block I).le)
  high := by
    obtain ⟨t, ht⟩ := hY.high
    refine ⟨max t 1, ?_⟩
    have hpos : ¬ max t 1 ≤ 0 := not_le.mpr (zero_lt_one.trans_le (le_max_right t 1))
    simp only [fromSat, ite_eq_right hpos]
    exact top_le_iff.mp (ht.ge.trans (hY.mono (le_max_left t 1)))
  pos t ht := by
    unfold Partition.IsDetermined fromSat
    rw [ite_eq_right ht.not_ge]
    exact hY.on t
  neg t ht := by
    rw [withBlock_fromSat hY.on]
    unfold fromSat
    rw [ite_eq_left ht]

theorem neg_sup_formula {I J : Finset N} (hd : Disjoint I J) {A B : Partition N}
    (hA : blockKer I ≤ A) (hB : blockKer J ≤ B) :
    (A ⊓ outsideKer I) ⊔ (B ⊓ outsideKer J) = (A ⊓ B) ⊓ outsideKer (I ∪ J) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans ((outsideKer_le_blockKer hd).trans hB)))
      (inf_le_right.trans (outsideKer_mono Finset.subset_union_left))
  · exact le_inf (le_inf (inf_le_right.trans ((outsideKer_le_blockKer hd.symm).trans hA)) inf_le_left)
      (inf_le_right.trans (outsideKer_mono Finset.subset_union_right))
  · intro a b e
    let c : Config N := fun n => if n ∈ I then b n else a n
    have cbI : blockKer I c b := blockKer_iff.mpr fun n hn => by simp [c, hn]
    have acO : outsideKer I a c := outsideKer_iff.mpr fun n hn => by simp [c, hn]
    have acJ : blockKer J a c := outsideKer_le_blockKer hd acO
    have cbOJ : outsideKer J c b := outsideKer_iff.mpr fun n hn => by
      by_cases hi : n ∈ I
      · simp [c, hi]
      · simp [c, hi, outsideKer_iff.mp e.2 n (Finset.notMem_union.mpr ⟨hi, hn⟩)]
    have h1 : (A ⊓ outsideKer I) a c := ⟨A.trans' e.1.1 (A.symm' (hA cbI)), acO⟩
    have h2 : (B ⊓ outsideKer J) c b := ⟨B.trans' (B.symm' (hB acJ)) e.1.2, cbOJ⟩
    exact ((A ⊓ outsideKer I) ⊔ (B ⊓ outsideKer J)).trans'
      ((le_sup_left : _ ≤ (A ⊓ outsideKer I) ⊔ (B ⊓ outsideKer J)) h1)
      ((le_sup_right : _ ≤ (A ⊓ outsideKer I) ⊔ (B ⊓ outsideKer J)) h2)

theorem withBlock_add {I J : Finset N} {x y : PartitionFiltration N}
    (hx : x.IsLocal I) (hy : y.IsLocal J) (hd : Disjoint I J) (t : ℝ) :
    (x.add y).withBlock (I ∪ J) t = x.withBlock I t ⊓ y.withBlock J t := by
  have hIJ : blockKer (I ∪ J) ≤ x.withBlock I t ⊓ y.withBlock J t :=
    le_inf ((blockKer_mono Finset.subset_union_left).trans le_sup_right)
      ((blockKer_mono Finset.subset_union_right).trans le_sup_right)
  change (x.add y) t ⊔ blockKer (I ∪ J) = x.withBlock I t ⊓ y.withBlock J t
  unfold add
  by_cases ht : t ≤ 0
  · have hA : blockKer I ≤ x.withBlock I t := le_sup_right
    have hB : blockKer J ≤ y.withBlock J t := le_sup_right
    rw [ite_eq_left ht, hx.neg t ht, hy.neg t ht, neg_sup_formula hd hA hB]
    exact Pruning.Lifts.reconstruct hIJ
  · rw [ite_eq_right ht]
    have hx' : x.withBlock I t = x t := sup_eq_left.mpr (hx.pos t (not_le.mp ht))
    have hy' : y.withBlock J t = y t := sup_eq_left.mpr (hy.pos t (not_le.mp ht))
    rw [hx', hy']
    rw [hx', hy'] at hIJ
    exact sup_eq_left.mpr hIJ

theorem enlarge_neg_withBlock {I J : Finset N} (hd : Disjoint I J) {A : Partition N}
    (hA : blockKer I ≤ A) :
    (A ⊓ outsideKer I) ⊔ blockKer (I ∪ J) = A ⊓ blockKer J := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact le_inf inf_le_left (inf_le_right.trans (outsideKer_le_blockKer hd))
  · rw [blockKer_union]; exact inf_le_inf_right _ hA
  · intro a b e
    let c : Config N := fun n => if n ∈ I then b n else a n
    have cbI : blockKer I c b := blockKer_iff.mpr fun n hn => by simp [c, hn]
    have acO : outsideKer I a c := outsideKer_iff.mpr fun n hn => by simp [c, hn]
    have cbJ : blockKer J c b := blockKer_iff.mpr fun n hn => by
      have hni : n ∉ I := Finset.disjoint_right.mp hd hn
      simpa [c, hni] using blockKer_iff.mp e.2 n hn
    have cbIJ : blockKer (I ∪ J) c b := by rw [blockKer_union]; exact ⟨cbI, cbJ⟩
    have h1 : (A ⊓ outsideKer I) a c := ⟨A.trans' e.1 (A.symm' (hA cbI)), acO⟩
    exact ((A ⊓ outsideKer I) ⊔ blockKer (I ∪ J)).trans'
      ((le_sup_left : _ ≤ (A ⊓ outsideKer I) ⊔ blockKer (I ∪ J)) h1)
      ((le_sup_right : _ ≤ (A ⊓ outsideKer I) ⊔ blockKer (I ∪ J)) cbIJ)

end Saturation

section Entropy
variable {N : Type} [SizedAlphabet N] [DecidableEq N]

abbrev Words (I : Finset N) := (n : I) → Fin (SizedAlphabet.size (n : N))

theorem blockEntropy_top (I : Finset N) : blockEntropy I (⊤ : Partition N) = 0 := by
  classical
  have h (a b : Words I) : (⊤ : Partition N) (zeroExtend I a) (zeroExtend I b) := trivial
  simp [blockEntropy, h]

theorem blockEntropy_anti (I : Finset N) {A B : Partition N} (h : A ≤ B) :
    blockEntropy I B ≤ blockEntropy I A := by
  classical
  unfold blockEntropy
  refine Finset.expect_le_expect fun a _ => ?_
  apply neg_le_neg
  have hsub : (Finset.univ.filter fun b : Words I => A (zeroExtend I a) (zeroExtend I b)) ⊆
      (Finset.univ.filter fun b : Words I => B (zeroExtend I a) (zeroExtend I b)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact h hb
  have hpos : (0 : ℝ) < (Finset.dens (Finset.univ.filter fun b : Words I =>
      A (zeroExtend I a) (zeroExtend I b)) : ℝ) := by
    rw [Finset.dens_eq_card_div_card]
    have hc : 0 < (Finset.univ.filter fun b : Words I =>
        A (zeroExtend I a) (zeroExtend I b)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.refl' _⟩⟩
    have hu : 0 < (Finset.univ : Finset (Words I)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_univ _⟩
    exact_mod_cast div_pos (Nat.cast_pos.mpr hc : (0 : ℚ) < _) (Nat.cast_pos.mpr hu : (0 : ℚ) < _)
  refine Real.log_le_log hpos ?_
  exact_mod_cast Finset.dens_mono hsub

theorem blockEntropy_le_full (I : Finset N) {A : Partition N} (hA : blockKer I ≤ A) :
    blockEntropy I A ≤ entropyFull I :=
  blockEntropy_anti I hA

/-- Equivalence splitting `Words (I ∪ J)` into `Words I × Words J` for disjoint `I, J`. -/
def wordsUnionEquiv {I J : Finset N} (hd : Disjoint I J) :
    Words (I ∪ J) ≃ Words I × Words J where
  toFun w := (fun n => w ⟨n.1, Finset.mem_union_left J n.2⟩,
              fun n => w ⟨n.1, Finset.mem_union_right I n.2⟩)
  invFun p n :=
    if h : n.1 ∈ I then p.1 ⟨n.1, h⟩
    else p.2 ⟨n.1, (Finset.mem_union.mp n.2).resolve_left h⟩
  left_inv w := by
    funext ⟨n, hn⟩
    dsimp only
    split_ifs with h
    · rfl
    · rfl
  right_inv p := by
    ext ⟨n, hn⟩
    · simp [hn]
    · have hni : n ∉ I := Finset.disjoint_right.mp hd hn
      simp [hni]

theorem zeroExtend_union_equiv_left {I J : Finset N} (hd : Disjoint I J) (w : Words (I ∪ J)) :
    blockKer I (zeroExtend (I ∪ J) w) (zeroExtend I (wordsUnionEquiv hd w).1) := by
  refine blockKer_iff.mpr fun n hn => ?_
  simp [zeroExtend, wordsUnionEquiv, hn, Finset.mem_union_left J hn]

theorem zeroExtend_union_equiv_right {I J : Finset N} (hd : Disjoint I J) (w : Words (I ∪ J)) :
    blockKer J (zeroExtend (I ∪ J) w) (zeroExtend J (wordsUnionEquiv hd w).2) := by
  refine blockKer_iff.mpr fun n hn => ?_
  simp [zeroExtend, wordsUnionEquiv, hn, Finset.mem_union_right I hn]

theorem blockEntropy_inf_disjoint {I J : Finset N} (hd : Disjoint I J)
    {A B : Partition N} (hA : blockKer I ≤ A) (hB : blockKer J ≤ B) :
    blockEntropy (I ∪ J) (A ⊓ B) = blockEntropy I A + blockEntropy J B := by
  classical
  let e := wordsUnionEquiv hd
  have hrel (a b : Words (I ∪ J)) :
      (A ⊓ B) (zeroExtend (I ∪ J) a) (zeroExtend (I ∪ J) b) ↔
      A (zeroExtend I (e a).1) (zeroExtend I (e b).1) ∧
      B (zeroExtend J (e a).2) (zeroExtend J (e b).2) := by
    have haI := hA (zeroExtend_union_equiv_left hd a)
    have hbI := hA (zeroExtend_union_equiv_left hd b)
    have haJ := hB (zeroExtend_union_equiv_right hd a)
    have hbJ := hB (zeroExtend_union_equiv_right hd b)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨A.trans' (A.symm' haI) (A.trans' h1 hbI),
             B.trans' (B.symm' haJ) (B.trans' h2 hbJ)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨A.trans' haI (A.trans' h1 (A.symm' hbI)),
             B.trans' haJ (B.trans' h2 (B.symm' hbJ))⟩
  let sA (a₁ : Words I) : Finset (Words I) :=
    Finset.univ.filter fun b₁ => A (zeroExtend I a₁) (zeroExtend I b₁)
  let sB (a₂ : Words J) : Finset (Words J) :=
    Finset.univ.filter fun b₂ => B (zeroExtend J a₂) (zeroExtend J b₂)
  let sAB (a : Words (I ∪ J)) : Finset (Words (I ∪ J)) :=
    Finset.univ.filter fun b => (A ⊓ B) (zeroExtend (I ∪ J) a) (zeroExtend (I ∪ J) b)
  have hcard_eq (a : Words (I ∪ J)) :
      (sAB a).card = (sA (e a).1).card * (sB (e a).2).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
    · intro b hb
      simp only [sAB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hrel a b).mp hb).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hrel a b).mp hb).2⟩⟩
    · intro b₁ _ b₂ _ h; exact e.injective h
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      simp only [sA, sB, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrel a (e.symm p)).mpr ?_⟩, e.apply_symm_apply p⟩
      simpa [e.apply_symm_apply] using And.intro h1 h2
  have hcard_univ : Fintype.card (Words (I ∪ J)) = Fintype.card (Words I) * Fintype.card (Words J) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hdens_pos_A (a₁ : Words I) : (0 : ℝ) < (sA a₁).dens := by
    rw [Finset.dens_eq_card_div_card]
    have h1 : 0 < (sA a₁).card := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.refl' _⟩⟩
    have h2 : 0 < (Finset.univ : Finset (Words I)).card := Finset.card_pos.mpr ⟨a₁, Finset.mem_univ _⟩
    exact_mod_cast div_pos (Nat.cast_pos.mpr h1 : (0 : ℚ) < _) (Nat.cast_pos.mpr h2 : (0 : ℚ) < _)
  have hdens_pos_B (a₂ : Words J) : (0 : ℝ) < (sB a₂).dens := by
    rw [Finset.dens_eq_card_div_card]
    have h1 : 0 < (sB a₂).card := Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.refl' _⟩⟩
    have h2 : 0 < (Finset.univ : Finset (Words J)).card := Finset.card_pos.mpr ⟨a₂, Finset.mem_univ _⟩
    exact_mod_cast div_pos (Nat.cast_pos.mpr h1 : (0 : ℚ) < _) (Nat.cast_pos.mpr h2 : (0 : ℚ) < _)
  have hdens_eq (a : Words (I ∪ J)) :
      ((sAB a).dens : ℝ) = ((sA (e a).1).dens : ℝ) * ((sB (e a).2).dens : ℝ) := by
    simp only [Finset.dens_eq_card_div_card, hcard_eq a, hcard_univ]
    push_cast
    ring
  have hlog (a : Words (I ∪ J)) :
      -Real.log ((sAB a).dens : ℝ) =
        (-Real.log ((sA (e a).1).dens : ℝ)) + (-Real.log ((sB (e a).2).dens : ℝ)) := by
    rw [hdens_eq a, Real.log_mul (hdens_pos_A _).ne' (hdens_pos_B _).ne']
    ring
  change 𝔼 a : Words (I ∪ J), -Real.log ((sAB a).dens : ℝ) =
    (𝔼 a₁ : Words I, -Real.log ((sA a₁).dens : ℝ)) + (𝔼 a₂ : Words J, -Real.log ((sB a₂).dens : ℝ))
  simp_rw [hlog, Finset.expect_univ, Fintype.card_congr e, Fintype.card_prod]
  rw [Finset.sum_add_distrib, Equiv.sum_comp e (fun p : Words I × Words J => -Real.log ((sA p.1).dens : ℝ)),
    Equiv.sum_comp e (fun p : Words I × Words J => -Real.log ((sB p.2).dens : ℝ))]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hcI : (Fintype.card (Words I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcJ : (Fintype.card (Words J) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_mul, NNRat.cast_natCast, Nat.cast_mul]
  field_simp

theorem blockEntropy_enlarge {I J : Finset N} (hIJ : I ⊆ J) {A : Partition N} (hA : blockKer I ≤ A) :
    blockEntropy J A = blockEntropy I A := by
  have hd : Disjoint I (J \ I) := disjoint_sdiff_self_right
  have hu : I ∪ (J \ I) = J := Finset.union_sdiff_of_subset hIJ
  have h := blockEntropy_inf_disjoint hd hA (le_top : blockKer (J \ I) ≤ ⊤)
  rw [hu, inf_top_eq, blockEntropy_top, add_zero] at h
  exact h

theorem entropyFull_union {I J : Finset N} (hd : Disjoint I J) :
    entropyFull (I ∪ J) = entropyFull I + entropyFull J := by
  unfold entropyFull
  rw [blockKer_union]
  exact blockEntropy_inf_disjoint hd le_rfl le_rfl

theorem blockEntropy_neg_enlarge {I J : Finset N} (hd : Disjoint I J) {A : Partition N}
    (hA : blockKer I ≤ A) :
    blockEntropy (I ∪ J) (A ⊓ blockKer J) = blockEntropy I A + entropyFull J :=
  blockEntropy_inf_disjoint hd hA le_rfl

end Entropy

section CommonGrid
variable {N : Type} [SizedAlphabet N] [DecidableEq N]

/-- A finite strictly increasing grid containing `0` on which two saturated local filtrations
    are constant on every open-closed subinterval `(t_i, t_{i+1}]` and take their extreme
    values outside `[t_0, t_n]`. -/
structure CommonGrid {I J : Finset N} (X Y : ℝ → Partition N) where
  n : ℕ
  t : Fin (n + 1) ↪o ℝ
  k0 : Fin (n + 1)
  t_k0 : t k0 = 0
  X_low : ∀ s ≤ t 0, X s = blockKer I
  X_high : ∀ s > t (Fin.last n), X s = ⊤
  Y_low : ∀ s ≤ t 0, Y s = blockKer J
  Y_high : ∀ s > t (Fin.last n), Y s = ⊤
  X_const : ∀ i : Fin n, ∀ s ∈ Set.Ioc (t i.castSucc) (t i.succ), X s = X (t i.succ)
  Y_const : ∀ i : Fin n, ∀ s ∈ Set.Ioc (t i.castSucc) (t i.succ), Y s = Y (t i.succ)

omit [DecidableEq N] in
private theorem exists_breakpoints {I : Finset N} {X : ℝ → Partition N} (hX : SatLocal I X) :
    ∃ B : Finset ℝ, (∃ l ∈ B, X l = blockKer I) ∧
      (∀ s, X s ≠ ⊤ → ∃ b ∈ B, s ≤ b ∧ X b ≤ X s) := by
  classical
  obtain ⟨t_low, h_low⟩ := hX.low
  obtain ⟨t_high, h_high⟩ := hX.high
  let S : Set (Partition N) := {v ∈ Set.range X | v ≠ ⊤}
  have hS_fin : S.Finite := hX.finite.subset fun _ h => h.1
  let bp (v : Partition N) : ℝ := sSup {s | X s ≤ v}
  have hbp (v : Partition N) (hv : v ∈ S) : X (bp v) ≤ v ∧ ∀ s, X s ≤ v → s ≤ bp v := by
    have hne : {s | X s ≤ v}.Nonempty :=
      ⟨t_low, by change X t_low ≤ v; rw [h_low]; obtain ⟨s, rfl⟩ := hv.1; exact hX.on s⟩
    have hbd : BddAbove {s | X s ≤ v} := by
      refine ⟨t_high, fun s hs => le_of_not_gt fun hgt => ?_⟩
      have : X s = ⊤ := top_le_iff.mp (h_high.ge.trans (hX.mono hgt.le))
      exact hv.2 (top_le_iff.mp (this ▸ hs))
    refine ⟨?_, fun s hs => le_csSup hbd hs⟩
    obtain ⟨ε, hε, hleft⟩ := hX.left (bp v)
    obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (bp v) hε)
    have hs_le : s ≤ bp v := le_csSup hbd hs_mem
    rw [← hleft s ⟨hs_gt, hs_le⟩]
    exact hs_mem
  let B : Finset ℝ := insert t_low (hS_fin.toFinset.image bp)
  refine ⟨B, ⟨t_low, Finset.mem_insert_self _ _, h_low⟩, fun s hs => ?_⟩
  have hmem : X s ∈ S := ⟨⟨s, rfl⟩, hs⟩
  refine ⟨bp (X s), Finset.mem_insert_of_mem (Finset.mem_image_of_mem bp (hS_fin.mem_toFinset.mpr hmem)),
    (hbp (X s) hmem).2 s le_rfl, (hbp (X s) hmem).1⟩

omit [DecidableEq N] in
theorem exists_commonGrid {I J : Finset N} {X Y : ℝ → Partition N}
    (hX : SatLocal I X) (hY : SatLocal J Y) : Nonempty (CommonGrid (I := I) (J := J) X Y) := by
  classical
  obtain ⟨BX, ⟨lX, hlX, hXlow⟩, hXbp⟩ := exists_breakpoints hX
  obtain ⟨BY, ⟨lY, hlY, hYlow⟩, hYbp⟩ := exists_breakpoints hY
  let B : Finset ℝ := insert 0 (BX ∪ BY)
  have h0B : (0 : ℝ) ∈ B := Finset.mem_insert_self _ _
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  let n := B.card - 1
  have hcard : B.card = n + 1 := (Nat.sub_add_cancel hBpos).symm
  let t : Fin (n + 1) ↪o ℝ := B.orderEmbOfFin hcard
  have hrange : ∀ b ∈ B, ∃ j : Fin (n + 1), t j = b := fun b hb => by
    have : b ∈ Set.range t := by rw [Finset.range_orderEmbOfFin]; exact hb
    exact this
  have hmem_le_last : ∀ b ∈ B, b ≤ t (Fin.last n) := fun b hb => by
    obtain ⟨j, rfl⟩ := hrange b hb
    exact t.monotone (Fin.le_last j)
  have hzero_le_mem : ∀ b ∈ B, t 0 ≤ b := fun b hb => by
    obtain ⟨j, rfl⟩ := hrange b hb
    exact t.monotone (Fin.zero_le j)
  obtain ⟨k0, hk0⟩ := hrange 0 h0B
  have hno_between (i : Fin n) (b : ℝ) (hb : b ∈ B) (h1 : t i.castSucc < b) : t i.succ ≤ b := by
    obtain ⟨j, rfl⟩ := hrange b hb
    have hlt : i.castSucc < j := t.lt_iff_lt.mp h1
    exact t.monotone (show i.succ ≤ j from Nat.succ_le_of_lt hlt)
  refine ⟨⟨n, t, k0, hk0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    have h1 : t 0 ≤ lX := hzero_le_mem lX (Finset.mem_insert_of_mem (Finset.mem_union_left _ hlX))
    exact le_antisymm ((hX.mono (hs.trans h1)).trans hXlow.le) (hX.on s)
  · intro s hs
    by_contra hne
    obtain ⟨b, hb, hsb, _⟩ := hXbp s hne
    have hbl : b ≤ t (Fin.last n) := hmem_le_last b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
    linarith
  · intro s hs
    have h1 : t 0 ≤ lY := hzero_le_mem lY (Finset.mem_insert_of_mem (Finset.mem_union_right _ hlY))
    exact le_antisymm ((hY.mono (hs.trans h1)).trans hYlow.le) (hY.on s)
  · intro s hs
    by_contra hne
    obtain ⟨b, hb, hsb, _⟩ := hYbp s hne
    have hbl : b ≤ t (Fin.last n) := hmem_le_last b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb))
    linarith
  · intro i s hs
    refine le_antisymm (hX.mono hs.2) ?_
    by_cases htop : X s = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨b, hb, hsb, hXb⟩ := hXbp s htop
      have hbi : t i.succ ≤ b := hno_between i b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hb))
        (lt_of_lt_of_le hs.1 hsb)
      exact (hX.mono hbi).trans hXb
  · intro i s hs
    refine le_antisymm (hY.mono hs.2) ?_
    by_cases htop : Y s = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨b, hb, hsb, hYb⟩ := hYbp s htop
      have hbi : t i.succ ≤ b := hno_between i b (Finset.mem_insert_of_mem (Finset.mem_union_right _ hb))
        (lt_of_lt_of_le hs.1 hsb)
      exact (hY.mono hbi).trans hYb

end CommonGrid

section StepQuantiles
variable {N : Type} [SizedAlphabet N] [DecidableEq N]

/-- Antitone predicate on `Fin n` is equivalent to `< card`. -/
private theorem antitone_filter_iff_lt_card {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hanti : ∀ i j : Fin n, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ i.1 < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1) ⊆ Finset.univ.filter P := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hanti j i hj hi
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1).card = i.1 + 1 := by
      let e : Fin (i.1 + 1) ↪ Fin n := ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
      have heq : (Finset.univ.filter fun j : Fin n => j.1 ≤ i.1) = Finset.univ.map e := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun hj => ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact Nat.lt_succ_iff.mp k.2⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  · intro hlt
    by_contra hni
    have hsub : (Finset.univ.filter P) ⊆ Finset.univ.filter fun j : Fin n => j.1 < i.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact hni (hanti i j (not_lt.mp hge) hj)
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin n => j.1 < i.1).card = i.1 := by
      let e : Fin i.1 ↪ Fin n := ⟨fun k => ⟨k.1, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
      have heq : (Finset.univ.filter fun j : Fin n => j.1 < i.1) = Finset.univ.map e := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega

/-- Telescoping signed layer sum for any `t : Fin (n+1) → ℝ` with `t k0 = 0`. -/
theorem signed_telescope {n : ℕ} (t : Fin (n + 1) → ℝ) (k0 j : Fin (n + 1)) (hk0 : t k0 = 0) :
    t j = ∑ i : Fin n,
      if i.1 < k0.1 then (if i.1 < j.1 then 0 else -(t i.succ - t i.castSucc))
      else (if i.1 < j.1 then t i.succ - t i.castSucc else 0) := by
  have hsum (m : Fin (n + 1)) :
      ∑ i : Fin n, (if i.1 < m.1 then t i.succ - t i.castSucc else 0) = t m - t 0 := by
    obtain ⟨m, hm⟩ := m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
      have ih' := ih hm'
      let im : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hsplit : ∀ i : Fin n,
          (if i.1 < m + 1 then t i.succ - t i.castSucc else 0) =
          (if i.1 < m then t i.succ - t i.castSucc else 0) +
          (if i = im then t i.succ - t i.castSucc else 0) := by
        intro i
        by_cases h1 : i.1 < m
        · have hne : i ≠ im := fun h => by have := congrArg Fin.val h; simp [im] at this; omega
          simp [h1, Nat.lt_succ_of_lt h1, hne]
        · by_cases h2 : i.1 = m
          · have heq : i = im := Fin.ext h2
            simp [heq, im]
          · have hne : i ≠ im := fun h => h2 (congrArg Fin.val h)
            have hge : ¬ i.1 < m + 1 := by omega
            simp [h1, hge, hne]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih', Finset.sum_ite_eq' Finset.univ im (fun i => t i.succ - t i.castSucc)]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hs1 : im.succ = ⟨m + 1, hm⟩ := rfl
      have hs2 : im.castSucc = ⟨m, hm'⟩ := rfl
      rw [hs1, hs2]
      ring
  have hpt : ∀ i : Fin n,
      (if i.1 < k0.1 then (if i.1 < j.1 then (0 : ℝ) else -(t i.succ - t i.castSucc))
       else (if i.1 < j.1 then t i.succ - t i.castSucc else 0)) =
      (if i.1 < j.1 then t i.succ - t i.castSucc else 0) -
      (if i.1 < k0.1 then t i.succ - t i.castSucc else 0) := by
    intro i; split_ifs <;> ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, hsum j, hsum k0, hk0]
  ring

/-- Characterization of the threshold set `{s | r ≤ H_K(Z s)}` for a grid-adapted `SatLocal K Z`. -/
theorem threshold_set_eq_Iic {K : Finset N} {Z : ℝ → Partition N} (hZ : SatLocal K Z)
    {n : ℕ} (t : Fin (n + 1) ↪o ℝ)
    (hlow : ∀ s ≤ t 0, Z s = blockKer K)
    (hhigh : ∀ s > t (Fin.last n), Z s = ⊤)
    (hconst : ∀ i : Fin n, ∀ s ∈ Set.Ioc (t i.castSucc) (t i.succ), Z s = Z (t i.succ))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull K)) :
    ∃ j : Fin (n + 1),
      (∀ i : Fin n, r ≤ blockEntropy K (Z (t i.succ)) ↔ i.1 < j.1) ∧
      {s : ℝ | r ≤ blockEntropy K (Z s)} = Set.Iic (t j) := by
  classical
  let P (i : Fin n) : Prop := r ≤ blockEntropy K (Z (t i.succ))
  have hanti : ∀ i₁ i₂ : Fin n, i₁ ≤ i₂ → P i₂ → P i₁ := fun i₁ i₂ hle h2 =>
    h2.trans (blockEntropy_anti K (hZ.mono (t.monotone (Fin.succ_le_succ_iff.mpr hle))))
  let j_nat := (Finset.univ.filter P).card
  have hj_le : j_nat ≤ n := by simpa using Finset.card_le_univ (Finset.univ.filter P)
  let j : Fin (n + 1) := ⟨j_nat, Nat.lt_succ_of_le hj_le⟩
  have hiff : ∀ i : Fin n, P i ↔ i.1 < j.1 := fun i => antitone_filter_iff_lt_card P hanti i
  refine ⟨j, hiff, ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Iic]
  constructor
  · intro hs
    by_contra hgt
    have hgt' : t j < s := not_le.mp hgt
    by_cases hlast : j.1 = n
    · have hjlast : j = Fin.last n := Fin.ext hlast
      rw [hjlast] at hgt'
      have htop : Z s = ⊤ := hhigh s hgt'
      rw [htop, blockEntropy_top] at hs
      linarith [hr.1]
    · have hjlt : j.1 < n := by omega
      let i : Fin n := ⟨j.1, hjlt⟩
      have hcs : i.castSucc = j := Fin.ext rfl
      have hlt_cs : t i.castSucc < s := hcs.symm ▸ hgt'
      let u := min s (t i.succ)
      have hu_mem : u ∈ Set.Ioc (t i.castSucc) (t i.succ) :=
        ⟨lt_min hlt_cs (t.strictMono (Fin.castSucc_lt_succ (i := i))), min_le_right _ _⟩
      have hZu : Z u = Z (t i.succ) := hconst i u hu_mem
      have hZle : Z (t i.succ) ≤ Z s := hZu ▸ hZ.mono (min_le_left _ _)
      have hPi : P i := hs.trans (blockEntropy_anti K hZle)
      have := (hiff i).mp hPi
      exact Nat.lt_irrefl j.1 this
  · intro hle
    by_cases hj0 : j.1 = 0
    · have hjz : j = 0 := Fin.ext hj0
      rw [hjz] at hle
      rw [hlow s hle]
      exact hr.2
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      let i : Fin n := ⟨j.1 - 1, by omega⟩
      have hisucc : i.succ = j := Fin.ext (by change (j.1 - 1) + 1 = j.1; omega)
      have hPi : P i := (hiff i).mpr (by change j.1 - 1 < j.1; omega)
      have hZle : Z s ≤ Z (t i.succ) := hZ.mono (hisucc.symm ▸ hle)
      exact hPi.trans (blockEntropy_anti K hZle)

/-- Pointwise quantile formula for a grid-adapted local flag as a signed sum of layer indicators. -/
theorem quantile_eq_sum_layers {K : Finset N} {x : PartitionFiltration N} (hx : x.IsLocal K)
    {n : ℕ} (t : Fin (n + 1) ↪o ℝ) (k0 : Fin (n + 1)) (hk0 : t k0 = 0)
    (hlow : ∀ s ≤ t 0, x.withBlock K s = blockKer K)
    (hhigh : ∀ s > t (Fin.last n), x.withBlock K s = ⊤)
    (hconst : ∀ i : Fin n, ∀ s ∈ Set.Ioc (t i.castSucc) (t i.succ),
      x.withBlock K s = x.withBlock K (t i.succ))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull K)) :
    x.quantile K r = ∑ i : Fin n,
      if i.1 < k0.1 then
        (if r ≤ blockEntropy K (x.withBlock K (t i.succ)) then 0 else -(t i.succ - t i.castSucc))
      else
        (if r ≤ blockEntropy K (x.withBlock K (t i.succ)) then t i.succ - t i.castSucc else 0) := by
  obtain ⟨j, hiff, hset⟩ := threshold_set_eq_Iic (satLocal_of_isLocal hx) t hlow hhigh hconst hr
  unfold quantile
  rw [hset, csSup_Iic, signed_telescope t k0 j hk0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hiff i]

/-- Prefix truncation of a grid-adapted saturated local filtration `Z`. -/
def prefixSat {n : ℕ} (Z : ℝ → Partition N) (t : Fin (n + 1) ↪o ℝ)
    (k0 : Fin (n + 1)) (m : Fin (n + 1)) : ℝ → Partition N :=
  fun s => if s ≤ t m - t (min m k0) then Z (s + t (min m k0)) else ⊤

omit [DecidableEq N] in
theorem prefixSat_satLocal {K : Finset N} {Z : ℝ → Partition N} (hZ : SatLocal K Z)
    {n : ℕ} (t : Fin (n + 1) ↪o ℝ) (k0 m : Fin (n + 1))
    (hlow : ∀ s ≤ t 0, Z s = blockKer K) :
    SatLocal K (prefixSat Z t k0 m) where
  mono a b hab := by
    unfold prefixSat
    split_ifs with ha hb hb
    · exact hZ.mono (by linarith)
    · exact le_top
    · exfalso; linarith
    · exact le_rfl
  finite := by
    refine (hZ.finite.insert ⊤).subset ?_
    rintro _ ⟨s, rfl⟩
    unfold prefixSat
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  left s := by
    let p := t (min m k0)
    let c := t m - p
    obtain ⟨ε, hε, h⟩ := hZ.left (s + p)
    by_cases hs : s ≤ c
    · refine ⟨ε, hε, fun u hu => ?_⟩
      have hu_le : u ≤ c := hu.2.trans hs
      have hu_mem : u + p ∈ Set.Ioc ((s + p) - ε) (s + p) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      change (if u ≤ c then Z (u + p) else ⊤) = if s ≤ c then Z (s + p) else ⊤
      rw [ite_eq_left hs, ite_eq_left hu_le, h (u + p) hu_mem]
    · refine ⟨s - c, sub_pos.mpr (not_le.mp hs), fun u hu => ?_⟩
      have hu_gt : c < u := by linarith [hu.1]
      change (if u ≤ c then Z (u + p) else ⊤) = if s ≤ c then Z (s + p) else ⊤
      rw [ite_eq_right hs, ite_eq_right hu_gt.not_ge]
  on s := by
    unfold prefixSat; split_ifs
    · exact hZ.on _
    · exact le_top
  low := by
    refine ⟨t 0 - t (min m k0), ?_⟩
    have h0le : t 0 - t (min m k0) ≤ t m - t (min m k0) :=
      sub_le_sub_right (t.monotone (Fin.zero_le m)) _
    simp only [prefixSat, ite_eq_left h0le, sub_add_cancel]
    exact hlow (t 0) le_rfl
  high := ⟨t m - t (min m k0) + 1, by simp [prefixSat]⟩

theorem prefixSat_zero {K : Finset N} {Z : ℝ → Partition N}
    {n : ℕ} (t : Fin (n + 1) ↪o ℝ) (k0 : Fin (n + 1))
    (hlow : ∀ s ≤ t 0, Z s = blockKer K) :
    fromSat K (prefixSat Z t k0 0) = zeroFiltration := by
  funext s
  have hmin : min (0 : Fin (n + 1)) k0 = 0 := min_eq_left (Fin.zero_le k0)
  unfold fromSat prefixSat zeroFiltration ofPartition
  rw [hmin, sub_self]
  by_cases hs : s ≤ 0
  · simp only [ite_eq_left hs, hlow (s + t 0) (by linarith), separated_block]
  · simp only [ite_eq_right hs, ite_self]

omit [DecidableEq N] in
theorem prefixSat_last {Z : ℝ → Partition N}
    {n : ℕ} (t : Fin (n + 1) ↪o ℝ) (k0 : Fin (n + 1)) (hk0 : t k0 = 0)
    (hhigh : ∀ s > t (Fin.last n), Z s = ⊤) :
    prefixSat Z t k0 (Fin.last n) = Z := by
  funext s
  have hmin : min (Fin.last n) k0 = k0 := min_eq_right (Fin.le_last k0)
  unfold prefixSat
  rw [hmin, hk0, sub_zero, add_zero]
  by_cases hs : s ≤ t (Fin.last n)
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs, hhigh s (not_le.mp hs)]

theorem prefixSat_quantile {K : Finset N} {Z : ℝ → Partition N} (hZ : SatLocal K Z)
    {n : ℕ} (t : Fin (n + 1) ↪o ℝ) (k0 m : Fin (n + 1))
    (hlow : ∀ s ≤ t 0, Z s = blockKer K)
    (hhigh : ∀ s > t (Fin.last n), Z s = ⊤)
    (hconst : ∀ i : Fin n, ∀ s ∈ Set.Ioc (t i.castSucc) (t i.succ), Z s = Z (t i.succ))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull K)) :
    ∃ j : Fin (n + 1),
      (∀ i : Fin n, r ≤ blockEntropy K (Z (t i.succ)) ↔ i.1 < j.1) ∧
      (fromSat K (prefixSat Z t k0 m)).quantile K r = t (min m j) - t (min m k0) := by
  obtain ⟨j, hiff, hset⟩ := threshold_set_eq_Iic hZ t hlow hhigh hconst hr
  refine ⟨j, hiff, ?_⟩
  have hwb := withBlock_fromSat (prefixSat_satLocal hZ t k0 m hlow).on
  unfold quantile
  rw [hwb]
  have hset_eq : {s : ℝ | r ≤ blockEntropy K (prefixSat Z t k0 m s)} =
      Set.Iic (t (min m j) - t (min m k0)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, prefixSat]
    have htm : t (min m j) = min (t m) (t j) := t.monotone.map_min
    rw [htm]
    by_cases hs : s ≤ t m - t (min m k0)
    · rw [ite_eq_left hs]
      have hmem : r ≤ blockEntropy K (Z (s + t (min m k0))) ↔ s + t (min m k0) ≤ t j := by
        have := (congrArg (fun S => s + t (min m k0) ∈ S) hset).to_iff
        simpa only [Set.mem_ofPred_eq, Set.mem_Iic] using this
      rw [hmem]
      constructor
      · intro h1; exact le_sub_iff_add_le.mpr (le_min (le_sub_iff_add_le.mp hs) h1)
      · intro h1; linarith [le_sub_iff_add_le.mp h1, min_le_right (t m) (t j)]
    · rw [ite_eq_right hs, blockEntropy_top]
      refine iff_of_false (not_le.mpr hr.1) ?_
      intro h1
      exact hs (h1.trans (sub_le_sub_right (min_le_left _ _) _))
  rw [hset_eq, csSup_Iic]

end StepQuantiles

section ElemFlags
variable {N : Type} [SizedAlphabet N] [DecidableEq N]

/-- Elementary signed layer filtration on block `I` with length `d > 0` and partition `P`. -/
def elemFlag (I : Finset N) (isNeg : Bool) (d : ℝ) (P : Partition N) : PartitionFiltration N :=
  if isNeg then (w747705 P I).rescale d else (ofPartition P).rescale d

omit [DecidableEq N] in
theorem elemFlag_withBlock_pos {I : Finset N} {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) (s : ℝ) :
    (elemFlag I false d P).withBlock I s =
      if s ≤ 0 then blockKer I else if s ≤ d then P else ⊤ := by
  unfold elemFlag withBlock rescale ofPartition
  simp only [Bool.false_eq_true, ↓reduceIte, div_le_iff₀ hd, zero_mul, one_mul]
  split_ifs
  · exact bot_sup_eq _
  · exact sup_eq_left.mpr hP
  · exact top_sup_eq _

omit [DecidableEq N] in
theorem elemFlag_withBlock_neg {I : Finset N} {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) (s : ℝ) :
    (elemFlag I true d P).withBlock I s =
      if s ≤ -d then blockKer I else if s ≤ 0 then P else ⊤ := by
  unfold elemFlag withBlock rescale w747705
  simp only [↓reduceIte, div_le_iff₀ hd, neg_one_mul, zero_mul]
  split_ifs
  · exact bot_sup_eq _
  · exact Pruning.Lifts.reconstruct hP
  · exact top_sup_eq _

theorem elemFlag_isLocal {I : Finset N} (isNeg : Bool) {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) : (elemFlag I isNeg d P).IsLocal I := by
  have hsat (a b : ℝ) (hab : a ≤ b) :
      SatLocal I (fun s => if s ≤ a then blockKer I else if s ≤ b then P else ⊤) := by
    refine ⟨?_, ?_, ?_, ?_, ⟨a, by simp⟩, ⟨b + 1, by simp [show ¬ b + 1 ≤ b by linarith, show ¬ b + 1 ≤ a by linarith]⟩⟩
    · intro u v huv; dsimp only
      split_ifs <;> first | exact le_rfl | exact hP | exact le_top | (exfalso; linarith)
    · refine (((Set.finite_singleton (⊤ : Partition N)).insert P).insert (blockKer I)).subset ?_
      rintro _ ⟨s, rfl⟩; dsimp only; split_ifs <;> simp
    · intro s
      by_cases ha : s ≤ a
      · exact ⟨1, one_pos, fun u hu => by simp [ha, hu.2.trans ha]⟩
      · by_cases hb : s ≤ b
        · exact ⟨s - a, sub_pos.mpr (not_le.mp ha), fun u hu => by
            have hua : a < u := by linarith [hu.1]
            simp [ha, hb, hua.not_ge, hu.2.trans hb]⟩
        · exact ⟨s - b, sub_pos.mpr (not_le.mp hb), fun u hu => by
            have hub : b < u := by linarith [hu.1]
            have hua : a < u := lt_of_le_of_lt hab hub
            simp [ha, hb, hua.not_ge, hub.not_ge]⟩
    · intro s; split_ifs; exacts [le_rfl, hP, le_top]
  cases isNeg
  · have heq : elemFlag I false d P = fromSat I (fun s => if s ≤ 0 then blockKer I else if s ≤ d then P else ⊤) := by
      funext s
      unfold elemFlag rescale ofPartition fromSat
      simp only [Bool.false_eq_true, ↓reduceIte, div_le_iff₀ hd, zero_mul, one_mul]
      split_ifs
      · exact (separated_block I).symm
      · rfl
      · rfl
    rw [heq]; exact isLocal_fromSat (hsat 0 d hd.le)
  · have heq : elemFlag I true d P = fromSat I (fun s => if s ≤ -d then blockKer I else if s ≤ 0 then P else ⊤) := by
      funext s
      unfold elemFlag rescale w747705 fromSat
      simp only [↓reduceIte, div_le_iff₀ hd, neg_one_mul, zero_mul]
      split_ifs with h1 h2 h3
      · exact (separated_block I).symm
      · exfalso; linarith
      · rfl
      · rfl
    rw [heq]; exact isLocal_fromSat (hsat (-d) 0 (by linarith))

theorem elemFlag_enlarge_withBlock_pos {I J : Finset N} {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) (s : ℝ) :
    (elemFlag I false d P).withBlock (I ∪ J) s =
      if s ≤ 0 then blockKer (I ∪ J) else if s ≤ d then P else ⊤ := by
  have hPIJ : blockKer (I ∪ J) ≤ P := (blockKer_mono Finset.subset_union_left).trans hP
  unfold elemFlag withBlock rescale ofPartition
  simp only [Bool.false_eq_true, ↓reduceIte, div_le_iff₀ hd, zero_mul, one_mul]
  split_ifs
  · exact bot_sup_eq _
  · exact sup_eq_left.mpr hPIJ
  · exact top_sup_eq _

theorem elemFlag_enlarge_withBlock_neg {I J : Finset N} (hdj : Disjoint I J)
    {d : ℝ} (hd : 0 < d) {P : Partition N} (hP : blockKer I ≤ P) (s : ℝ) :
    (elemFlag I true d P).withBlock (I ∪ J) s =
      if s ≤ -d then blockKer (I ∪ J) else if s ≤ 0 then P ⊓ blockKer J else ⊤ := by
  unfold elemFlag withBlock rescale w747705
  simp only [↓reduceIte, div_le_iff₀ hd, neg_one_mul, zero_mul]
  split_ifs
  · exact bot_sup_eq _
  · exact enlarge_neg_withBlock hdj hP
  · exact top_sup_eq _

private theorem step_quantile_formula {K : Finset N} {x : PartitionFiltration N}
    {a b : ℝ} (hab : a ≤ b) {P : Partition N}
    (hwb : ∀ s, x.withBlock K s = if s ≤ a then blockKer K else if s ≤ b then P else ⊤)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull K)) :
    x.quantile K r = if r ≤ blockEntropy K P then b else a := by
  unfold quantile
  simp_rw [hwb]
  split_ifs with hP
  · convert csSup_Iic (a := b) using 2
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    split_ifs with h1 h2
    · exact iff_of_true hr.2 (h1.trans hab)
    · exact iff_of_true hP h2
    · rw [blockEntropy_top]; exact iff_of_false hr.1.not_ge h2
  · convert csSup_Iic (a := a) using 2
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    split_ifs with h1 h2
    · exact iff_of_true hr.2 h1
    · exact iff_of_false hP h1
    · rw [blockEntropy_top]; exact iff_of_false hr.1.not_ge h1

theorem elemFlag_quantile_pos {I : Finset N} {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull I)) :
    (elemFlag I false d P).quantile I r = if r ≤ blockEntropy I P then d else 0 :=
  step_quantile_formula hd.le (elemFlag_withBlock_pos hd hP) hr

theorem elemFlag_quantile_neg {I : Finset N} {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull I)) :
    (elemFlag I true d P).quantile I r = if r ≤ blockEntropy I P then 0 else -d :=
  step_quantile_formula (by linarith) (elemFlag_withBlock_neg hd hP) hr

theorem elemFlag_enlarge_quantile_pos {I J : Finset N} {d : ℝ} (hd : 0 < d) {P : Partition N}
    (hP : blockKer I ≤ P) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull (I ∪ J))) :
    (elemFlag I false d P).quantile (I ∪ J) r = if r ≤ blockEntropy I P then d else 0 := by
  rw [step_quantile_formula hd.le (elemFlag_enlarge_withBlock_pos hd hP) hr,
    blockEntropy_enlarge Finset.subset_union_left hP]

theorem elemFlag_enlarge_quantile_neg {I J : Finset N} (hdj : Disjoint I J) {d : ℝ} (hd : 0 < d)
    {P : Partition N} (hP : blockKer I ≤ P) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull (I ∪ J))) :
    (elemFlag I true d P).quantile (I ∪ J) r =
      if r ≤ blockEntropy I P + entropyFull J then 0 else -d := by
  rw [step_quantile_formula (by linarith) (elemFlag_enlarge_withBlock_neg hdj hd hP) hr,
    blockEntropy_neg_enlarge hdj hP]

/-- Elementary step integral on `Ioc 0 H`: `∫_{0}^{H} (if r ≤ a then c else 0) = c * a`. -/
theorem setIntegral_ite_le {H a c : ℝ} (ha0 : 0 ≤ a) (haH : a ≤ H) :
    ∫ r in Set.Ioc 0 H, (if r ≤ a then c else 0) = c * a := by
  have hEq : Set.EqOn (fun r => if r ≤ a then c else 0)
      ((Set.Iic a).indicator (fun _ => c)) (Set.Ioc 0 H) := fun r _ => by
    simp [Set.indicator_apply]
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, setIntegral_indicator measurableSet_Iic,
    show Set.Ioc 0 H ∩ Set.Iic a = Set.Ioc 0 a by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans haH⟩, h.2⟩⟩,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha0, sub_zero, mul_comm]

/-- Elementary step integral on `Ioc 0 H`: `∫_{0}^{H} (if r ≤ a then 0 else c) = c * (H - a)`. -/
theorem setIntegral_ite_gt {H a c : ℝ} (ha0 : 0 ≤ a) (haH : a ≤ H) :
    ∫ r in Set.Ioc 0 H, (if r ≤ a then 0 else c) = c * (H - a) := by
  have hEq : Set.EqOn (fun r => if r ≤ a then 0 else c)
      ((Set.Ioi a).indicator (fun _ => c)) (Set.Ioc 0 H) := fun r _ => by
    by_cases h : r ≤ a <;> simp [Set.indicator_apply, h]
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, setIntegral_indicator measurableSet_Ioi,
    show Set.Ioc 0 H ∩ Set.Ioi a = Set.Ioc a H by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ha0.trans_lt h.1, h.2⟩, h.1⟩⟩,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le haH, mul_comm]

end ElemFlags

section MainTheorem
variable {K : Type} [Field K] {M : RankedModuleSpace.{0} K}
  {F : PartitionFiltration GridAlphabet → M.F}

theorem pairMoment_disjoint_eq_zero (chain : GramLaw IsAdmissible F)
    (prod : ProductLaw IsAdmissible F)
    {I J : Finset GridAlphabet} (hd : Disjoint I J)
    {u v : PartitionFiltration GridAlphabet} (hu : u.IsLocal I) (hv : v.IsLocal J) :
    pairMoment (F u) (F v) = 0 := by
  rw [pairMoment, (independent_of_product prod hd).joint_eq_prod
      (generatedUnit_cut hu) (generatedUnit_cut hv),
    integral_prod_mul (fun a : ℝ => a) (fun b : ℝ => b)]
  change filtrationMean (F u) * filtrationMean (F v) = 0
  rw [mean_zero_of_chain chain hu, zero_mul]

/-- General disjoint `add` derived unconditionally from `chain + prod` alone. -/
theorem add_of_chain_prod (chain : GramLaw IsAdmissible F) (prod : ProductLaw IsAdmissible F)
    {I J : Finset GridAlphabet} {x y : PartitionFiltration GridAlphabet}
    (hx : x.IsLocal I) (hy : y.IsLocal J) (hd : Disjoint I J) :
    F (x.add y) = L2Filtration.box (F x) (F y) := by
  classical
  let X := x.withBlock I
  let Y := y.withBlock J
  have hX : SatLocal I X := satLocal_of_isLocal hx
  have hY : SatLocal J Y := satLocal_of_isLocal hy
  obtain ⟨G⟩ := exists_commonGrid hX hY
  let n := G.n
  let t := G.t
  let k0 := G.k0
  let IJ := I ∪ J
  have hxy_loc : (x.add y).IsLocal IJ := local_disjoint_add hx hy hd
  let Z := (x.add y).withBlock IJ
  have hZ : SatLocal IJ Z := satLocal_of_isLocal hxy_loc
  have hZ_eq : ∀ s, Z s = X s ⊓ Y s := withBlock_add hx hy hd
  have hZ_low : ∀ s ≤ t 0, Z s = blockKer IJ := fun s hs => by
    rw [hZ_eq, G.X_low s hs, G.Y_low s hs, blockKer_union]
  have hZ_high : ∀ s > t (Fin.last n), Z s = ⊤ := fun s hs => by
    rw [hZ_eq, G.X_high s hs, G.Y_high s hs, inf_top_eq]
  have hZ_const : ∀ i : Fin n, ∀ s ∈ Set.Ioc (t i.castSucc) (t i.succ), Z s = Z (t i.succ) :=
    fun i s hs => by rw [hZ_eq, hZ_eq, G.X_const i s hs, G.Y_const i s hs]
  -- Layer lengths, partitions, and entropies
  let d (i : Fin n) : ℝ := t i.succ - t i.castSucc
  have hd_pos (i : Fin n) : 0 < d i := sub_pos.mpr (t.strictMono (Fin.castSucc_lt_succ (i := i)))
  let isNeg (i : Fin n) : Bool := decide (i.1 < k0.1)
  let A (i : Fin n) : Partition GridAlphabet := X (t i.succ)
  let B (i : Fin n) : Partition GridAlphabet := Y (t i.succ)
  let C (i : Fin n) : Partition GridAlphabet := A i ⊓ B i
  have hA_on (i : Fin n) : blockKer I ≤ A i := hX.on _
  have hB_on (i : Fin n) : blockKer J ≤ B i := hY.on _
  have hC_eq (i : Fin n) : C i = Z (t i.succ) := (hZ_eq (t i.succ)).symm
  have hC_on (i : Fin n) : blockKer IJ ≤ C i := hC_eq i ▸ hZ.on _
  let hA (i : Fin n) : ℝ := blockEntropy I (A i)
  let hB (i : Fin n) : ℝ := blockEntropy J (B i)
  let hC (i : Fin n) : ℝ := blockEntropy IJ (C i)
  have hC_add (i : Fin n) : hC i = hA i + hB i := blockEntropy_inf_disjoint hd (hA_on i) (hB_on i)
  have hH_add : entropyFull IJ = entropyFull I + entropyFull J := entropyFull_union hd
  have hA_anti : Antitone hA := fun i₁ i₂ hle =>
    blockEntropy_anti I (hX.mono (t.monotone (Fin.succ_le_succ_iff.mpr hle)))
  have hB_anti : Antitone hB := fun i₁ i₂ hle =>
    blockEntropy_anti J (hY.mono (t.monotone (Fin.succ_le_succ_iff.mpr hle)))
  have hC_anti : Antitone hC := fun i₁ i₂ hle => by
    rw [hC_add, hC_add]; exact add_le_add (hA_anti hle) (hB_anti hle)
  have hA_nn (i : Fin n) : 0 ≤ hA i := blockEntropy_nonneg _ _
  have hB_nn (i : Fin n) : 0 ≤ hB i := blockEntropy_nonneg _ _
  have hC_nn (i : Fin n) : 0 ≤ hC i := blockEntropy_nonneg _ _
  have hA_le (i : Fin n) : hA i ≤ entropyFull I := blockEntropy_le_full I (hA_on i)
  have hB_le (i : Fin n) : hB i ≤ entropyFull J := blockEntropy_le_full J (hB_on i)
  have hC_le (i : Fin n) : hC i ≤ entropyFull IJ := blockEntropy_le_full IJ (hC_on i)
  -- Elementary layer flags and prefix flags indexed by `ℕ`
  let aFlag (i : ℕ) : PartitionFiltration GridAlphabet :=
    if h : i < n then elemFlag I (isNeg ⟨i, h⟩) (d ⟨i, h⟩) (A ⟨i, h⟩) else zeroFiltration
  let bFlag (i : ℕ) : PartitionFiltration GridAlphabet :=
    if h : i < n then elemFlag J (isNeg ⟨i, h⟩) (d ⟨i, h⟩) (B ⟨i, h⟩) else zeroFiltration
  let cFlag (i : ℕ) : PartitionFiltration GridAlphabet :=
    if h : i < n then elemFlag IJ (isNeg ⟨i, h⟩) (d ⟨i, h⟩) (C ⟨i, h⟩) else zeroFiltration
  let zFlag (m : ℕ) : PartitionFiltration GridAlphabet :=
    if h : m < n + 1 then fromSat IJ (prefixSat Z t k0 ⟨m, h⟩) else zeroFiltration
  have ha_loc (i : ℕ) (hi : i < n) : (aFlag i).IsLocal I := by
    simp only [aFlag, dite_eq_left hi]; exact elemFlag_isLocal _ (hd_pos _) (hA_on _)
  have hb_loc (i : ℕ) (hi : i < n) : (bFlag i).IsLocal J := by
    simp only [bFlag, dite_eq_left hi]; exact elemFlag_isLocal _ (hd_pos _) (hB_on _)
  have hc_loc (i : ℕ) (hi : i < n) : (cFlag i).IsLocal IJ := by
    simp only [cFlag, dite_eq_left hi]; exact elemFlag_isLocal _ (hd_pos _) (hC_on _)
  have hz_loc (m : ℕ) (hm : m < n + 1) : (zFlag m).IsLocal IJ := by
    simp only [zFlag, dite_eq_left hm]
    exact isLocal_fromSat (prefixSat_satLocal hZ t k0 ⟨m, hm⟩ hZ_low)
  have hz0 : zFlag 0 = zeroFiltration := by
    simp only [zFlag, dite_eq_left (Nat.zero_lt_succ n)]
    exact prefixSat_zero t k0 hZ_low
  have hzn : zFlag n = x.add y := by
    simp only [zFlag, dite_eq_left (Nat.lt_succ_self n)]
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hlast, prefixSat_last t k0 G.t_k0 hZ_high]
    exact fromSat_withBlock hxy_loc
  -- Helper: compatibility on a common monotone chain
  have hcompat_range {K' : Finset GridAlphabet} {W : ℝ → Partition GridAlphabet} (hWm : Monotone W)
      {u v : PartitionFiltration GridAlphabet} (hu : u.IsLocal K') (hv : v.IsLocal K')
      (huW : ∀ s, u.withBlock K' s ∈ insert ⊤ (Set.range W))
      (hvW : ∀ s, v.withBlock K' s ∈ insert ⊤ (Set.range W)) : Compatible K' u v := by
    refine ⟨hu, hv, fun s₁ s₂ => ?_⟩
    rcases huW s₁ with h1 | ⟨r₁, h1⟩
    · exact Or.inr (h1 ▸ le_top)
    · rcases hvW s₂ with h2 | ⟨r₂, h2⟩
      · exact Or.inl (h2 ▸ le_top)
      · rw [← h1, ← h2]
        rcases le_total r₁ r₂ with h | h
        · exact Or.inl (hWm h)
        · exact Or.inr (hWm h)
  -- Membership of `cFlag` and `zFlag` in `insert ⊤ (Set.range Z)`
  have hc_in_Z (i : ℕ) (hi : i < n) (s : ℝ) : (cFlag i).withBlock IJ s ∈ insert ⊤ (Set.range Z) := by
    let idx : Fin n := ⟨i, hi⟩
    simp only [cFlag, dite_eq_left hi]
    cases isNeg idx
    · rw [elemFlag_withBlock_pos (hd_pos idx) (hC_on idx) s]
      split_ifs
      · exact Or.inr ⟨t 0, hZ_low (t 0) le_rfl⟩
      · exact Or.inr ⟨t idx.succ, (hC_eq idx).symm⟩
      · exact Or.inl rfl
    · rw [elemFlag_withBlock_neg (hd_pos idx) (hC_on idx) s]
      split_ifs
      · exact Or.inr ⟨t 0, hZ_low (t 0) le_rfl⟩
      · exact Or.inr ⟨t idx.succ, (hC_eq idx).symm⟩
      · exact Or.inl rfl
  have hz_in_Z (m : ℕ) (hm : m < n + 1) (s : ℝ) : (zFlag m).withBlock IJ s ∈ insert ⊤ (Set.range Z) := by
    simp only [zFlag, dite_eq_left hm]
    rw [withBlock_fromSat (prefixSat_satLocal hZ t k0 ⟨m, hm⟩ hZ_low).on]
    unfold prefixSat; split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  -- Compatibility of `x` with `aFlag i` on `I`, and `y` with `bFlag i` on `J`
  have hxa_compat (i : ℕ) (hi : i < n) : Compatible I x (aFlag i) := by
    let idx : Fin n := ⟨i, hi⟩
    refine hcompat_range hX.mono hx (ha_loc i hi) (fun s => Or.inr ⟨s, rfl⟩) (fun s => ?_)
    simp only [aFlag, dite_eq_left hi]
    cases isNeg idx
    · rw [elemFlag_withBlock_pos (hd_pos idx) (hA_on idx) s]
      split_ifs
      · exact Or.inr ⟨t 0, G.X_low (t 0) le_rfl⟩
      · exact Or.inr ⟨t idx.succ, rfl⟩
      · exact Or.inl rfl
    · rw [elemFlag_withBlock_neg (hd_pos idx) (hA_on idx) s]
      split_ifs
      · exact Or.inr ⟨t 0, G.X_low (t 0) le_rfl⟩
      · exact Or.inr ⟨t idx.succ, rfl⟩
      · exact Or.inl rfl
  have hyb_compat (i : ℕ) (hi : i < n) : Compatible J y (bFlag i) := by
    let idx : Fin n := ⟨i, hi⟩
    refine hcompat_range hY.mono hy (hb_loc i hi) (fun s => Or.inr ⟨s, rfl⟩) (fun s => ?_)
    simp only [bFlag, dite_eq_left hi]
    cases isNeg idx
    · rw [elemFlag_withBlock_pos (hd_pos idx) (hB_on idx) s]
      split_ifs
      · exact Or.inr ⟨t 0, G.Y_low (t 0) le_rfl⟩
      · exact Or.inr ⟨t idx.succ, rfl⟩
      · exact Or.inl rfl
    · rw [elemFlag_withBlock_neg (hd_pos idx) (hB_on idx) s]
      split_ifs
      · exact Or.inr ⟨t 0, G.Y_low (t 0) le_rfl⟩
      · exact Or.inr ⟨t idx.succ, rfl⟩
      · exact Or.inl rfl
  -- Compatibility of `cFlag i` with enlarged `aFlag i` and `bFlag i` on `IJ`
  have hca_compat (i : ℕ) (hi : i < n) : Compatible IJ (cFlag i) (aFlag i) := by
    let idx : Fin n := ⟨i, hi⟩
    refine ⟨hc_loc i hi, local_enlarge (ha_loc i hi) Finset.subset_union_left, fun s₁ s₂ => ?_⟩
    simp only [cFlag, aFlag, dite_eq_left hi]
    cases isNeg idx
    · rw [elemFlag_withBlock_pos (hd_pos idx) (hC_on idx) s₁,
          elemFlag_enlarge_withBlock_pos (hd_pos idx) (hA_on idx) s₂]
      have honA : blockKer IJ ≤ A idx := (blockKer_mono Finset.subset_union_left).trans (hA_on idx)
      split_ifs <;> (first
        | exact Or.inl le_rfl | exact Or.inl le_top | exact Or.inr le_top
        | exact Or.inr (hC_on idx) | exact Or.inl honA | exact Or.inl inf_le_left)
    · rw [elemFlag_withBlock_neg (hd_pos idx) (hC_on idx) s₁,
          elemFlag_enlarge_withBlock_neg hd (hd_pos idx) (hA_on idx) s₂]
      have hle : A idx ⊓ blockKer J ≤ C idx := inf_le_inf_left _ (hB_on idx)
      have honA : blockKer IJ ≤ A idx ⊓ blockKer J := by
        rw [blockKer_union]; exact inf_le_inf_right _ (hA_on idx)
      split_ifs <;> (first
        | exact Or.inl le_rfl | exact Or.inl le_top | exact Or.inr le_top
        | exact Or.inr (hC_on idx) | exact Or.inl honA | exact Or.inr hle)
  have hcb_compat (i : ℕ) (hi : i < n) : Compatible IJ (cFlag i) (bFlag i) := by
    let idx : Fin n := ⟨i, hi⟩
    refine ⟨hc_loc i hi, local_enlarge (hb_loc i hi) Finset.subset_union_right, fun s₁ s₂ => ?_⟩
    simp only [cFlag, bFlag, dite_eq_left hi]
    have hIJ_symm : J ∪ I = IJ := Finset.union_comm J I
    cases isNeg idx
    · rw [elemFlag_withBlock_pos (hd_pos idx) (hC_on idx) s₁, ← hIJ_symm,
          elemFlag_enlarge_withBlock_pos (hd_pos idx) (hB_on idx) s₂, hIJ_symm]
      have honB : blockKer IJ ≤ B idx := (blockKer_mono Finset.subset_union_right).trans (hB_on idx)
      split_ifs <;> (first
        | exact Or.inl le_rfl | exact Or.inl le_top | exact Or.inr le_top
        | exact Or.inr (hC_on idx) | exact Or.inl honB | exact Or.inl inf_le_right)
    · rw [elemFlag_withBlock_neg (hd_pos idx) (hC_on idx) s₁, ← hIJ_symm,
          elemFlag_enlarge_withBlock_neg hd.symm (hd_pos idx) (hB_on idx) s₂, hIJ_symm]
      have hle : B idx ⊓ blockKer I ≤ C idx := by
        rw [inf_comm]; exact inf_le_inf_right _ (hA_on idx)
      have honB : blockKer IJ ≤ B idx ⊓ blockKer I := by
        rw [blockKer_union, inf_comm]; exact inf_le_inf_right _ (hB_on idx)
      split_ifs <;> (first
        | exact Or.inl le_rfl | exact Or.inl le_top | exact Or.inr le_top
        | exact Or.inr (hC_on idx) | exact Or.inl honB | exact Or.inr hle)
  -- Gram evaluations of elementary flags on their native blocks and enlarged `IJ`
  have hgram_elem_self (K' : Finset GridAlphabet) (neg : Bool) {δ : ℝ} (hδ : 0 < δ)
      {P : Partition GridAlphabet} (hP : blockKer K' ≤ P) :
      gram K' (elemFlag K' neg δ P) (elemFlag K' neg δ P) =
        if neg then δ * δ * (entropyFull K' - blockEntropy K' P)
        else δ * δ * blockEntropy K' P := by
    rw [gram, intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : Set.EqOn (fun r => (elemFlag K' false δ P).quantile K' r *
          (elemFlag K' false δ P).quantile K' r)
          (fun r => if r ≤ blockEntropy K' P then δ * δ else 0) (Set.Ioc 0 (entropyFull K')) := by
        intro r hr; dsimp only; rw [elemFlag_quantile_pos hδ hP hr]; split_ifs <;> ring
      rw [setIntegral_congr_fun measurableSet_Ioc hEq,
        setIntegral_ite_le (blockEntropy_nonneg _ _) (blockEntropy_le_full K' hP)]
    · simp only [↓reduceIte]
      have hEq : Set.EqOn (fun r => (elemFlag K' true δ P).quantile K' r *
          (elemFlag K' true δ P).quantile K' r)
          (fun r => if r ≤ blockEntropy K' P then 0 else δ * δ) (Set.Ioc 0 (entropyFull K')) := by
        intro r hr; dsimp only; rw [elemFlag_quantile_neg hδ hP hr]; split_ifs <;> ring
      rw [setIntegral_congr_fun measurableSet_Ioc hEq,
        setIntegral_ite_gt (blockEntropy_nonneg _ _) (blockEntropy_le_full K' hP)]
  -- Pair moment of `aFlag i` and `bFlag i` with `cFlag i`
  have hlayer_ident (i : ℕ) (hi : i < n) :
      pairMoment (F (aFlag i)) (F (bFlag i)) = 0 ∧
      pairMoment (F (cFlag i)) (F (cFlag i)) =
        pairMoment (F (aFlag i)) (F (aFlag i)) + pairMoment (F (bFlag i)) (F (bFlag i)) ∧
      pairMoment (F (cFlag i)) (F (aFlag i)) = pairMoment (F (aFlag i)) (F (aFlag i)) ∧
      pairMoment (F (cFlag i)) (F (bFlag i)) = pairMoment (F (bFlag i)) (F (bFlag i)) := by
    let idx : Fin n := ⟨i, hi⟩
    have horth : pairMoment (F (aFlag i)) (F (bFlag i)) = 0 :=
      pairMoment_disjoint_eq_zero chain prod hd (ha_loc i hi) (hb_loc i hi)
    have haa : pairMoment (F (aFlag i)) (F (aFlag i)) =
        if isNeg idx then d idx * d idx * (entropyFull I - hA idx) else d idx * d idx * hA idx := by
      rw [compatible_pairMoment chain (compatible_self (ha_loc i hi))]
      simp only [aFlag, dite_eq_left hi]
      exact hgram_elem_self I (isNeg idx) (hd_pos idx) (hA_on idx)
    have hbb : pairMoment (F (bFlag i)) (F (bFlag i)) =
        if isNeg idx then d idx * d idx * (entropyFull J - hB idx) else d idx * d idx * hB idx := by
      rw [compatible_pairMoment chain (compatible_self (hb_loc i hi))]
      simp only [bFlag, dite_eq_left hi]
      exact hgram_elem_self J (isNeg idx) (hd_pos idx) (hB_on idx)
    have hcc : pairMoment (F (cFlag i)) (F (cFlag i)) =
        if isNeg idx then d idx * d idx * (entropyFull IJ - hC idx) else d idx * d idx * hC idx := by
      rw [compatible_pairMoment chain (compatible_self (hc_loc i hi))]
      simp only [cFlag, dite_eq_left hi]
      exact hgram_elem_self IJ (isNeg idx) (hd_pos idx) (hC_on idx)
    have hca : pairMoment (F (cFlag i)) (F (aFlag i)) = pairMoment (F (aFlag i)) (F (aFlag i)) := by
      rw [compatible_pairMoment chain (hca_compat i hi), haa]
      rw [gram, intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
      simp only [cFlag, aFlag, dite_eq_left hi]
      cases hn : isNeg idx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq : Set.EqOn (fun r => (elemFlag IJ false (d idx) (C idx)).quantile IJ r *
            (elemFlag I false (d idx) (A idx)).quantile IJ r)
            (fun r => if r ≤ hA idx then d idx * d idx else 0) (Set.Ioc 0 (entropyFull IJ)) := by
          intro r hr; dsimp only
          rw [elemFlag_quantile_pos (hd_pos idx) (hC_on idx) hr,
              elemFlag_enlarge_quantile_pos (hd_pos idx) (hA_on idx) hr]
          change (if r ≤ hC idx then d idx else 0) * (if r ≤ hA idx then d idx else 0) = _
          by_cases h1 : r ≤ hA idx
          · have h2 : r ≤ hC idx := by linarith [hC_add idx, hB_nn idx]
            simp [h1, h2]
          · simp [h1]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
            setIntegral_ite_le (hA_nn idx) ((hA_le idx).trans (by linarith [hH_add, blockEntropy_nonneg J (blockKer J)]))]
      · simp only [↓reduceIte]
        have hEq : Set.EqOn (fun r => (elemFlag IJ true (d idx) (C idx)).quantile IJ r *
            (elemFlag I true (d idx) (A idx)).quantile IJ r)
            (fun r => if r ≤ hA idx + entropyFull J then 0 else d idx * d idx) (Set.Ioc 0 (entropyFull IJ)) := by
          intro r hr; dsimp only
          rw [elemFlag_quantile_neg (hd_pos idx) (hC_on idx) hr,
              elemFlag_enlarge_quantile_neg hd (hd_pos idx) (hA_on idx) hr]
          change (if r ≤ hC idx then 0 else -(d idx)) * (if r ≤ hA idx + entropyFull J then 0 else -(d idx)) = _
          by_cases h1 : r ≤ hA idx + entropyFull J
          · simp [h1]
          · have h2 : ¬ r ≤ hC idx := by linarith [hC_add idx, hB_le idx]
            simp [h1, h2]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
            setIntegral_ite_gt (add_nonneg (hA_nn idx) (blockEntropy_nonneg _ _))
              (by linarith [hA_le idx, hH_add])]
        rw [hH_add]; ring
    have hcb : pairMoment (F (cFlag i)) (F (bFlag i)) = pairMoment (F (bFlag i)) (F (bFlag i)) := by
      rw [compatible_pairMoment chain (hcb_compat i hi), hbb]
      rw [gram, intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
      simp only [cFlag, bFlag, dite_eq_left hi]
      have hIJ_symm : J ∪ I = IJ := Finset.union_comm J I
      cases hn : isNeg idx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq : Set.EqOn (fun r => (elemFlag IJ false (d idx) (C idx)).quantile IJ r *
            (elemFlag J false (d idx) (B idx)).quantile IJ r)
            (fun r => if r ≤ hB idx then d idx * d idx else 0) (Set.Ioc 0 (entropyFull IJ)) := by
          intro r hr; dsimp only
          rw [elemFlag_quantile_pos (hd_pos idx) (hC_on idx) hr]
          have hqb : (elemFlag J false (d idx) (B idx)).quantile IJ r = if r ≤ hB idx then d idx else 0 := by
            rw [← hIJ_symm]; exact elemFlag_enlarge_quantile_pos (hd_pos idx) (hB_on idx) (hIJ_symm.symm ▸ hr)
          rw [hqb]
          change (if r ≤ hC idx then d idx else 0) * (if r ≤ hB idx then d idx else 0) = _
          by_cases h1 : r ≤ hB idx
          · have h2 : r ≤ hC idx := by linarith [hC_add idx, hA_nn idx]
            simp [h1, h2]
          · simp [h1]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
            setIntegral_ite_le (hB_nn idx) ((hB_le idx).trans (by linarith [hH_add, blockEntropy_nonneg I (blockKer I)]))]
      · simp only [↓reduceIte]
        have hEq : Set.EqOn (fun r => (elemFlag IJ true (d idx) (C idx)).quantile IJ r *
            (elemFlag J true (d idx) (B idx)).quantile IJ r)
            (fun r => if r ≤ hB idx + entropyFull I then 0 else d idx * d idx) (Set.Ioc 0 (entropyFull IJ)) := by
          intro r hr; dsimp only
          rw [elemFlag_quantile_neg (hd_pos idx) (hC_on idx) hr]
          have hqb : (elemFlag J true (d idx) (B idx)).quantile IJ r =
              if r ≤ hB idx + entropyFull I then 0 else -(d idx) := by
            rw [← hIJ_symm]
            exact elemFlag_enlarge_quantile_neg hd.symm (hd_pos idx) (hB_on idx) (hIJ_symm.symm ▸ hr)
          rw [hqb]
          change (if r ≤ hC idx then 0 else -(d idx)) * (if r ≤ hB idx + entropyFull I then 0 else -(d idx)) = _
          by_cases h1 : r ≤ hB idx + entropyFull I
          · simp [h1]
          · have h2 : ¬ r ≤ hC idx := by linarith [hC_add idx, hA_le idx]
            simp [h1, h2]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
            setIntegral_ite_gt (add_nonneg (hB_nn idx) (blockEntropy_nonneg _ _))
              (by linarith [hB_le idx, hH_add])]
        rw [hH_add]; ring
    refine ⟨horth, ?_, hca, hcb⟩
    rw [hcc, haa, hbb, hC_add, hH_add]
    cases isNeg idx <;> simp <;> ring
  -- Pointwise quantile formulas for `cFlag i` on `IJ`, `aFlag i` on `I`, `bFlag i` on `J`
  have hq_c (i : Fin n) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull IJ)) :
      (cFlag i.1).quantile IJ r =
        if i.1 < k0.1 then (if r ≤ hC i then 0 else -d i) else (if r ≤ hC i then d i else 0) := by
    simp only [cFlag, dite_eq_left i.2]
    by_cases hlt : i.1 < k0.1
    · have : isNeg i = true := by simp [isNeg, hlt]
      rw [this, ite_eq_left hlt]; exact elemFlag_quantile_neg (hd_pos i) (hC_on i) hr
    · have : isNeg i = false := by simp [isNeg, hlt]
      rw [this, ite_eq_right hlt]; exact elemFlag_quantile_pos (hd_pos i) (hC_on i) hr
  have hq_a (i : Fin n) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull I)) :
      (aFlag i.1).quantile I r =
        if i.1 < k0.1 then (if r ≤ hA i then 0 else -d i) else (if r ≤ hA i then d i else 0) := by
    simp only [aFlag, dite_eq_left i.2]
    by_cases hlt : i.1 < k0.1
    · have : isNeg i = true := by simp [isNeg, hlt]
      rw [this, ite_eq_left hlt]; exact elemFlag_quantile_neg (hd_pos i) (hA_on i) hr
    · have : isNeg i = false := by simp [isNeg, hlt]
      rw [this, ite_eq_right hlt]; exact elemFlag_quantile_pos (hd_pos i) (hA_on i) hr
  have hq_b (i : Fin n) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull J)) :
      (bFlag i.1).quantile J r =
        if i.1 < k0.1 then (if r ≤ hB i then 0 else -d i) else (if r ≤ hB i then d i else 0) := by
    simp only [bFlag, dite_eq_left i.2]
    by_cases hlt : i.1 < k0.1
    · have : isNeg i = true := by simp [isNeg, hlt]
      rw [this, ite_eq_left hlt]; exact elemFlag_quantile_neg (hd_pos i) (hB_on i) hr
    · have : isNeg i = false := by simp [isNeg, hlt]
      rw [this, ite_eq_right hlt]; exact elemFlag_quantile_pos (hd_pos i) (hB_on i) hr
  -- Prefix quantile step identity
  have hprefix_q (i : ℕ) (hi : i < n) {r : ℝ} (hr : r ∈ Set.Ioc 0 (entropyFull IJ)) :
      (zFlag (i + 1)).quantile IJ r = (zFlag i).quantile IJ r + (cFlag i).quantile IJ r := by
    let idx : Fin n := ⟨i, hi⟩
    have hm1 : i < n + 1 := Nat.lt_succ_of_lt hi
    have hm2 : i + 1 < n + 1 := Nat.succ_lt_succ hi
    simp only [zFlag, dite_eq_left hm1, dite_eq_left hm2]
    obtain ⟨j₁, hiff₁, hq₁⟩ := prefixSat_quantile hZ t k0 ⟨i, hm1⟩ hZ_low hZ_high hZ_const hr
    obtain ⟨j₂, hiff₂, hq₂⟩ := prefixSat_quantile hZ t k0 ⟨i + 1, hm2⟩ hZ_low hZ_high hZ_const hr
    have hj_eq : j₁ = j₂ := by
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hj1lt : j₁.1 < n := by omega
        let w : Fin n := ⟨j₁.1, hj1lt⟩
        have h1 : ¬ r ≤ blockEntropy IJ (Z (t w.succ)) := fun h => Nat.lt_irrefl j₁.1 ((hiff₁ w).mp h)
        have h2 : r ≤ blockEntropy IJ (Z (t w.succ)) := (hiff₂ w).mpr hlt
        exact h1 h2
      · have hj2lt : j₂.1 < n := by omega
        let w : Fin n := ⟨j₂.1, hj2lt⟩
        have h1 : ¬ r ≤ blockEntropy IJ (Z (t w.succ)) := fun h => Nat.lt_irrefl j₂.1 ((hiff₂ w).mp h)
        have h2 : r ≤ blockEntropy IJ (Z (t w.succ)) := (hiff₁ w).mpr hgt
        exact h1 h2
    subst hj_eq
    rw [hq₁, hq₂, hq_c idx hr]
    have hci : r ≤ hC idx ↔ i < j₁.1 := by
      change r ≤ blockEntropy IJ (C idx) ↔ idx.1 < j₁.1
      rw [hC_eq idx]; exact hiff₁ idx
    simp only [hci]
    have hcs : idx.castSucc = ⟨i, hm1⟩ := rfl
    have hsc : idx.succ = ⟨i + 1, hm2⟩ := rfl
    change _ = _ + (if i < k0.1 then if i < j₁.1 then 0 else -(t ⟨i + 1, hm2⟩ - t ⟨i, hm1⟩)
      else if i < j₁.1 then t ⟨i + 1, hm2⟩ - t ⟨i, hm1⟩ else 0)
    by_cases hk : i < k0.1
    · have hm_k1 : min (⟨i, hm1⟩ : Fin (n + 1)) k0 = ⟨i, hm1⟩ := min_eq_left (Fin.le_def.mpr hk.le)
      have hm_k2 : min (⟨i + 1, hm2⟩ : Fin (n + 1)) k0 = ⟨i + 1, hm2⟩ := min_eq_left (Fin.le_def.mpr hk)
      rw [hm_k1, hm_k2, ite_eq_left hk]
      by_cases hj : i < j₁.1
      · have hm_j1 : min (⟨i, hm1⟩ : Fin (n + 1)) j₁ = ⟨i, hm1⟩ := min_eq_left (Fin.le_def.mpr hj.le)
        have hm_j2 : min (⟨i + 1, hm2⟩ : Fin (n + 1)) j₁ = ⟨i + 1, hm2⟩ := min_eq_left (Fin.le_def.mpr hj)
        rw [hm_j1, hm_j2, ite_eq_left hj]; ring
      · have hm_j1 : min (⟨i, hm1⟩ : Fin (n + 1)) j₁ = j₁ := min_eq_right (Fin.le_def.mpr (not_lt.mp hj))
        have hm_j2 : min (⟨i + 1, hm2⟩ : Fin (n + 1)) j₁ = j₁ :=
          min_eq_right (Fin.le_def.mpr (Nat.le_succ_of_le (not_lt.mp hj)))
        rw [hm_j1, hm_j2, ite_eq_right hj]; ring
    · have hm_k1 : min (⟨i, hm1⟩ : Fin (n + 1)) k0 = k0 := min_eq_right (Fin.le_def.mpr (not_lt.mp hk))
      have hm_k2 : min (⟨i + 1, hm2⟩ : Fin (n + 1)) k0 = k0 :=
        min_eq_right (Fin.le_def.mpr (Nat.le_succ_of_le (not_lt.mp hk)))
      rw [hm_k1, hm_k2, ite_eq_right hk]
      by_cases hj : i < j₁.1
      · have hm_j1 : min (⟨i, hm1⟩ : Fin (n + 1)) j₁ = ⟨i, hm1⟩ := min_eq_left (Fin.le_def.mpr hj.le)
        have hm_j2 : min (⟨i + 1, hm2⟩ : Fin (n + 1)) j₁ = ⟨i + 1, hm2⟩ := min_eq_left (Fin.le_def.mpr hj)
        rw [hm_j1, hm_j2, ite_eq_left hj]; ring
      · have hm_j1 : min (⟨i, hm1⟩ : Fin (n + 1)) j₁ = j₁ := min_eq_right (Fin.le_def.mpr (not_lt.mp hj))
        have hm_j2 : min (⟨i + 1, hm2⟩ : Fin (n + 1)) j₁ = j₁ :=
          min_eq_right (Fin.le_def.mpr (Nat.le_succ_of_le (not_lt.mp hj)))
        rw [hm_j1, hm_j2, ite_eq_right hj]; ring
  -- Pairwise layer Gram additivity: `gram IJ c_i c_j = gram I a_i a_j + gram J b_i b_j`
  have hgram_pair (i j : Fin n) :
      gram IJ (cFlag i.1) (cFlag j.1) = gram I (aFlag i.1) (aFlag j.1) + gram J (bFlag i.1) (bFlag j.1) := by
    -- Evaluate each of the three Gram integrals directly by sign cases
    have eval_pair {K' : Finset GridAlphabet} {u v : PartitionFiltration GridAlphabet}
        {h₁ h₂ : ℝ} (hh1_nn : 0 ≤ h₁) (hh2_nn : 0 ≤ h₂)
        (hh1_le : h₁ ≤ entropyFull K') (hh2_le : h₂ ≤ entropyFull K')
        (hord : (i.1 < j.1 → h₂ ≤ h₁) ∧ (j.1 < i.1 → h₁ ≤ h₂))
        (hu : ∀ r ∈ Set.Ioc 0 (entropyFull K'), u.quantile K' r =
          if i.1 < k0.1 then (if r ≤ h₁ then 0 else -d i) else (if r ≤ h₁ then d i else 0))
        (hv : ∀ r ∈ Set.Ioc 0 (entropyFull K'), v.quantile K' r =
          if j.1 < k0.1 then (if r ≤ h₂ then 0 else -d j) else (if r ≤ h₂ then d j else 0)) :
        gram K' u v =
          if i.1 < k0.1 then
            (if j.1 < k0.1 then (d i * d j) * (entropyFull K' - max h₁ h₂) else 0)
          else
            (if j.1 < k0.1 then 0 else (d i * d j) * min h₁ h₂) := by
      rw [gram, intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
      by_cases hi : i.1 < k0.1 <;> by_cases hj : j.1 < k0.1
      · simp only [hi, hj, ↓reduceIte]
        have hEq : Set.EqOn (fun r => u.quantile K' r * v.quantile K' r)
            (fun r => if r ≤ max h₁ h₂ then 0 else d i * d j) (Set.Ioc 0 (entropyFull K')) := by
          intro r hr; dsimp only; rw [hu r hr, hv r hr, ite_eq_left hi, ite_eq_left hj]
          by_cases h1 : r ≤ h₁ <;> by_cases h2 : r ≤ h₂
          · simp [h1, h2, le_max_of_le_left h1]
          · simp [h1, h2, le_max_of_le_left h1]
          · simp [h1, h2, le_max_of_le_right h2]
          · have : ¬ r ≤ max h₁ h₂ := by simp [h1, h2]
            simp [h1, h2, this]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
          setIntegral_ite_gt (le_max_of_le_left hh1_nn) (max_le hh1_le hh2_le)]
      · simp only [hi, hj, ↓reduceIte]
        have hlt : i.1 < j.1 := by omega
        have h21 : h₂ ≤ h₁ := hord.1 hlt
        have hEq : Set.EqOn (fun r => u.quantile K' r * v.quantile K' r)
            (fun _ => 0) (Set.Ioc 0 (entropyFull K')) := by
          intro r hr; dsimp only; rw [hu r hr, hv r hr, ite_eq_left hi, ite_eq_right hj]
          by_cases h1 : r ≤ h₁
          · simp [h1]
          · have h2 : ¬ r ≤ h₂ := by linarith
            simp [h1, h2]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_zero]
      · simp only [hi, hj, ↓reduceIte]
        have hlt : j.1 < i.1 := by omega
        have h12 : h₁ ≤ h₂ := hord.2 hlt
        have hEq : Set.EqOn (fun r => u.quantile K' r * v.quantile K' r)
            (fun _ => 0) (Set.Ioc 0 (entropyFull K')) := by
          intro r hr; dsimp only; rw [hu r hr, hv r hr, ite_eq_right hi, ite_eq_left hj]
          by_cases h2 : r ≤ h₂
          · simp [h2]
          · have h1 : ¬ r ≤ h₁ := by linarith
            simp [h1, h2]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_zero]
      · simp only [hi, hj, ↓reduceIte]
        have hEq : Set.EqOn (fun r => u.quantile K' r * v.quantile K' r)
            (fun r => if r ≤ min h₁ h₂ then d i * d j else 0) (Set.Ioc 0 (entropyFull K')) := by
          intro r hr; dsimp only; rw [hu r hr, hv r hr, ite_eq_right hi, ite_eq_right hj]
          by_cases h1 : r ≤ h₁ <;> by_cases h2 : r ≤ h₂
          · simp [h1, h2, le_min h1 h2]
          · have : ¬ r ≤ min h₁ h₂ := fun h => h2 (h.trans (min_le_right _ _))
            simp [h1, h2, this]
          · have : ¬ r ≤ min h₁ h₂ := fun h => h1 (h.trans (min_le_left _ _))
            simp [h1, h2, this]
          · have : ¬ r ≤ min h₁ h₂ := fun h => h1 (h.trans (min_le_left _ _))
            simp [h1, h2, this]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
          setIntegral_ite_le (le_min hh1_nn hh2_nn) ((min_le_left _ _).trans hh1_le)]
    have hC_val := eval_pair (hC_nn i) (hC_nn j) (hC_le i) (hC_le j)
      ⟨fun h => hC_anti (Fin.le_def.mpr h.le), fun h => hC_anti (Fin.le_def.mpr h.le)⟩
      (fun _ hr => hq_c i hr) (fun _ hr => hq_c j hr)
    have hA_val := eval_pair (hA_nn i) (hA_nn j) (hA_le i) (hA_le j)
      ⟨fun h => hA_anti (Fin.le_def.mpr h.le), fun h => hA_anti (Fin.le_def.mpr h.le)⟩
      (fun _ hr => hq_a i hr) (fun _ hr => hq_a j hr)
    have hB_val := eval_pair (hB_nn i) (hB_nn j) (hB_le i) (hB_le j)
      ⟨fun h => hB_anti (Fin.le_def.mpr h.le), fun h => hB_anti (Fin.le_def.mpr h.le)⟩
      (fun _ hr => hq_b i hr) (fun _ hr => hq_b j hr)
    rw [hC_val, hA_val, hB_val]
    have hmax : max (hC i) (hC j) = max (hA i) (hA j) + max (hB i) (hB j) := by
      rcases le_total i j with hle | hle
      · rw [max_eq_left (hC_anti hle), max_eq_left (hA_anti hle), max_eq_left (hB_anti hle), hC_add]
      · rw [max_eq_right (hC_anti hle), max_eq_right (hA_anti hle), max_eq_right (hB_anti hle), hC_add]
    have hmin : min (hC i) (hC j) = min (hA i) (hA j) + min (hB i) (hB j) := by
      rcases le_total i j with hle | hle
      · rw [min_eq_right (hC_anti hle), min_eq_right (hA_anti hle), min_eq_right (hB_anti hle), hC_add]
      · rw [min_eq_left (hC_anti hle), min_eq_left (hA_anti hle), min_eq_left (hB_anti hle), hC_add]
    split_ifs
    · rw [hH_add, hmax]; ring
    · ring
    · ring
    · rw [hmin]; ring
  -- Finite-sum integral helper
  have setIntegral_finset_sum {S : Set ℝ} (s : Finset (Fin n)) (g : Fin n → ℝ → ℝ)
      (hg : ∀ i ∈ s, IntegrableOn (g i) S) :
      ∫ r in S, ∑ i ∈ s, g i r = ∑ i ∈ s, ∫ r in S, g i r := by
    suffices IntegrableOn (fun r => ∑ i ∈ s, g i r) S ∧
        ∫ r in S, ∑ i ∈ s, g i r = ∑ i ∈ s, ∫ r in S, g i r from this.2
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hga : IntegrableOn (g a) S := hg a (Finset.mem_insert_self a s)
      obtain ⟨hgs, heq⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      simp only [Finset.sum_insert ha]
      exact ⟨hga.add hgs, (integral_add hga hgs).trans (by rw [heq])⟩
  -- Helper: expanding `gram K' u u` when `q_u = ∑ i : Fin n, q_{f i}`
  have hgram_sum_right {K' : Finset GridAlphabet} {u : PartitionFiltration GridAlphabet}
      (hu : u.IsLocal K') (f : Fin n → PartitionFiltration GridAlphabet)
      (hf : ∀ i, (f i).IsLocal K')
      (hsum : ∀ r ∈ Set.Ioc 0 (entropyFull K'), u.quantile K' r = ∑ i : Fin n, (f i).quantile K' r) :
      gram K' u u = ∑ i : Fin n, gram K' u (f i) := by
    have hint (i : Fin n) :
        IntegrableOn (fun r => u.quantile K' r * (f i).quantile K' r) (Set.Ioc 0 (entropyFull K')) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (blockEntropy_nonneg _ _)).mp
        (gram_product_integrable hu (hf i))
    simp only [gram, intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
    rw [← setIntegral_finset_sum Finset.univ (fun i r => u.quantile K' r * (f i).quantile K' r) (fun i _ => hint i)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [hsum r hr, Finset.mul_sum]
  have hgram_double_sum {K' : Finset GridAlphabet} {u : PartitionFiltration GridAlphabet}
      (hu : u.IsLocal K') (f : Fin n → PartitionFiltration GridAlphabet)
      (hf : ∀ i, (f i).IsLocal K')
      (hsum : ∀ r ∈ Set.Ioc 0 (entropyFull K'), u.quantile K' r = ∑ i : Fin n, (f i).quantile K' r) :
      gram K' u u = ∑ i : Fin n, ∑ j : Fin n, gram K' (f i) (f j) := by
    rw [hgram_sum_right hu f hf hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hint (i : Fin n) :
        IntegrableOn (fun r => (f j).quantile K' r * (f i).quantile K' r) (Set.Ioc 0 (entropyFull K')) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (blockEntropy_nonneg _ _)).mp
        (gram_product_integrable (hf j) (hf i))
    simp only [gram, intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
    rw [← setIntegral_finset_sum Finset.univ (fun i r => (f j).quantile K' r * (f i).quantile K' r) (fun i _ => hint i)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [hsum r hr, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- Pointwise layer sum for `x`, `y`, and `x.add y`
  have hsum_x : ∀ r ∈ Set.Ioc 0 (entropyFull I),
      x.quantile I r = ∑ i : Fin n, (aFlag i.1).quantile I r := fun r hr => by
    rw [quantile_eq_sum_layers hx t k0 G.t_k0 G.X_low G.X_high G.X_const hr]
    exact Finset.sum_congr rfl fun i _ => (hq_a i hr).symm
  have hsum_y : ∀ r ∈ Set.Ioc 0 (entropyFull J),
      y.quantile J r = ∑ i : Fin n, (bFlag i.1).quantile J r := fun r hr => by
    rw [quantile_eq_sum_layers hy t k0 G.t_k0 G.Y_low G.Y_high G.Y_const hr]
    exact Finset.sum_congr rfl fun i _ => (hq_b i hr).symm
  have hsum_xy : ∀ r ∈ Set.Ioc 0 (entropyFull IJ),
      (x.add y).quantile IJ r = ∑ i : Fin n, (cFlag i.1).quantile IJ r := fun r hr => by
    rw [quantile_eq_sum_layers hxy_loc t k0 G.t_k0 hZ_low hZ_high hZ_const hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq_c i hr]
    have hCi : hC i = blockEntropy IJ ((x.add y).withBlock IJ (t i.succ)) := congrArg (blockEntropy IJ) (hC_eq i)
    rw [hCi]
  -- Now apply `Pruning.Normal.flag_add`!
  rw [← hzn]
  refine Pruning.Normal.flag_add (L2Filtration.box) pairMoment filtrationConeRules
    n (F x) (F y) (fun i => F (aFlag i)) (fun i => F (bFlag i))
    (fun i => F (cFlag i)) (fun m => F (zFlag m)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `orth`
    exact pairMoment_disjoint_eq_zero chain prod hd hx hy
  · -- `total`
    rw [hzn, compatible_pairMoment chain (compatible_self hxy_loc),
      compatible_pairMoment chain (compatible_self hx),
      compatible_pairMoment chain (compatible_self hy),
      hgram_double_sum hxy_loc (fun i : Fin n => cFlag i.1) (fun i => hc_loc i.1 i.2) hsum_xy,
      hgram_double_sum hx (fun i : Fin n => aFlag i.1) (fun i => ha_loc i.1 i.2) hsum_x,
      hgram_double_sum hy (fun i : Fin n => bFlag i.1) (fun i => hb_loc i.1 i.2) hsum_y,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hgram_pair i j
  · -- `init`
    rw [hz0]
    have h0loc : (zeroFiltration : PartitionFiltration GridAlphabet).IsLocal ∅ :=
      Pruning.Xor.stepLocal le_top
    rw [pairMoment_disjoint_eq_zero chain prod (Finset.disjoint_empty_right I) hx h0loc,
        pairMoment_disjoint_eq_zero chain prod (Finset.disjoint_empty_right J) hy h0loc, add_zero]
  · -- `layer`
    exact hlayer_ident
  · -- `prefixes`
    intro i hi
    have hm1 : i < n + 1 := Nat.lt_succ_of_lt hi
    have hm2 : i + 1 < n + 1 := Nat.succ_lt_succ hi
    have h12 : Compatible IJ (zFlag (i + 1)) (zFlag i) :=
      hcompat_range hZ.mono (hz_loc (i + 1) hm2) (hz_loc i hm1) (hz_in_Z (i + 1) hm2) (hz_in_Z i hm1)
    have h1c : Compatible IJ (zFlag (i + 1)) (cFlag i) :=
      hcompat_range hZ.mono (hz_loc (i + 1) hm2) (hc_loc i hi) (hz_in_Z (i + 1) hm2) (hc_in_Z i hi)
    have h2c : Compatible IJ (zFlag i) (cFlag i) :=
      hcompat_range hZ.mono (hz_loc i hm1) (hc_loc i hi) (hz_in_Z i hm1) (hc_in_Z i hi)
    rw [compatible_pairMoment chain (compatible_self (hz_loc (i + 1) hm2)),
        compatible_pairMoment chain (compatible_self (hz_loc i hm1)),
        compatible_pairMoment chain (compatible_self (hc_loc i hi)),
        compatible_pairMoment chain h2c, compatible_pairMoment chain h12,
        compatible_pairMoment chain h1c]
    have hb := blockEntropy_nonneg IJ (blockKer IJ)
    have int1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (gram_product_integrable (hz_loc i hm1) (hz_loc i hm1))
    have int2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (gram_product_integrable (hc_loc i hi) (hc_loc i hi))
    have int3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (gram_product_integrable (hz_loc i hm1) (hc_loc i hi))
    have int4 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (gram_product_integrable (hz_loc (i + 1) hm2) (hz_loc i hm1))
    have int5 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (gram_product_integrable (hz_loc (i + 1) hm2) (hc_loc i hi))
    have int12 : IntegrableOn (fun r => (zFlag i).quantile IJ r * (zFlag i).quantile IJ r +
        (cFlag i).quantile IJ r * (cFlag i).quantile IJ r) (Set.Ioc 0 (blockEntropy IJ (blockKer IJ))) :=
      int1.add int2
    have int3' : IntegrableOn (fun r => 2 * ((zFlag i).quantile IJ r * (cFlag i).quantile IJ r))
        (Set.Ioc 0 (blockEntropy IJ (blockKer IJ))) := int3.const_mul 2
    simp only [gram, intervalIntegral.integral_of_le hb]
    constructor
    · rw [← integral_add int1 int2, ← integral_const_mul, ← integral_add int12 int3']
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [hprefix_q i hi hr]; ring
    · rw [← integral_add int4 int5]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [hprefix_q i hi hr]; ring
  · -- `cross`
    intro i hi
    exact ⟨pairMoment_disjoint_eq_zero chain prod hd hx (hb_loc i hi),
           pairMoment_disjoint_eq_zero chain prod hd.symm hy (ha_loc i hi)⟩
  · -- `sum`
    rw [Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun i => pairMoment (F x) (F (aFlag i))),
        ← Fin.sum_univ_eq_sum_range (fun i => pairMoment (F y) (F (bFlag i)))]
    have hsumX : ∑ i : Fin n, pairMoment (F x) (F (aFlag i.1)) = pairMoment (F x) (F x) := by
      rw [compatible_pairMoment chain (compatible_self hx),
          hgram_sum_right hx (fun i : Fin n => aFlag i.1) (fun i => ha_loc i.1 i.2) hsum_x]
      exact Finset.sum_congr rfl fun i _ => compatible_pairMoment chain (hxa_compat i.1 i.2)
    have hsumY : ∑ i : Fin n, pairMoment (F y) (F (bFlag i.1)) = pairMoment (F y) (F y) := by
      rw [compatible_pairMoment chain (compatible_self hy),
          hgram_sum_right hy (fun i : Fin n => bFlag i.1) (fun i => hb_loc i.1 i.2) hsum_y]
      exact Finset.sum_congr rfl fun i _ => compatible_pairMoment chain (hyb_compat i.1 i.2)
    rw [hsumX, hsumY]

/-- All-pairs normality derived from `chain + prod + RowPower` WITHOUT an `add` assumption! -/
theorem normal_of_chain_prod_rowPower (chain : GramLaw IsAdmissible F)
    (prod : ProductLaw IsAdmissible F) (pw : Pruning.Normal.RowPower F) : NormalLaw F :=
  normal_of_rowPower chain prod (fun _ _ _ _ hx hy hd => add_of_chain_prod chain prod hx hy hd) pw

end MainTheorem

end Shtukas.SevenField
