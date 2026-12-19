module

public import Shtukas.FrontAConvAndCone

@[expose] public section

/-! Finite-grid copy and admissibility lemmas for the two-copy power test.
    Compare P/M73749:41–66 and P/M85227:58–80. -/

open Shtukas.AlpogeCore.Stage3 Set
open PartitionFiltration
noncomputable section
namespace Shtukas.FrontA

section Locality
variable {N : Type} [SizedAlphabet N] [DecidableEq N] {I J : Finset N}
  {x y : PartitionFiltration N}

theorem local_enlarge (hx : x.IsLocal I) (h : I ⊆ J) : x.IsLocal J := by
  refine ⟨hx.mono,hx.finite,hx.left,hx.low,hx.high,?_,?_⟩
  · intro t ht
    exact (show blockKer J ≤ blockKer I from fun a b e =>
      blockKer_iff.mpr fun n hn => blockKer_iff.mp e n (h hn)).trans (hx.pos t ht)
  · intro t ht
    refine le_antisymm (le_inf le_sup_left ?_) ?_
    · intro a b e
      have he := (hx.neg t ht).le e
      exact outsideKer_iff.mpr fun n hn => outsideKer_iff.mp he.2 n (fun hn' => hn (h hn'))
    · intro a b e
      have h₁ : x t ⊔ blockKer J ≤ x.withBlock I t := sup_le le_sup_left
        ((show blockKer J ≤ blockKer I from fun a b e => blockKer_iff.mpr fun n hn => blockKer_iff.mp e n (h hn)).trans le_sup_right)
      have h₂ : x t ⊔ blockKer J ≤ blockKer (J \ I) := sup_le
        (fun a b e => blockKer_iff.mpr fun n hn => outsideKer_iff.mp ((hx.neg t ht).le e).2 n (Finset.mem_sdiff.mp hn).2)
        (fun a b e => blockKer_iff.mpr fun n hn => blockKer_iff.mp e n (Finset.mem_sdiff.mp hn).1)
      exact (hx.neg t ht).ge ⟨h₁ e.1, outsideKer_iff.mpr fun n hn => by
        by_cases hj : n ∈ J
        · exact blockKer_iff.mp (h₂ e.1) n (Finset.mem_sdiff.mpr ⟨hj,hn⟩)
        · exact outsideKer_iff.mp e.2 n hj⟩

omit [DecidableEq N] in
theorem move_le_iff (g : Equiv.Perm (Config N)) (A B : Partition N) :
    A.move g ≤ B.move g ↔ A ≤ B := by
  constructor
  · intro h a b e
    have he : A.move g (g a) (g b) := by
      change A (g.symm (g a)) (g.symm (g b)); simpa using e
    have hb : B (g.symm (g a)) (g.symm (g b)) := h he
    simpa using hb
  · exact fun h a b e => h e

def partitionMoveIso (g : Equiv.Perm (Config N)) : Partition N ≃o Partition N where
  toFun := Partition.move g
  invFun := Partition.move g.symm
  left_inv A := by ext a b; change A (g.symm (g a)) (g.symm (g b)) ↔ A a b; simp
  right_inv A := by ext a b; change A (g (g.symm a)) (g (g.symm b)) ↔ A a b; simp
  map_rel_iff' {a b} := move_le_iff g a b

omit [DecidableEq N] in
theorem local_move (hx : x.IsLocal I) (g : Equiv.Perm (Config N))
    (hI : (blockKer I).move g = blockKer J) (hJ : (outsideKer I).move g = outsideKer J) :
    (x.move g).IsLocal J := by
  let e := partitionMoveIso g
  have eq (t : ℝ) : (x.move g) t = e (x t) := rfl
  refine ⟨e.monotone.comp hx.mono, (hx.finite.image e).subset ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨x t,⟨t,rfl⟩,rfl⟩
  · intro t
    obtain ⟨ε,hε,h⟩ := hx.left t
    exact ⟨ε,hε,fun s hs => congrArg e (h s hs)⟩
  · obtain ⟨t,ht⟩ := hx.low
    exact ⟨t,by rw [eq,ht,e.map_bot]⟩
  · obtain ⟨t,ht⟩ := hx.high
    exact ⟨t,by rw [eq,ht,e.map_top]⟩
  · intro t ht
    change blockKer J ≤ e (x t)
    rw [← hI]
    exact e.monotone (hx.pos t ht)
  · intro t ht
    have hh := congrArg e (hx.neg t ht)
    simp only [withBlock, e.map_inf, e.map_sup] at hh
    change e (x t) = (e (x t) ⊔ blockKer J) ⊓ outsideKer J
    rw [show e (blockKer I) = blockKer J from hI, show e (outsideKer I) = outsideKer J from hJ] at hh
    exact hh

private theorem neg_add_formula (hx : x.IsLocal I) (hy : y.IsLocal J) (hd : Disjoint I J) {t : ℝ} (ht : t ≤ 0) :
    x t ⊔ y t = (x.withBlock I t ⊓ y.withBlock J t) ⊓ outsideKer (I ∪ J) := by
  have key (a b : Config N) (e : x t a b) : y.withBlock J t a b := by
    apply (show blockKer J ≤ y.withBlock J t from le_sup_right)
    exact blockKer_iff.mpr fun n hn => outsideKer_iff.mp ((hx.neg t ht).le e).2 n
      (fun hi => Finset.disjoint_left.mp hd hi hn)
  have key' (a b : Config N) (e : y t a b) : x.withBlock I t a b := by
    apply (show blockKer I ≤ x.withBlock I t from le_sup_right)
    exact blockKer_iff.mpr fun n hn => outsideKer_iff.mp ((hy.neg t ht).le e).2 n
      (fun hj => Finset.disjoint_left.mp hd hn hj)
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro a b e
    exact ⟨⟨(show x t ≤ x.withBlock I t from le_sup_left) e,key a b e⟩,outsideKer_iff.mpr fun n hn =>
      outsideKer_iff.mp ((hx.neg t ht).le e).2 n (fun hi => hn (Finset.mem_union_left _ hi))⟩
  · intro a b e
    exact ⟨⟨key' a b e,(show y t ≤ y.withBlock J t from le_sup_left) e⟩,outsideKer_iff.mpr fun n hn =>
      outsideKer_iff.mp ((hy.neg t ht).le e).2 n (fun hj => hn (Finset.mem_union_right _ hj))⟩
  · intro a b e
    let c : Config N := fun n => if n ∈ I then b n else a n
    have cb : blockKer I c b := blockKer_iff.mpr fun n hn => by simp [c,hn]
    have ac : outsideKer I a c := outsideKer_iff.mpr fun n hn => by simp [c,hn]
    have bJ : blockKer J a c := blockKer_iff.mpr fun n hn => by
      simp [c,show n ∉ I from fun hi => Finset.disjoint_left.mp hd hi hn]
    have coJ : outsideKer J c b := outsideKer_iff.mpr fun n hn => by
      by_cases hi : n ∈ I
      · simp [c,hi]
      · simp [c,hi,outsideKer_iff.mp e.2 n (Finset.notMem_union.mpr ⟨hi,hn⟩)]
    have ac' : x t a c := (hx.neg t ht).ge ⟨(x.withBlock I t).trans' e.1.1
      ((x.withBlock I t).symm' ((show blockKer I ≤ x.withBlock I t from le_sup_right) cb)),ac⟩
    have cb' : y t c b := (hy.neg t ht).ge ⟨(y.withBlock J t).trans'
      ((y.withBlock J t).symm' ((show blockKer J ≤ y.withBlock J t from le_sup_right) bJ)) e.1.2,coJ⟩
    exact (x t ⊔ y t).trans' ((show x t ≤ x t ⊔ y t from le_sup_left) ac')
      ((show y t ≤ x t ⊔ y t from le_sup_right) cb')

theorem local_disjoint_add (hx : x.IsLocal I) (hy : y.IsLocal J) (hd : Disjoint I J) :
    (x.add y).IsLocal (I ∪ J) := by
  constructor
  · intro a b hab
    unfold add
    split_ifs with ha hb
    · exact sup_le_sup (hx.mono hab) (hy.mono hab)
    · have bx : x.withBlock I a ≤ x b := sup_le (hx.mono hab) (hx.pos b (not_le.mp hb))
      have by' : y.withBlock J a ≤ y b := sup_le (hy.mono hab) (hy.pos b (not_le.mp hb))
      rw [neg_add_formula hx hy hd ha]
      exact inf_le_left.trans (inf_le_inf bx by')
    · exfalso; linarith
    · exact inf_le_inf (hx.mono hab) (hy.mono hab)
  · refine ((hx.finite.prod hy.finite).image (fun p : Partition N × Partition N => p.1 ⊔ p.2) |>.union
      ((hx.finite.prod hy.finite).image fun p : Partition N × Partition N => p.1 ⊓ p.2)).subset ?_
    rintro _ ⟨t,rfl⟩
    have ht : (x t,y t) ∈ range x ×ˢ range y := ⟨⟨t,rfl⟩,⟨t,rfl⟩⟩
    rw [add]; split
    · exact Or.inl ⟨_,ht,rfl⟩
    · exact Or.inr ⟨_,ht,rfl⟩
  · intro t
    obtain ⟨ε,hε,h⟩ := hx.left t
    obtain ⟨δ,hδ,k⟩ := hy.left t
    by_cases ht : t ≤ 0
    · refine ⟨min ε δ, lt_min hε hδ, fun a ha => ?_⟩
      simp [add,ht,ha.2.trans ht,h a ⟨by linarith [ha.1,min_le_left ε δ],ha.2⟩,
        k a ⟨by linarith [ha.1,min_le_right ε δ],ha.2⟩]
    · let η := min (min ε δ) t
      have hxη : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      have hyη : η ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
      refine ⟨η,lt_min (lt_min hε hδ) (not_le.mp ht),fun a ha => ?_⟩
      have ha' : ¬ a ≤ 0 := by linarith [ha.1,show η ≤ t from min_le_right _ _]
      simp [add,ht,ha',h a ⟨by linarith [ha.1],ha.2⟩,k a ⟨by linarith [ha.1],ha.2⟩]
  · obtain ⟨s,hs⟩ := hx.low
    obtain ⟨t,ht⟩ := hy.low
    have e := le_bot_iff.mp ((hx.mono (min_le_left s t)).trans hs.le)
    have f := le_bot_iff.mp ((hy.mono (min_le_right s t)).trans ht.le)
    exact ⟨min s t,by simp [add,e,f]⟩
  · obtain ⟨s,hs⟩ := hx.high
    obtain ⟨t,ht⟩ := hy.high
    have e := top_le_iff.mp (hs.ge.trans (hx.mono (le_max_left s t)))
    have f := top_le_iff.mp (ht.ge.trans (hy.mono (le_max_right s t)))
    exact ⟨max s t,by simp [add,e,f]⟩
  · intro t ht
    unfold Partition.IsDetermined
    rw [add,ite_eq_right ht.not_ge]
    exact le_inf ((show blockKer (I ∪ J) ≤ blockKer I from fun a b e => blockKer_iff.mpr fun n hn =>
      blockKer_iff.mp e n (Finset.mem_union_left _ hn)).trans (hx.pos t ht))
      ((show blockKer (I ∪ J) ≤ blockKer J from fun a b e => blockKer_iff.mpr fun n hn =>
      blockKer_iff.mp e n (Finset.mem_union_right _ hn)).trans (hy.pos t ht))
  · intro t ht
    have e : blockKer (I ∪ J) ≤ x.withBlock I t ⊓ y.withBlock J t := le_inf
      ((show blockKer (I ∪ J) ≤ blockKer I from fun a b e => blockKer_iff.mpr fun n hn =>
        blockKer_iff.mp e n (Finset.mem_union_left _ hn)).trans le_sup_right)
      ((show blockKer (I ∪ J) ≤ blockKer J from fun a b e => blockKer_iff.mpr fun n hn =>
        blockKer_iff.mp e n (Finset.mem_union_right _ hn)).trans le_sup_right)
    simp only [withBlock,add,ite_eq_left ht,neg_add_formula hx hy hd ht]
    exact congrArg (· ⊓ outsideKer (I ∪ J)) (Pruning.Lifts.reconstruct e).symm
end Locality

section GridCopy

abbrev G := GridAlphabet

def offset (I : Finset G) := I.sup Prod.snd + 1

def copyIndex (I : Finset G) (n : G) : G := (n.1,n.2+offset I)

def copyBlock (I : Finset G) : Finset G := I.image (copyIndex I)

theorem copy_disjoint (I : Finset G) : Disjoint I (copyBlock I) := by
  refine Finset.disjoint_left.mpr fun n hn hn' => ?_
  obtain ⟨m,-,rfl⟩ := Finset.mem_image.mp hn'
  have h := Finset.le_sup (f := Prod.snd) hn
  change m.2 + offset I ≤ I.sup Prod.snd at h
  unfold offset at h; omega

def swapIndex (I : Finset G) (n : G) : G :=
  if n ∈ I then copyIndex I n else if n ∈ copyBlock I then (n.1,n.2-offset I) else n

theorem swapIndex_hi (I : Finset G) {n : G} (hn : n ∈ I) : swapIndex I n = copyIndex I n := ite_eq_left hn

theorem swapIndex_mid (I : Finset G) {n : G} (hn : n ∉ I) (hn' : n ∈ copyBlock I) :
    swapIndex I n = (n.1,n.2-offset I) := (ite_eq_right hn).trans (ite_eq_left hn')

theorem swapIndex_out (I : Finset G) {n : G} (hn : n ∉ I) (hn' : n ∉ copyBlock I) :
    swapIndex I n = n := (ite_eq_right hn).trans (ite_eq_right hn')

theorem swapIndex_fst (I : Finset G) (n : G) : (swapIndex I n).1 = n.1 := by
  by_cases hn : n ∈ I
  · rw [swapIndex_hi _ hn]; rfl
  by_cases hn' : n ∈ copyBlock I
  · rw [swapIndex_mid _ hn hn']
  · rw [swapIndex_out _ hn hn']

theorem swapIndex_mem_copy (I : Finset G) {n : G} (h : n ∈ I) : swapIndex I n ∈ copyBlock I := by
  rw [swapIndex_hi _ h]; exact Finset.mem_image_of_mem _ h

theorem swapIndex_inv (I : Finset G) : Function.Involutive (swapIndex I) := by
  intro n
  have hd := Finset.disjoint_left.mp (copy_disjoint I)
  by_cases hn : n ∈ I
  · have hc : copyIndex I n ∈ copyBlock I := Finset.mem_image_of_mem _ hn
    rw [swapIndex_hi _ hn,swapIndex_mid _ (fun h => hd h hc) hc]
    simp only [copyIndex,Nat.add_sub_cancel]
    exact Prod.eta n
  by_cases hn' : n ∈ copyBlock I
  · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn'
    rw [swapIndex_mid _ hn hn']
    have e : ((copyIndex I m).1,(copyIndex I m).2-offset I) = m := by simpa only [copyIndex,Nat.add_sub_cancel] using (Prod.eta m)
    rw [e,swapIndex_hi _ hm]
  · rw [swapIndex_out _ hn hn',swapIndex_out _ hn hn']

theorem swapIndex_mem_copy_iff (I : Finset G) (n : G) : swapIndex I n ∈ copyBlock I ↔ n ∈ I := by
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := Finset.mem_image.mp h
    have e : swapIndex I m = swapIndex I n := by rwa [swapIndex_hi _ hm]
    exact (swapIndex_inv I).injective e ▸ hm
  · exact swapIndex_mem_copy I

def swapConfig (I : Finset G) (ω : Config G) : Config G := fun n =>
  Fin.cast (by change (swapIndex I n).1+2 = n.1+2; rw [swapIndex_fst]) (ω (swapIndex I n))

theorem swapConfig_inv (I : Finset G) : Function.Involutive (swapConfig I) := by
  intro ω
  funext n
  apply Fin.ext
  change (ω (swapIndex I (swapIndex I n))).val = (ω n).val
  exact congrArg (fun k => (ω k).val) (swapIndex_inv I n)

def swapPerm (I : Finset G) : Equiv.Perm (Config G) := (swapConfig_inv I).toPerm

theorem swapConfig_eq_iff (I : Finset G) (ω ω' : Config G) (n : G) :
    swapConfig I ω n = swapConfig I ω' n ↔ ω (swapIndex I n) = ω' (swapIndex I n) := by
  simp [swapConfig, Fin.ext_iff]

theorem swapPerm_local (I : Finset G) : Renaming (swapPerm I) (I ∪ copyBlock I) := by
  constructor
  · intro ω
    apply outsideKer_iff.mpr
    intro n hn
    obtain ⟨h,h'⟩ := Finset.notMem_union.mp hn
    apply Fin.ext
    change (ω (swapIndex I n)).val = (ω n).val
    exact congrArg (fun k => (ω k).val) (swapIndex_out I h h')
  · intro ω ω' he
    apply blockKer_iff.mpr
    intro n hn
    apply (swapConfig_eq_iff I ω ω' n).mpr
    apply blockKer_iff.mp he
    rcases Finset.mem_union.mp hn with h|h
    · exact Finset.mem_union_right _ (swapIndex_mem_copy I h)
    · exact Finset.mem_union_left _ ((swapIndex_mem_copy_iff I (swapIndex I n)).mp (by rwa [swapIndex_inv I n]))

def copyPerm (I : Finset G) : localPerms G := ⟨swapPerm I, I ∪ copyBlock I, swapPerm_local I⟩

theorem swapPerm_blockKer (I : Finset G) : (blockKer I).move (swapPerm I) = blockKer (copyBlock I) := by
  ext a b
  change blockKer I (swapConfig I a) (swapConfig I b) ↔ blockKer (copyBlock I) a b
  simp only [blockKer_iff, swapConfig_eq_iff]
  exact ⟨fun h n hn => by
      have hm := (swapIndex_mem_copy_iff I (swapIndex I n)).mp (by rwa [swapIndex_inv I n])
      apply Fin.ext
      exact (congrArg (fun k => (a k).val) (swapIndex_inv I n)).symm.trans
        ((congrArg Fin.val (h _ hm)).trans (congrArg (fun k => (b k).val) (swapIndex_inv I n))),
    fun h n hn => h _ (swapIndex_mem_copy I hn)⟩

theorem swapPerm_outsideKer (I : Finset G) : (outsideKer I).move (swapPerm I) = outsideKer (copyBlock I) := by
  ext a b
  change outsideKer I (swapConfig I a) (swapConfig I b) ↔ outsideKer (copyBlock I) a b
  simp only [outsideKer_iff, swapConfig_eq_iff]
  exact ⟨fun h n hn => by
      have hm : swapIndex I n ∉ I := fun he => hn (by simpa only [swapIndex_inv I n] using swapIndex_mem_copy I he)
      apply Fin.ext
      exact (congrArg (fun k => (a k).val) (swapIndex_inv I n)).symm.trans
        ((congrArg Fin.val (h _ hm)).trans (congrArg (fun k => (b k).val) (swapIndex_inv I n))),
    fun h n hn => h _ (fun he => hn ((swapIndex_mem_copy_iff I n).mp he))⟩

theorem copied_local {x : PartitionFiltration G} {I : Finset G} (h : x.IsLocal I) :
    (x.move (copyPerm I).1).IsLocal (copyBlock I) :=
  local_move h _ (swapPerm_blockKer I) (swapPerm_outsideKer I)
end GridCopy

end Shtukas.FrontA
