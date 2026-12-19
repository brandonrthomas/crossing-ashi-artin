module

public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-! Strict valuation calculus and the finite two-chain rectangle identity.
    Archive: P/M49428:16–62,94–120,249–315 and P/M54777:13–115. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology Set
open ValuedLattice
noncomputable section
namespace Shtukas.FrontA

section Lattice
variable {L : Type*} [Lattice L] [ValuedLattice L]

theorem val_mono : Monotone (val : L → ℝ) := strict.monotone

theorem eq_of_le_of_val_ge {a b : L} (h : a ≤ b) (hv : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right (fun l => (strict l).not_ge hv)

theorem rel_sup (a b : L) : rel a b = val (a ⊔ b) - val b := by
  unfold rel; linarith [modular a b]

theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b := by
  have e := eq_of_le_of_val_ge (inf_le_left : a ⊓ b ≤ a) (sub_nonpos.mp h)
  exact e ▸ inf_le_right

theorem rel_mono_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_sup, rel_sup]; exact sub_le_sub_right (val_mono (sup_le_sup_right h b)) _

theorem rel_anti_right (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (val_mono (inf_le_inf_left a h)) _

theorem rel_triangle (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h := val_mono (show (a ⊓ b) ⊔ (b ⊓ c) ≤ b from sup_le inf_le_right inf_le_left)
  have h' := val_mono (show (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c from inf_le_inf inf_le_left inf_le_right)
  unfold rel
  linarith [modular (a ⊓ b) (b ⊓ c)]

theorem rankDist_eq_rel (a b : L) : rankDist a b = rel a b + rel b a := by
  unfold rankDist rel; rw [inf_comm b a]; linarith [modular a b]

theorem rankDist_nonneg (a b : L) : 0 ≤ rankDist a b := by
  rw [rankDist_eq_rel]; exact add_nonneg (rel_nonneg _ _) (rel_nonneg _ _)

theorem rankDist_separate {a b : L} (h : rankDist a b = 0) : a = b := by
  rw [rankDist_eq_rel] at h
  exact le_antisymm (le_of_rel_nonpos (by linarith [rel_nonneg b a]))
    (le_of_rel_nonpos (by linarith [rel_nonneg a b]))

theorem val_inf_diff_le (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have := val_mono (sup_le (show u ⊓ b ≤ b from inf_le_right) h)
  have e : (u ⊓ b) ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have k := modular (u ⊓ b) a; rw [e] at k; linarith

theorem modular_of_strict_val : IsModularLattice L := by
  refine ⟨fun {x} y {z} h => ?_⟩
  have basic : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h)
    (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
  refine (eq_of_le_of_val_ge basic ?_).ge
  have h₁ := modular (x ⊔ y) z
  have h₂ := modular x (y ⊓ z)
  have h₃ := modular x y
  have h₄ := modular y z
  rw [sup_assoc, sup_left_comm x, sup_eq_right.mpr h] at h₁
  rw [inf_left_comm, inf_eq_left.mpr h, inf_comm y x] at h₂
  linarith

end Lattice

section ContinuousRank
variable {L : Type*} [CompleteValuedLattice L]

open L2Filtration (val_le_totalMass val_nonneg')

theorem val_mono_seq (a : ℕ → L) (ha : Monotone a) :
    Tendsto (fun n => val (a n)) atTop (𝓝 (val (⨆ n, a n))) := by
  obtain ⟨b, hb, h⟩ := ValuedLattice.up a ha
    ⟨totalMass L, by rintro _ ⟨n,rfl⟩; exact val_le_totalMass (a n)⟩
  have e := eq_of_le_of_val_ge (iSup_le hb) (le_of_tendsto' h fun n => val_mono (le_iSup a n))
  rwa [e]

theorem val_anti_seq (a : ℕ → L) (ha : Antitone a) :
    Tendsto (fun n => val (a n)) atTop (𝓝 (val (⨅ n, a n))) := by
  obtain ⟨b, hb, h⟩ := ValuedLattice.down a ha
    ⟨0, by rintro _ ⟨n,rfl⟩; exact val_nonneg' (a n)⟩
  have e := eq_of_le_of_val_ge (le_iInf hb) (ge_of_tendsto' h fun n => val_mono (iInf_le a n))
  simpa only [e] using h

variable {ι : Type*} [Nonempty ι]

/-- Continuity for arbitrary directed joins, not just for sequences. -/
theorem val_iSup_isLUB {a : ι → L} (ha : Directed (· ≤ ·) a) :
    IsLUB (range fun i => val (a i)) (val (⨆ i, a i)) := by
  classical
  let V := range (val ∘ a)
  have hV := isLUB_csSup (range_nonempty (val ∘ a))
    (show BddAbove V from ⟨totalMass L, by rintro _ ⟨i,rfl⟩; exact val_le_totalMass (a i)⟩)
  obtain ⟨u, -, -, hu, hus⟩ := hV.exists_seq_monotone_tendsto (range_nonempty (val ∘ a))
  choose j hj using hus
  let b : ℕ → L := fun n => a (j n)
  have h₀ : Tendsto (fun n => val (b n)) atTop (𝓝 (sSup V)) := hu.congr (fun n => (hj n).symm)
  have hc : ∀ n, ∃ k, partialSups b n ≤ a k := by
    intro n
    induction n with
    | zero => exact ⟨j 0, (partialSups_zero b).le⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl, hl'⟩ := ha k (j (n+1))
      exact ⟨l, (partialSups_add_one b n).le.trans (sup_le (hk.trans hl) hl')⟩
  let B := ⨆ n, partialSups b n
  have hle : ∀ n, b n ≤ B := fun n => (le_partialSups b n).trans (le_iSup (partialSups b) n)
  have e : val B = sSup V := le_antisymm
    (le_of_tendsto' (val_mono_seq _ (partialSups b).monotone) fun n => by
      obtain ⟨k,hk⟩ := hc n; exact (val_mono hk).trans (hV.1 ⟨k,rfl⟩))
    (le_of_tendsto' h₀ fun n => val_mono (hle n))
  have hlim : Tendsto (fun n => sSup V - val (b n)) atTop (𝓝 0) := by simpa using h₀.const_sub (sSup V)
  have hB : (⨆ i, a i) = B := by
    apply le_antisymm
    · refine iSup_le fun i => le_of_rel_nonpos (ge_of_tendsto' hlim fun n => ?_)
      obtain ⟨k, hik, hjk⟩ := ha i (j n)
      exact ((rel_anti_right _ (hle n)).trans (rel_mono_left hik _)).trans (by
        rw [rel, inf_eq_right.mpr hjk]; exact sub_le_sub_right (hV.1 ⟨k,rfl⟩) _)
    · exact iSup_le fun n => by obtain ⟨k, hk⟩ := hc n; exact hk.trans (le_iSup a k)
  rw [hB,e]; exact hV

theorem val_iInf_isGLB {a : ι → L} (ha : Directed (· ≥ ·) a) :
    IsGLB (range fun i => val (a i)) (val (⨅ i, a i)) := by
  let instDual : CompleteValuedLattice Lᵒᵈ := {
    __ := (inferInstance : CompleteLattice Lᵒᵈ)
    val x := totalMass L - val (OrderDual.ofDual x)
    modular x y := by
      change totalMass L - val (OrderDual.ofDual x ⊓ OrderDual.ofDual y) +
        (totalMass L - val (OrderDual.ofDual x ⊔ OrderDual.ofDual y)) = _
      linarith [modular (OrderDual.ofDual x) (OrderDual.ofDual y)]
    strict := fun x y h => sub_lt_sub_left (strict (show OrderDual.ofDual y < OrderDual.ofDual x from h)) _
    up a ha _ := ⟨⨆ n, a n, fun n => le_iSup a n,
      (val_anti_seq (fun n => OrderDual.ofDual (a n)) ha).const_sub _⟩
    down a ha _ := ⟨⨅ n, a n, fun n => iInf_le a n,
      (val_mono_seq (fun n => OrderDual.ofDual (a n)) ha).const_sub _⟩
    val_bot := sub_self _ }
  have hr := @val_iSup_isLUB Lᵒᵈ instDual ι _ (fun i => OrderDual.toDual (a i)) ha
  change IsLUB (range fun i => totalMass L - val (a i)) (totalMass L - val (⨅ i, a i)) at hr
  refine ⟨?_, fun r h => ?_⟩
  · rintro _ ⟨i,rfl⟩; exact val_mono (iInf_le a i)
  · have hh := hr.2 (show totalMass L - r ∈ upperBounds _ from ?_)
    · linarith
    · rintro _ ⟨i,rfl⟩; exact sub_le_sub_left (h ⟨i,rfl⟩) _

omit [Nonempty ι] in
theorem val_tendsto_iSup [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (ha : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (val_mono.comp ha) (val_iSup_isLUB ha.directed_le)

omit [Nonempty ι] in
theorem val_tendsto_iInf [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (ha : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (val_mono.comp_antitone ha) (val_iInf_isGLB ha.directed_ge)

theorem inf_iSup_directed {a : ι → L} (h : Directed (· ≤ ·) a) (b : L) :
    b ⊓ (⨆ i, a i) = ⨆ i, b ⊓ a i := by
  refine (eq_of_le_of_val_ge (iSup_le fun i => inf_le_inf_left _ (le_iSup a i)) ?_).symm
  have hr := val_iSup_isLUB h
  suffices val (⨆ i, a i) ≤ val (⨆ i, a i) - (val (b ⊓ ⨆ i, a i) - val (⨆ i, b ⊓ a i)) by
    linarith
  apply hr.2
  rintro _ ⟨i,rfl⟩
  linarith [val_inf_diff_le b (le_iSup a i), val_mono (le_iSup (fun j => b ⊓ a j) i)]

end ContinuousRank

namespace Rectangles
variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
  [LinearOrder α] [LinearOrder β] {x : α → L} {y : β → L}

def corner (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem corner_anti (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    corner x y q ≤ corner x y p := inf_le_inf (hx h₁) (hy h₂)

open Classical in
noncomputable def clampLeft (a : α) (s : Finset (α × β)) : Finset (α × β) := s.image fun p => (max p.1 a, p.2)

theorem sup_inf_cut (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (corner x y) ⊓ x a ≤ (clampLeft a s).sup (corner x y) := by
  classical
  set R := (clampLeft a s).sup (corner x y)
  have hR : ∀ p ∈ s, corner x y (max p.1 a, p.2) ≤ R := fun p hp => Finset.le_sup (Finset.mem_image_of_mem _ hp)
  have hkeep : ∀ p ∈ s, a ≤ p.1 → corner x y p ≤ R := fun p hp h => by
    have := hR p hp
    rwa [max_eq_left h] at this
  have hcap : R ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_of_left_le (hx (le_max_right ..))
  rcases (s.filter fun p => p.1 < a).eq_empty_or_nonempty with h | h
  · exact inf_le_of_left_le (Finset.sup_le fun p hp => hkeep p hp (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp)))
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image _ Prod.snd h
  rw [Finset.mem_filter] at hp₀
  have hs : s.sup (corner x y) ≤ R ⊔ y p₀.2 := Finset.sup_le fun p hp => by
    rcases le_or_gt a p.1 with h | h
    · exact le_sup_of_le_left (hkeep p hp h)
    · exact le_sup_of_le_right (inf_le_of_right_le (hy (hmin p (Finset.mem_filter.2 ⟨hp, h⟩))))
  calc s.sup (corner x y) ⊓ x a ≤ (R ⊔ y p₀.2) ⊓ x a := inf_le_inf_right _ hs
    _ = R ⊔ y p₀.2 ⊓ x a := sup_inf_assoc_of_le _ hcap
    _ ≤ R := sup_le le_rfl <| le_trans (by rw [max_eq_right hp₀.2.le, inf_comm]; rfl) (hR p₀ hp₀.1)

def FiniteComparison (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n → (∀ p ∈ s, ∀ q ∈ t, corner x y p ⊓ corner x y q ≤ z) →
    s.sup (corner x y) ⊓ t.sup (corner x y) ≤ z

variable {z : L} {n : ℕ}

omit [LinearOrder α] [LinearOrder β] in
theorem compare_erase (ih : FiniteComparison x y z n) {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, corner x y p ⊓ corner x y q ≤ z) {u v : α × β} (hu : u ∈ s) (hv : v ∈ t)
    (huv : corner x y v ≤ corner x y u) : s.sup (corner x y) ⊓ t.sup (corner x y) ≤ z := by
  classical
  have hcard := Finset.card_erase_add_one hv
  rw [← Finset.insert_erase hv, Finset.sup_insert, inf_comm, sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)),
    inf_comm]
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v hv))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))

theorem compare_clamp (hx : Antitone x) (hy : Antitone y) (ih : FiniteComparison x y z n) {s t : Finset (α × β)}
    (hn : s.card + t.card ≤ n + 1) (H : ∀ p ∈ s, ∀ q ∈ t, corner x y p ⊓ corner x y q ≤ z) {u v : α × β}
    (hu : u ∈ s) (hv : v ∈ t) (huv : u.1 ≤ v.1) (hmin : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (corner x y) ⊓ t.sup (corner x y) ≤ z := by
  classical
  have ht : t.sup (corner x y) ≤ x v.1 := Finset.sup_le fun q hq => inf_le_of_left_le (hx (hmin q hq))
  have hle : s.sup (corner x y) ⊓ t.sup (corner x y) ≤ (clampLeft v.1 s).sup (corner x y) ⊓ t.sup (corner x y) :=
    le_inf ((inf_le_inf_left _ ht).trans (sup_inf_cut hx hy s v.1)) inf_le_right
  have hcard : (clampLeft v.1 s).card ≤ s.card := Finset.card_image_le
  have H' : ∀ p ∈ clampLeft v.1 s, ∀ q ∈ t, corner x y p ⊓ corner x y q ≤ z := fun p' hp' q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (inf_le_inf_right _ (inf_le_inf_right _ (hx (le_max_left ..)))).trans (H p hp q hq)
  have hu' : (v.1, u.2) ∈ clampLeft v.1 s := Finset.mem_image.2 ⟨u, hu, by rw [max_eq_right huv]⟩
  refine hle.trans ?_
  rcases le_total u.2 v.2 with h | h
  · exact compare_erase ih (by omega) H' hu' hv (corner_anti hx hy le_rfl h)
  · rw [inf_comm]
    exact compare_erase ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H' p hp q hq)) hv hu'
      (corner_anti hx hy le_rfl h)

theorem compare (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : FiniteComparison x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    rw [Finset.card_eq_zero.1 (show s.card = 0 by omega), Finset.sup_empty, bot_inf_eq]
    exact bot_le
  | succ n ih =>
    intro s t hn H
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨u, hu, hminU⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hv, hminV⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact compare_clamp hx hy ih hn H hu hv h hminV
    · rw [inf_comm]
      exact compare_clamp hx hy ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H p hp q hq)) hv hu h hminU

omit [OrderBot L] [IsModularLattice L] in
theorem corner_inf (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    corner x y p ⊓ corner x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) := by
  rw [hx.map_sup, hy.map_sup, corner, corner, inf_inf_inf_comm]

theorem sup_inf_sup (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  simp only [← corner_inf hx hy]
  refine le_antisymm (compare hx hy _ _ s t le_rfl fun p hp q hq => ?_) (Finset.sup_le fun q hq => ?_)
  · exact Finset.le_sup (f := fun q : (α × β) × α × β => corner x y q.1 ⊓ corner x y q.2)
      (Finset.mk_mem_product hp hq)
  · rw [Finset.mem_product] at hq
    exact inf_le_inf (Finset.le_sup (f := corner x y) hq.1) (Finset.le_sup (f := corner x y) hq.2)

end Rectangles

end Shtukas.FrontA
