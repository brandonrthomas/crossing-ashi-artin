module

public import Shtukas.Stage3dComplementaryFiltration
public import Shtukas.Stage3dHarmonicPoleContradiction

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3f

open Finset Filter Stage3d
open scoped Matrix Topology

noncomputable section

/-! Coordinates are zero based; use the first `m` columns of the ambient row.
Level `j` means layer `j+1`. Index the adapted rows by the packets (so orders
stay attached to indices, but their leading coordinates can change). -/
section Flag
variable {E I : Type} [Field E] [Fintype I]

def through (E : Type) [Field E] (h : ℕ) : Submodule E (ℕ → E) where
  carrier := {x | ∀ k ≥ h, x k = 0}
  add_mem' := by intro x y hx hy k hk; simp [hx k hk, hy k hk]
  zero_mem' := by simp
  smul_mem' := by intro t x hx k hk; simp [hx k hk]

def filteredSpan (L : I → ℕ → E) (q : I → ℕ) (j : ℕ) : Submodule E (ℕ → E) :=
  Submodule.span E (Set.range fun i : {i // j < q i} => L i)

structure Echelon (row : I → ℕ → E) (lead : I → ℕ) : Prop where
  distinct : Function.Injective lead
  pivot : ∀ i, row i (lead i) ≠ 0
  later : ∀ i k, lead i < k → row i k = 0

variable {row : I → ℕ → E} {lead : I → ℕ}

/-- A highest nonzero coefficient cannot disappear in the last used column. -/
theorem Echelon.support (T : Echelon row lead) (c : I → E) {h : ℕ}
    (hc : ∑ i, c i • row i ∈ through E h) : ∀ i, h ≤ lead i → c i = 0 := by
  classical
  intro i hi
  by_contra hci
  obtain ⟨a, ha, top⟩ := exists_max_image (univ.filter fun k => c k ≠ 0) lead
    ⟨i, by simp [hci]⟩
  have hmax := top i (by simp [hci])
  have hz := hc (lead a) (hi.trans hmax)
  rw [Finset.sum_apply, sum_eq_single a] at hz
  · exact mul_ne_zero (mem_filter.mp ha).2 (T.pivot a) hz
  · intro b _ hba
    by_cases hb : c b = 0
    · simp [hb]
    have hlt := lt_of_le_of_ne (top b (by simp [hb])) (T.distinct.ne hba)
    simp [T.later b _ hlt]
  · simp

theorem Echelon.independent (T : Echelon row lead) : LinearIndependent E row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  exact T.support c (h := 0) (by rw [hc]; exact Submodule.zero_mem _) i (Nat.zero_le _)

theorem Echelon.prefixRank (T : Echelon row lead) (h : ℕ) :
    Module.finrank E ↥(Submodule.span E (Set.range row) ⊓ through E h) =
      ∑ i, if lead i < h then 1 else 0 := by
  classical
  let v := fun i : {i // lead i < h} => row i.val
  have he : Submodule.span E (Set.range row) ⊓ through E h =
      Submodule.span E (Set.range v) := by
    apply le_antisymm
    · rintro x ⟨hx, hp⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hx
      apply Submodule.sum_mem
      intro i _
      by_cases hi : lead i < h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [T.support c hp i (le_of_not_gt hi), zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨Submodule.subset_span ⟨i.val, rfl⟩,
        fun k hk => T.later _ k (lt_of_lt_of_le i.property hk)⟩
  have hv : LinearIndependent E v := T.independent.comp _ Subtype.val_injective
  rw [he, finrank_span_eq_card hv, Fintype.card_subtype, card_filter]

/-- The slot certificate, allowing a different adapted basis at each slot. -/
structure ScalarSlot (L : I → ℕ → E) (q : I → ℕ) (row : I → ℕ → E)
    (lead : I → ℕ) : Prop where
  triangular : ∀ j, Echelon (fun i : {i // j < q i} => row i) (fun i => lead i)
  level : ∀ j, filteredSpan L q j = filteredSpan row q j
  packets : ∀ j, LinearIndependent E (fun i : {i // j < q i} => L i)

def blockOrder (q lead : I → ℕ) (h : ℕ) := ∑ i, if lead i = h then q i else 0

variable {L : I → ℕ → E} {q : I → ℕ}

theorem ScalarSlot.prefixCount (T : ScalarSlot L q row lead) (j h : ℕ) :
    Module.finrank E ↥(filteredSpan L q j ⊓ through E h) =
      ∑ i, if j < q i then (if lead i < h then 1 else 0) else 0 := by
  rw [T.level, filteredSpan, (T.triangular j).prefixRank, ← sum_filter (fun i => j < q i)]
  exact (sum_subtype (univ.filter fun i => j < q i) (p := fun i => j < q i) (by simp) (fun i => if lead i < h then 1 else 0)).symm

theorem ScalarSlot.dprefix (T : ScalarSlot L q row lead) (h m : ℕ) (hm : ∀ i, q i ≤ m) :
    blockOrder q lead h = ∑ j ∈ range m,
       (Module.finrank E ↥(filteredSpan L q j ⊓ through E (h+1)) -
        Module.finrank E ↥(filteredSpan L q j ⊓ through E h)) := by
  have step (j : ℕ) : Module.finrank E ↥(filteredSpan L q j ⊓ through E (h+1)) -
        Module.finrank E ↥(filteredSpan L q j ⊓ through E h) =
      ∑ i, if lead i = h then (if j < q i then 1 else 0) else 0 := by
    rw [T.prefixCount, T.prefixCount]
    have hh : (∑ i, if j < q i then (if lead i < h+1 then 1 else 0) else 0 : ℕ) =
        (∑ i, if lead i = h then (if j < q i then 1 else 0) else 0) +
        (∑ i, if j < q i then (if lead i < h then 1 else 0) else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> omega
    rw [hh, Nat.add_sub_cancel]
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_irrel, sum_const_zero, ← card_filter]
  have hr : (range m).filter (fun j => j < q i) = range (q i) := by
    ext j; simp; have := hm i; omega
  rw [hr, card_range]

theorem dmass (q lead : I → ℕ) (m : ℕ) (hm : ∀ i, lead i < m) :
    ∑ h ∈ range m, blockOrder q lead h = ∑ i, q i := by
  unfold blockOrder
  rw [sum_comm]
  simp [hm]

theorem integrated_dmass {Ω : Type} [Fintype Ω] (q lead : Ω → I → ℕ) (m : ℕ)
    (hm : ∀ x i, lead x i < m) (mass : Ω → ℝ) {e : ℝ} (he : e ≠ 0) :
    e * ∑ h ∈ range m, (∑ x, mass x * blockOrder (q x) (lead x) h) / e =
      ∑ i, ∑ x, mass x * q x i := by
  rw [← sum_div, mul_div_cancel₀ _ he, sum_comm, sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun x _ => ?_
  have hh := congrArg (Nat.cast (R := ℝ)) (dmass (q x) (lead x) m (hm x))
  simp only [Nat.cast_sum] at hh
  rw [← mul_sum, ← mul_sum, hh]

end Flag

section Change
variable {I E : Type} [Field E] [Fintype I] [DecidableEq I]

/-- A literal unit change in the new-in-old direction, for every layer. -/
def UnitLevels (L row : I → ℕ → E) (q : I → ℕ) : Prop :=
  ∀ j, ∃ A : Matrix {i // j < q i} {i // j < q i} E, A.det = 1 ∧
    ∀ i, row i.val = ∑ k, A i k • L k.val

private theorem unit_step (u v : I → ℕ → E) (d : I → ℕ)
    (h : ∀ i, u i = v i ∨ ∃ k, d k < d i ∧ u i = v i - v k) :
    ∃ A : Matrix I I E, A.det = 1 ∧ ∀ i, v i = ∑ k, A i k • u k := by
  classical
  have hr (i : I) : ∃ a : I → E, (∀ k, d i ≤ d k → a k = if i = k then 1 else 0) ∧
      u i = ∑ k, a k • v k := by
    rcases h i with hi | ⟨k,hk,hi⟩
    · refine ⟨fun b => if i = b then 1 else 0, by simp, ?_⟩
      simp [ite_smul, hi]
    · refine ⟨fun b => (if i = b then 1 else 0) - (if k = b then 1 else 0), ?_, ?_⟩
      · intro b hb
        simp [show k ≠ b from fun e => by subst b; omega]
      · simp [sub_smul, sum_sub_distrib, ite_smul, hi]
  choose a ha he using hr
  let A : Matrix I I E := Matrix.of a
  have ht : A.BlockTriangular (fun i => OrderDual.toDual (d i)) := by
    intro i k hki
    change d i < d k at hki
    exact (ha i k hki.le).trans (ite_eq_right (ne_of_apply_ne d hki.ne))
  have hd : A.det = 1 := by
    rw [ht.det]
    apply prod_eq_one
    intro b _
    have hb : A.toSquareBlock (fun i => OrderDual.toDual (d i)) b = 1 := by
      ext i k
      have e : d i = d k := congrArg OrderDual.ofDual (i.property.trans k.property.symm)
      rw [Matrix.one_apply]
      exact (ha i k e.le).trans (by simp [Subtype.ext_iff])
    rw [hb, Matrix.det_one]
  refine ⟨A⁻¹, by rw [Matrix.det_nonsing_inv, hd, Ring.inverse_one], ?_⟩
  let U : Matrix I ℕ E := Matrix.of u
  let V : Matrix I ℕ E := Matrix.of v
  have huv : U = A * V := by
    ext i x
    simpa [U, V, A, Matrix.mul_apply, Finset.sum_apply] using congrFun (he i) x
  have hback : A⁻¹ * U = V := by
    rw [huv, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A (hd.symm ▸ isUnit_one), Matrix.one_mul]
  intro i
  funext x
  simpa [U, V, Matrix.mul_apply, Finset.sum_apply] using congrArg (fun B => B i x) hback.symm

/-- Normalizing signed scalar pivots to 1 changes the level determinant by
a sign only. Taking the product over any finite level cutoff preserves this. -/
theorem UnitLevels.normalize {L row : I → ℕ → E} {q : I → ℕ} (h : UnitLevels L row q)
    (lead : I → ℕ) (sign : ∀ i, 0 < q i → row i (lead i) ^ 2 = 1) (m : ℕ) :
    ∃ A : ∀ j : ℕ, Matrix {i // j < q i} {i // j < q i} E,
      (∀ j, (A j).det ^ 2 = 1) ∧ ((∏ j ∈ range m, (A j).det) ^ 2 = 1) ∧
      ∀ j i, (∑ k, A j i k • L k.val) (lead i.val) = 1 ∧
        (∑ k, A j i k • L k.val) = row i.val (lead i.val) • row i.val := by
  choose B detB eqB using h
  let s := fun (j : ℕ) (i : {i // j < q i}) => row i.val (lead i.val)
  let A := fun j => Matrix.diagonal (s j) * B j
  have hd (j) : (A j).det ^ 2 = 1 := by
    unfold A
    rw [Matrix.det_mul, detB, mul_one, Matrix.det_diagonal, ← prod_pow]
    exact prod_eq_one fun i _ => sign _ (Nat.zero_le j |>.trans_lt i.property)
  refine ⟨A,hd,by rw [← prod_pow]; exact prod_eq_one fun j _ => hd j,?_⟩
  intro j i
  have he : (∑ k, A j i k • L k.val) = row i.val (lead i.val) • row i.val := by
    simp only [A, Matrix.diagonal_mul, mul_smul, ← Finset.smul_sum, ← eqB, s]
  refine ⟨?_,he⟩
  rw [he, Pi.smul_apply, smul_eq_mul, ← sq]
  exact sign _ (Nat.zero_le j |>.trans_lt i.property)

theorem slot_of_unit {L row : I → ℕ → E} {q lead : I → ℕ} (h : UnitLevels L row q)
    (ht : ∀ j, Echelon (fun i : {i // j < q i} => row i) (fun i => lead i)) :
    ScalarSlot L q row lead := by
  have aux (j : ℕ) : filteredSpan L q j = filteredSpan row q j ∧
      LinearIndependent E (fun i : {i // j < q i} => L i) := by
    obtain ⟨A, _, ha⟩ := h j
    have hl : filteredSpan row q j ≤ filteredSpan L q j := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change row i.val ∈ filteredSpan L q j
      rw [ha i]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
    have hr : Module.finrank E (filteredSpan row q j) = Fintype.card {i // j < q i} :=
      finrank_span_eq_card (ht j).independent
    let _ : Module.Finite E (filteredSpan L q j) := Module.Finite.span_of_finite _ (Set.finite_range _)
    have hi : LinearIndependent E (fun i : {i // j < q i} => L i) :=
      linearIndependent_iff_card_le_finrank_span.mpr (hr.symm.le.trans (Submodule.finrank_mono (s := filteredSpan row q j) (t := filteredSpan L q j) hl))
    exact ⟨(Submodule.eq_of_le_of_finrank_le hl ((finrank_span_eq_card hi).trans hr.symm).le).symm, hi⟩
  exact ⟨ht, fun j => (aux j).1, fun j => (aux j).2⟩

/-- With unequal orders it is the *larger* packet that must be kept as lift
of the quotient through all levels; the determinant may have either sign. -/
theorem two_line_change (E : Type) [Field E] (x y : E) :
    (![x,y] ᵥ* (!![1,-1; 0,1] : Matrix (Fin 2) (Fin 2) E)) = ![x,y-x] ∧
    (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) E).det = 1 ∧
    (!![1,1;-1,0] : Matrix (Fin 2) (Fin 2) E).det = 1 ∧
    ((!![-1] : Matrix (Fin 1) (Fin 1) E).det)^2 = 1 := by
  refine ⟨?_, by simp [Matrix.det_fin_two], by simp [Matrix.det_fin_two], by simp⟩
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
end Change

/-- Indicator leaves: mark precisely the first `q` positions. All packets
can use the very same positive dyadic share vector, including empty packets. -/
theorem dyadic_leaves {depth Z q : ℕ} (hdepth : 0 < depth) (hz : Z = 2^depth) (hq : q ≤ Z) :
    2 ≤ Z ∧ (∑ _l ∈ range Z, ((2:ℝ)^depth)⁻¹) = 1 ∧
      (∑ l ∈ range Z, if l < q then 1 else 0 : ℕ) = q := by
  have hZ : 2 ≤ Z := by
    rw [hz]; exact Nat.le_self_pow hdepth.ne' _
  refine ⟨hZ,?_,?_⟩
  · rw [sum_const, card_range, nsmul_eq_mul, hz, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  · rw [← card_filter]
    have he : (range Z).filter (fun l => l < q) = range q := by ext l; simp; omega
    rw [he, card_range]

namespace TwoLine

/-- Fixed images of the two input lines under `(x,y) ↦ (x,y-x)`. -/
def axis (E : Type) [Field E] (j k : ℕ) : E := if k = j then 1 else 0

def original (E : Type) [Field E] (b : Bool) :=
  if b then axis E 1 else axis E 0 - axis E 1

def orders (u v : ℕ) (b : Bool) := if b then v else u

def columns (u v : ℕ) (b : Bool) : ℕ := if b = decide (u ≤ v) then 1 else 0

def liftRow (E : Type) [Field E] (u v : ℕ) (b : Bool) :=
  if b = decide (u ≤ v) then original E b else axis E 0

theorem comparison (E : Type) [Field E] (u v : ℕ) :
    UnitLevels (original E) (liftRow E u v) (orders u v) ∧
    ScalarSlot (original E) (orders u v) (liftRow E u v) (columns u v) ∧
    blockOrder (orders u v) (columns u v) 0 = min u v ∧
    blockOrder (orders u v) (columns u v) 1 = max u v := by
  have h : UnitLevels (original E) (liftRow E u v) (orders u v) := by
    intro j
    apply unit_step _ _ (fun i => columns u v (!i.val))
    intro i
    obtain ⟨b,hb⟩ := i
    by_cases hs : b = decide (u ≤ v)
    · left; simp [liftRow,hs]
    · have ho : j < orders u v (!b) := by
        cases b <;> simp [orders] at hb hs ⊢ <;> omega
      right
      refine ⟨⟨!b,ho⟩,?_,?_⟩
      · cases b <;> simp_all [columns]
      · cases b <;> simp_all [liftRow,original]
        rw [ite_eq_right (not_le_of_gt hs)]; abel
  refine ⟨h, slot_of_unit h ?_, ?_, ?_⟩
  · intro j
    constructor
    · rintro ⟨b,_⟩ ⟨c,_⟩ e
      apply Subtype.ext
      cases b <;> cases c <;> by_cases huv : u ≤ v <;> simp_all [columns]
    · rintro ⟨b,_⟩
      cases b <;> by_cases huv : u ≤ v <;> simp [columns, liftRow, original, axis, huv]
    · rintro ⟨b,_⟩ k hk
      cases b <;> by_cases huv : u ≤ v <;>
        simp [columns, liftRow, original, axis, huv] at hk ⊢ <;>
        first | omega | (split_ifs <;> first | omega | simp)
  · by_cases huv : u ≤ v <;> simp [blockOrder, columns, orders, huv]; omega
  · by_cases huv : u ≤ v <;> simp [blockOrder, columns, orders, huv]; omega

end TwoLine

namespace Chains

/-! One simultaneous comparison for a family of descending chains. For principal
chains mark `S`; for complementary chains mark `D-S`. At a fixed slot, the
only disjointness needed is for nonzero *terminal* orders. In particular all
complementary chains may be present in the same family. Column M is retained,
columns below M separate inactive minima, higher columns are discarded maxima.
The extra free column permits using the same tag convention even for M=1. -/
variable {M J : ℕ} {E : Type} [Field E]

def col (J : ℕ) (i : Fin M) (j : ℕ) :=
  if j < J then M + (J-j)*M + i.val else M

private theorem col_high (i : Fin M) {j : ℕ} (h : j < J) : M < col J i j := by
  rw [col, ite_eq_left h]
  have := Nat.mul_pos (show 0 < J-j by omega) (Nat.zero_lt_of_lt i.isLt)
  omega

private theorem col_lt (i k : Fin M) {j l : ℕ} (hj : j < J) (h : j < l) :
    col J k l < col J i j := by
  have ha := col_high i hj
  by_cases hl : l < J
  · have hh := Nat.mul_le_mul_right M (show J-l+1 ≤ J-j by omega)
    rw [Nat.add_mul, one_mul] at hh
    simp only [col, hj, hl, ↓reduceIte]; omega
  · simpa [col, hl] using ha

private theorem col_inj {i k : Fin M} {j l : ℕ} (hj : j < J)
    (e : col J i j = col J k l) : i = k ∧ j = l := by
  rcases lt_trichotomy j l with h|h|h
  · exact False.elim ((col_lt i k hj h).ne e.symm)
  · subst l; simp [col, hj] at e; exact ⟨Fin.ext e, rfl⟩
  · exact False.elim ((col_lt k i (h.trans hj) h).ne e)

/- Minimum after step j: the sum of the initial and the first j fresh rows. -/
open scoped Classical in
def tailRow (E : Type) [Field E] (J : ℕ) (i : Fin M) (j : ℕ) (k : ℕ) : E :=
  if k = M ∨ k = i.val then 1 else
  if ∃ l, j ≤ l ∧ l < J ∧ k = col J i l then -1 else 0

private theorem tail_pivot (i : Fin M) (j : ℕ) : tailRow E J i j (col J i j) ≠ 0 := by
  by_cases h : j < J
  · have ex : ∃ l, j ≤ l ∧ l < J ∧ col J i j = col J i l := ⟨j,le_rfl,h,rfl⟩
    unfold tailRow; rw [ite_eq_left ex]; split <;> simp
  · simp [tailRow, col, h]

private theorem tail_later (i : Fin M) (j k : ℕ) (h : col J i j < k) :
    tailRow E J i j k = 0 := by
  have hc : M ≤ col J i j := by unfold col; split <;> omega
  have he : ¬∃ l, j ≤ l ∧ l < J ∧ k = col J i l := by
    rintro ⟨l,hl,hL,rfl⟩
    rcases hl.eq_or_lt with rfl | lt
    · omega
    · exact (col_lt i i (lt.trans hL) lt).asymm h
  simp [tailRow, he, show k ≠ M by omega, show k ≠ i.val by omega]

def packet (E : Type) [Field E] (p : Fin M × Fin (J+1)) : ℕ → E :=
  if p.2.val = 0 then tailRow E J p.1 0 else
    tailRow E J p.1 p.2 - tailRow E J p.1 (p.2.val-1)

theorem fresh_packet (p : Fin M × Fin (J+1)) (hp : p.2.val ≠ 0) (k : ℕ) :
    packet E p k = if k = col J p.1 (p.2.val-1) then 1 else 0 := by
  classical
  have hj : p.2.val-1 < J := by omega
  have hh := col_high p.1 hj
  rw [packet, ite_eq_right hp, Pi.sub_apply]
  by_cases hk : k = col J p.1 (p.2.val-1)
  · have ex : ∃ l, p.2.val-1 ≤ l ∧ l < J ∧ k = col J p.1 l := ⟨_,le_rfl,hj,hk⟩
    rw [tail_later _ _ _ (hk ▸ col_lt p.1 p.1 hj (by omega : p.2.val-1 < p.2.val))]
    unfold tailRow; rw [ite_eq_left ex]; simp [show k ≠ M by omega, show k ≠ p.1.val by omega, ite_eq_left hk]
  · have he : (∃ l, p.2.val-1 ≤ l ∧ l < J ∧ k = col J p.1 l) ↔
        (∃ l, p.2.val ≤ l ∧ l < J ∧ k = col J p.1 l) := by
      constructor
      · rintro ⟨l,hl,hL,he⟩
        have hne : p.2.val-1 ≠ l := fun e => hk (e.symm ▸ he)
        exact ⟨l,by omega,hL,he⟩
      · rintro ⟨l,hl,hL,he⟩; exact ⟨l,by omega,hL,he⟩
    simp only [tailRow, he, ite_eq_right hk, sub_self]

variable (a : Fin M → Descent J) (mark carry : Fin M → Bool)

def inputOrder (p : Fin M × Fin (J+1)) : ℕ :=
  if mark p.1 ∨ (p.2.val ≠ 0 ∧ carry p.1) then (a p.1).order p.2 else 0

def adapted (E : Type) [Field E] (p : Fin M × Fin (J+1)) : ℕ → E :=
  if mark p.1 then tailRow E J p.1 p.2 else packet E p

def address (p : Fin M × Fin (J+1)) :=
  col J p.1 (if mark p.1 then p.2.val else p.2.val-1)

theorem every_level (E : Type) [Field E] :
    UnitLevels (packet E) (adapted mark E) (inputOrder a mark carry) := by
  intro j
  apply unit_step _ _ (fun p => p.val.2.val)
  intro p
  obtain ⟨⟨i,t⟩,hp⟩ := p
  by_cases hm : mark i = true
  · by_cases ht : t.val = 0
    · left; simp [adapted, packet, ht, hm]
    · let b : Fin (J+1) := ⟨t.val-1, by omega⟩
      have he : j < inputOrder a mark carry (i,b) := by
        simp [inputOrder, hm] at hp ⊢
        apply lt_of_lt_of_le hp
        have hd := (a i).decreases (t.val-1) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ t.val)] at hd
      right
      refine ⟨⟨(i,b),he⟩, show t.val-1 < t.val by omega, ?_⟩
      simp [adapted, packet, ht, hm, b]
  · left; simp [adapted, hm]

/-- No two positive terminal orders coincide in a copy. -/
def Separated : Prop := ∀ i k, mark i → mark k → 0 < (a i).order J → 0 < (a k).order J → i = k

private theorem addr_eq {p : Fin M × Fin (J+1)} (he : address mark p = M)
    (h : 0 < inputOrder a mark carry p) :
    mark p.1 = true ∧ p.2.val = J ∧ 0 < (a p.1).order J := by
  have hb : J ≤ (if mark p.1 then p.2.val else p.2.val-1) := by
    by_contra! hl
    exact (col_high p.1 hl).ne he.symm
  unfold inputOrder at h
  by_cases hm : mark p.1 = true
  · simp [hm] at hb h
    have e : p.2.val = J := by omega
    rw [e] at h; exact ⟨hm,e,h⟩
  · simp only [ite_eq_right hm] at hb
    by_cases e : p.2.val = 0
    · simp [hm,e] at h
    · omega

private theorem addresses (sep : Separated a mark) (p q : Fin M × Fin (J+1))
    (hp : 0 < inputOrder a mark carry p) (hq : 0 < inputOrder a mark carry q)
    (he : address mark p = address mark q) : p = q := by
  by_cases hm : address mark p = M
  · obtain ⟨h1,h2,h3⟩ := addr_eq a mark carry hm hp
    obtain ⟨h4,h5,h6⟩ := addr_eq a mark carry (he.symm.trans hm) hq
    exact Prod.ext (sep _ _ h1 h4 h3 h6) (Fin.ext (h2.trans h5.symm))
  unfold address at he hm
  have hj : (if mark p.1 then p.2.val else p.2.val-1) < J := by
    by_contra hn; simp [col, hn] at hm
  obtain ⟨ei,ej⟩ := col_inj hj he
  refine Prod.ext ei (Fin.ext ?_)
  rw [ei] at ej
  by_cases hs : mark q.1 = true
  · simpa [hs] using ej
  simp [inputOrder, ei, hs] at hp hq
  simp [hs] at ej
  have h₁ : p.2.val ≠ 0 := by intro h; simp [show p.2 = 0 from Fin.ext h] at hp
  have h₂ : q.2.val ≠ 0 := by intro h; simp [show q.2 = 0 from Fin.ext h] at hq
  omega

theorem presentation (E : Type) [Field E] (sep : Separated a mark) :
    ScalarSlot (packet E) (inputOrder a mark carry) (adapted mark E) (address mark) := by
  apply slot_of_unit (every_level a mark carry E)
  intro j
  have nz (p : {p // j < inputOrder a mark carry p}) (h : ¬mark p.val.1 = true) :
      p.val.2.val ≠ 0 := by
    intro he; have := p.property; simp [inputOrder, h, he] at this
  constructor
  · intro p q he
    exact Subtype.ext (addresses a mark carry sep p q (Nat.zero_le j |>.trans_lt p.property)
      (Nat.zero_le j |>.trans_lt q.property) he)
  · intro p
    by_cases h : mark p.val.1 = true
    · simpa only [adapted,address,h,↓reduceIte] using (tail_pivot (E := E) (J := J) p.val.1 p.val.2)
    · simp [adapted, address, h, fresh_packet _ (nz p h)]
  · intro p k hk
    by_cases h : mark p.val.1 = true
    · simp [address,h] at hk
      simpa only [adapted,h,↓reduceIte] using (tail_later (E := E) _ _ _ hk)
    · simp [address,h] at hk
      simp [adapted,h,fresh_packet _ (nz p h), hk.ne']

/-- Only one scalar output at M, including when complementary terminals vanish. -/
theorem retained : blockOrder (inputOrder a mark carry) (address mark) M =
    ∑ i, if mark i then (a i).order J else 0 := by
  rw [blockOrder, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (Fin.last J)]
  · by_cases h : mark i = true
    · simp [inputOrder,address,h,col]
    by_cases hJ : J = 0
    · subst J; simp [inputOrder,h]
    have hh := col_high i (show J-1 < J by omega)
    simp [address, h, hh.ne']
  · intro t _ ht
    have h : t.val < J := by have : t.val ≠ J := fun e => ht (Fin.ext e); omega
    have hh : M < address mark (i,t) := by apply col_high; dsimp; split <;> omega
    exact ite_eq_right hh.ne'
  · simp

/-- The residue is the previous order on the marked piece and the next
order on the remainder of the carry. -/
theorem discarded (i : Fin M) {j : ℕ} (hj : j < J) :
    blockOrder (inputOrder a mark carry) (address mark) (col J i j) =
      if mark i then (a i).order j else if carry i then (a i).order (j+1) else 0 := by
  rw [blockOrder, Fintype.sum_prod_type, sum_eq_single i]
  · by_cases h : mark i = true
    · rw [sum_eq_single (⟨j,by omega⟩ : Fin (J+1))]
      · simp [inputOrder,address,h]
      · intro t _ ht
        apply ite_eq_right
        simp only [address,h,↓reduceIte]
        exact fun e => ht (Fin.ext (col_inj hj e.symm).2.symm)
      · simp
    · rw [sum_eq_single (⟨j+1,by omega⟩ : Fin (J+1))]
      · simp [inputOrder,address,h]
      · intro t _ ht
        by_cases hz : t.val = 0
        · simp [inputOrder,h,hz]
        apply ite_eq_right
        intro e
        simp [address,h] at e
        have := (col_inj hj e.symm).2
        exact ht (Fin.ext (show t.val = j+1 by omega))
      · simp
  · intro k _ hk
    apply sum_eq_zero
    intro t _
    exact ite_eq_right fun e => hk (col_inj hj e.symm).1.symm
  · simp

theorem signed_pivots (E : Type) [Field E] (p : Fin M × Fin (J+1))
    (h : 0 < inputOrder a mark carry p) :
    adapted mark E p (address mark p) ^ 2 = 1 := by
  by_cases hm : mark p.1 = true
  · simp only [adapted, address, hm, ↓reduceIte]
    by_cases hj : p.2.val < J
    · have ex : ∃ l, p.2.val ≤ l ∧ l < J ∧ col J p.1 p.2 = col J p.1 l :=
        ⟨_,le_rfl,hj,rfl⟩
      unfold tailRow; rw [ite_eq_left ex]; split <;> simp
    · simp [tailRow,col,hj]
  · have hp : p.2.val ≠ 0 := by intro e; simp [inputOrder,hm,e] at h
    simp [adapted,address,hm,fresh_packet _ hp]

theorem finite_columns (E : Type) [Field E] (p : Fin M × Fin (J+1)) :
    address mark p < (J+2)*M ∧ packet E p ∈ through E ((J+2)*M) := by
  have h (j : ℕ) : col J p.1 j < (J+2)*M := by
    have := Nat.mul_le_mul_right M (Nat.sub_le J j)
    rw [Nat.add_mul, two_mul]
    have hm := p.1.isLt
    unfold col; split <;> omega
  refine ⟨h _, fun k hk => ?_⟩
  have hl (j : ℕ) := tail_later (E := E) _ _ _ ((h j).trans_le hk)
  unfold packet; split <;> simp [hl]

/-- Numerical forms of both outputs, in the very columns of the certificate. -/
theorem residue_profiles (signal : Fin M → Bool) (i : Fin M) {j : ℕ} (hj : j < J)
    (cover : signal i → carry i) :
    let S : ℝ := if signal i then 1 else 0
    let D : ℝ := if carry i then 1 else 0
    (blockOrder (inputOrder a signal carry) (address signal) (col J i j) : ℝ) =
      (a i).order (j+1) * D + (a i).drop j * S ∧
    (blockOrder (inputOrder a (fun k => carry k && !signal k) carry)
      (address fun k => carry k && !signal k) (col J i j) : ℝ) =
      (a i).order j * D - (a i).drop j * S := by
  dsimp only
  rw [discarded _ _ _ _ hj, discarded _ _ _ _ hj]
  have step : ((a i).order (j+1) : ℝ) + (a i).drop j = (a i).order j := by
    exact_mod_cast (a i).step hj
  cases hs : signal i <;> cases hd : carry i <;> simp_all; linarith

end Chains

section Telescope

/-- Stop before merging: the terminal term on the right is per interval. -/
theorem chain_telescope {V : Type} (price : V → ℝ) (current fresh residue : ℕ → V) (J : ℕ) :
    price (current 0) + (∑ j ∈ range J, price (fresh j)) -
      (∑ j ∈ range J, price (residue j)) = price (current J) +
      ∑ j ∈ range J, (price (current j) + price (fresh j) -
        price (current (j+1)) - price (residue j)) := by
  induction J with
  | zero => simp
  | succ j ih => simp only [sum_range_succ]; linarith

theorem square_telescope (current fresh residue : ℕ → ℝ) (J : ℕ)
    (hmin : ∀ j < J, current (j+1) = min (current j) (fresh j))
    (hmax : ∀ j < J, residue j = max (current j) (fresh j)) :
    current 0 ^ 2 + (∑ j ∈ range J, fresh j ^ 2) -
      (∑ j ∈ range J, residue j ^ 2) = current J ^ 2 := by
  rw [chain_telescope (fun x => x^2) current fresh residue]
  apply add_eq_left.mpr
  exact sum_eq_zero fun j hj => by
    rw [hmin j (mem_range.mp hj), hmax j (mem_range.mp hj)]
    linarith [comparison_preserves_squares (current j) (fresh j)]

/-- On opposite pieces both chains pay the *lower* order times the drop. -/
theorem arch_telescope {J : ℕ} (a : Descent J) (κ : ℝ)
    (arch fresh discarded : ℕ → ℝ)
    (h : ∀ j < J, arch j + fresh j - arch (j+1) - discarded j =
      -κ * ((a.order j : ℝ) * 0 + (a.order (j+1) : ℝ) ^ 2) -
      -κ * ((a.order (j+1) : ℝ) * 0 + (a.order j : ℝ) * a.order (j+1))) :
    arch 0 + (∑ j ∈ range J, fresh j) - (∑ j ∈ range J, discarded j) =
      arch J + κ * a.lowMixed := by
  rw [chain_telescope (fun x => x) arch fresh discarded, Descent.lowMixed, Nat.cast_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  simp only [h j (mem_range.mp hj), Nat.cast_mul]
  have hd : (a.order (j+1) : ℝ) + a.drop j = a.order j := by
    exact_mod_cast a.step (mem_range.mp hj)
  rw [← hd]; ring
end Telescope

section Comparison
variable {V I H D : Type} [Fintype I] [Fintype H] [Fintype D]

/-- `leaves i` is the sum of the leaf energies divided by their shares;
`normBill` is the sum of the R-weighted log row norms including sqrt(k). -/
def ScalarComparison (e : ℝ) (width mass contact : V → ℝ) (packet : I → V)
    (output : H → V) (leaves : I → ℝ) (normBill : ℝ) : Prop :=
  (∑ h, contact (output h)) ≤ (∑ h, width (output h) * mass (output h) / e) +
    (∑ i, (contact (packet i) - width (packet i) * mass (packet i) / e + leaves i)) + normBill

/-- Equation (2) for Q independent copies of the *one* retained channel. -/
theorem equation_two {e δ normBill : ℝ} {width mass contact : V → ℝ}
    (arch sq energy : V → ℝ) (packet : I → V) (q : V) (z : D → V) (leaves : I → ℝ)
    (hW : ∀ v, energy v = arch v + δ / 2 * sq v + width v * mass v / e - contact v)
    {Q : ℕ} (hc : ScalarComparison e width mass contact packet
       (Sum.elim (fun _ : Fin Q => q) z) leaves normBill) :
    Q * contact q ≤ Q * (width q * mass q / e) +
      δ / 2 * ((∑ i, sq (packet i)) - ∑ j, sq (z j)) +
      (∑ i, arch (packet i)) - (∑ j, arch (z j)) +
      (∑ i, (leaves i - energy (packet i))) + (∑ j, energy (z j)) + normBill := by
  simp only [ScalarComparison, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  simp only [hW, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hc ⊢
  linarith

theorem one_packet (c rate leaf : ℝ) : (c ≤ rate + (c - rate + leaf)) ↔ 0 ≤ leaf :=
  Stage3b.scalar_volume_cancels c rate leaf

/-- Two disjoint packets: unlike an unchanged scalar row, the contact of the
union has an off-diagonal term not present on the packet side. The inequality
excludes every larger value of that term, even with nonnegative leaf costs. -/
theorem two_packet_obstruction (c₁ c₂ b₁ b₂ r₁ r₂ leaf normBill cross e : ℝ) :
    (c₁ + c₂ + cross ≤ (b₁+b₂)*(r₁+r₂)/e +
      (c₁-b₁*r₁/e + (c₂-b₂*r₂/e) + leaf) + normBill) ↔
    cross ≤ (b₁*r₂+b₂*r₁)/e + leaf + normBill := by
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linarith

theorem strict_nonidentity :
    (∀ c rate : ℝ, c ≤ rate + (c-rate+0)) ∧
    ¬ ((0:ℝ)+0+3 ≤ (1+1)*(1+1)/1 + (0-1*1/1+(0-1*1/1)+0)+0) := by
  exact ⟨fun c r => (one_packet c r 0).mpr le_rfl, by norm_num⟩
end Comparison

section Replication
open Stage3b (diagonalEnergy dispersion)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Reassemble the actual leaf dispersions (including the full starts) and
residue energies. There is no assumption on the sign of W. -/
theorem equation_three (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {J Z : ℕ}
    (a b : Descent J) (D S : V)
    (ha : a.order 0 = Z) (hb : b.order 0 = Z) (hzero : b.order J = 0) (hZ : 0 < Z)
    (hda : ∀ j < J, (a.drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ) / J) :
    let disp := fun (k : ℕ) (v : V) =>
      dispersion (range k) W (fun _ => v) (fun _ => (Z : ℝ)⁻¹) ((k : ℝ) • v)
    let P := a.lowMixed
    let Q := b.highMixed
    2 * ((Q : ℝ)*P - (P : ℝ)*Q) * ((W D S + W S D)/2) = 0 ∧
    ((Q : ℝ) * (disp Z S + ∑ j ∈ range J, (disp (a.order (j+1)) D +
      diagonalEnergy W ((a.order (j+1) : ℝ) • D + (a.drop j : ℝ) • S))) +
     (P : ℝ) * (disp Z (D-S) + ∑ j ∈ range J, (disp (b.order (j+1)) D +
      diagonalEnergy W ((b.order j : ℝ) • D - (b.drop j : ℝ) • S)))) / Q ≤
        4 * J * (Z : ℝ)^2 * |diagonalEnergy W D| +
        2 * J * (1 + (Z : ℝ)/J)^2 * |diagonalEnergy W S| := by
  refine ⟨exact_mixed_cancellation _ _ _, ?_⟩
  simp only [binary_packet_dispersion, sub_self, mul_zero, zero_mul, zero_add]
  exact normalized_cost W a b D S ha hb hzero hZ hda hdb

/-- Reindexing the two finite families in (2) by interval, copy, and step
suffices to combine (2) and (3). The reindexings are required for arbitrary
summands, not merely for one particular homogeneous energy. -/
theorem replicated_comparison {I R U : Type} [Fintype I] [Fintype R] [Fintype U]
    {J Z : ℕ} (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : I → Descent J) (b : Descent J)
    (D S : I → V) (packet : U → V) (z : R → V) (leaves : U → ℝ) (q : V)
    (arch sq width mass contact : V → ℝ) (e δ norms : ℝ)
    (ha : ∀ i, (a i).order 0 = Z) (hb : b.order 0 = Z) (hzero : b.order J = 0) (hZ : 0 < Z)
    (hda : ∀ i j, j < J → ((a i).drop j : ℝ) ≤ 1 + (Z : ℝ)/J)
    (hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ)/J)
    (hW : ∀ v, diagonalEnergy W v = arch v + δ/2 * sq v + width v * mass v/e - contact v)
    (hc : ScalarComparison e width mass contact packet
      (Sum.elim (fun _ : Fin b.highMixed => q) z) leaves norms)
    (inputs : ∀ f : V → ℝ → ℝ,
      let line := fun (k : ℕ) (v : V) => f ((k : ℝ) • v)
        (Stage3b.leafCharge (range k) W (fun _ => v) (fun _ => (Z : ℝ)⁻¹))
      (∑ u, f (packet u) (leaves u)) = ∑ i,
        ((b.highMixed : ℝ) * (line Z (S i) + ∑ j ∈ range J, line ((a i).order (j+1)) (D i)) +
        ((a i).lowMixed : ℝ) * (line Z (D i-S i) + ∑ j ∈ range J, line (b.order (j+1)) (D i))))
    (outputs : ∀ f : V → ℝ, (∑ r, f (z r)) = ∑ i,
      ((b.highMixed : ℝ) * (∑ j ∈ range J, f (((a i).order (j+1) : ℝ) • D i +
         ((a i).drop j : ℝ) • S i)) +
       ((a i).lowMixed : ℝ) * (∑ j ∈ range J, f ((b.order j : ℝ) • D i -
         (b.drop j : ℝ) • S i)))) :
    (b.highMixed : ℝ) * contact q ≤ b.highMixed * (width q * mass q / e) +
      δ/2 * ((∑ u, sq (packet u)) - ∑ r, sq (z r)) +
      (∑ u, arch (packet u)) - (∑ r, arch (z r)) +
      b.highMixed * (∑ i, (4 * J * (Z : ℝ)^2 * |diagonalEnergy W (D i)| +
        2 * J * (1 + (Z : ℝ)/J)^2 * |diagonalEnergy W (S i)|)) + norms := by
  have h := equation_two arch sq (diagonalEnergy W) packet q z leaves hW hc
  apply h.trans
  apply add_le_add_left
  rw [add_assoc _ (∑ u, (leaves u - diagonalEnergy W (packet u)))]
  apply add_le_add_right
  have hin := inputs (fun v c => c - diagonalEnergy W v)
  dsimp only at hin
  rw [hin, outputs, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hstep := replicated_cost W (a i) b (D i) (S i) (ha i) hb hzero hZ (hda i) hdb
  have hd (k : ℕ) (v : V) : Stage3b.leafCharge (range k) W (fun _ => v)
      (fun _ => (Z : ℝ)⁻¹) - diagonalEnergy W ((k : ℝ) • v) =
      carryDispersionCoeff Z k * diagonalEnergy W v := binary_packet_dispersion W Z k v
  have hz (v : V) : carryDispersionCoeff Z Z * diagonalEnergy W v = 0 := by
    simp [carryDispersionCoeff]
  simp only [hd, hz, zero_add]
  unfold principalCost complementCost at hstep
  rw [sum_add_distrib, sum_add_distrib] at hstep
  linarith

/-- The right-translated companion doubles the price, and the old divisor
precisely undoes that doubling. -/
theorem remove_companion (s n e b r q residual : ℝ) :
    (q * ((b+b)*(r+r)/(2*e)) + (residual+residual)) / (2*s*n^2*q) =
    (q * (b*r/e) + residual) / (s*n^2*q) := by
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Exact leading rate at the rounded masses themselves. -/
theorem scalar_rate {s n N : ℝ} {Q : ℕ} (hs : s ≠ 0) (hn : n ≠ 0) (hq : Q ≠ 0)
    (m₀ mNeg : ℝ) :
    (∑ _ : Fin Q, (n*s*m₀)*(n*s*mNeg)/(s*N)) / (s*n^2*Q) = m₀*mNeg/N := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (Q : ℝ) ≠ 0 := by exact_mod_cast hq
  by_cases hN : N = 0
  · simp [hN]
  field_simp

/-- The limit is taken along arbitrary positive independent copy counts.
One never needs to choose a fixed replication degree before taking n large. -/
theorem scalar_rate_limit {s N x y : ℝ} {ampl m₀ mNeg : ℕ → ℝ} {copies : ℕ → ℕ}
    (hs : s ≠ 0) (hn : ∀ n, ampl n ≠ 0) (hq : ∀ n, copies n ≠ 0)
    (h₀ : Tendsto m₀ atTop (𝓝 x)) (hm : Tendsto mNeg atTop (𝓝 y)) :
    Tendsto (fun n => (∑ _ : Fin (copies n),
      (ampl n*s*m₀ n)*(ampl n*s*mNeg n)/(s*N)) / (s*(ampl n)^2*copies n))
      atTop (𝓝 (x*y/N)) := by
  apply ((h₀.mul hm).div_const N).congr'
  exact Eventually.of_forall fun n => (scalar_rate hs (hn n) (hq n) (m₀ n) (mNeg n)).symm

/-- An O((1+log n)/n) row-norm bill disappears after normalization. -/
theorem norm_bill_limit (C : ℝ) :
    Tendsto (fun n : ℝ => C * ((1 + Real.log n) / n)) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id).add
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  simpa [add_div] using h.const_mul C

end Replication

section Limits

/-- Finite list kernel majorant in (4). -/
def listCost {I : Type} [Fintype I] (t β height : I → ℝ) (cap : ℝ) :=
  ∑ i, Real.exp (-t i) * (height i ^ 2 * β i + cap ^ 2 * β i ^ 2) * Real.log (2 / β i)

/-- Tolerance form of the passage from (2) to (4). `self` contains the
archimedean and discriminant telescopes; `res` the replicated bill in (3).
The cutoff, amplification, list estimates and rounding are external inputs,
not a uniform limit over all lists. -/
theorem equation_four {I : Type} [Fintype I] (t β height : I → ℝ)
    (cap C read rate s N : ℝ) (hs : 0 < s)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (n : ℝ) (Q : ℕ) (contact m₀ mNeg self res norms : ℝ),
      0 < n ∧ 0 < Q ∧
      Q * contact ≤ Q * ((n*s*m₀)*(n*s*mNeg)/(s*N)) + self + res + norms ∧
      read ≤ Q * contact / (s*n^2*Q) + ε ∧ m₀*mNeg/N ≤ rate + ε ∧
      self / (s*n^2*Q) ≤ C * listCost t β height cap + ε ∧
      res / (s*n^2*Q) ≤ ε ∧ norms / (s*n^2*Q) ≤ ε) :
    read - rate ≤ C * listCost t β height cap := by
  by_contra! bad
  let ε := (read - rate - C * listCost t β height cap) / 6
  obtain ⟨n,Q,c,x,y,u,v,w,hn,hq,h,r,b,d,z,l⟩ := approx ε (by unfold ε; linarith)
  have he := scalar_rate (N := N) hs.ne' hn.ne' hq.ne' x y
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hh := div_le_div_of_nonneg_right h (show 0 ≤ s*n^2*Q by positivity)
  rw [add_div, add_div, add_div, he] at hh
  unfold ε at *; linarith

/-- Equation (1), in finite convex-quadrature form. Correlation, covariance
and list-price control are separate hypotheses. -/
def ShellQuadrature (read rate budget : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (w p r cost : Fin m → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, p i - r i ≤ cost i) ∧
    read ≤ (∑ i, w i * p i) + ε ∧ (∑ i, w i * r i) ≤ rate + ε ∧
    (∑ i, w i * cost i) ≤ budget + ε

theorem equation_one {read rate budget : ℝ} (h : ShellQuadrature read rate budget) :
    read - rate ≤ budget := by
  by_contra! bad
  obtain ⟨m,w,p,r,c,hw,hc,h₁,h₂,h₃⟩ := h ((read-rate-budget)/4) (by linarith)
  have he := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i)
  simp only [mul_sub, sum_sub_distrib] at he
  linarith

open Shtukas.FrontB Shtukas.FrontB.Phase4 Stage3a

theorem promoted_shell {G : Type} [Group G] [Fintype G] (sh : G → ℕ → ℝ) (K : ℕ)
    (input : ∀ (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1),
      ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∃ A : ℕ → ℕ → ℝ,
        (∀ n l, l < n + 2 → 0 ≤ A n l ∧ A n l ≤ M / (1 + l)) ∧
        ∀ n, let P := unitHarmonicPacket γ ψ hψ n
          ShellQuadrature (primeCorrelation sh K P.T (primeProfile P.F)) P.R
            (C * ∑ l ∈ range (n+2), ((1 : ℝ) + l) * A n l ^ 2)) : StageShellInput sh := by
  refine ⟨K, fun γ ψ hψ => ?_⟩
  obtain ⟨C,M,hc,hm,A,ha,h⟩ := input γ ψ hψ
  exact ⟨C,M,hc,hm,A,ha,fun n => equation_one (h n)⟩

end Limits
end
end Shtukas.Stage3f
