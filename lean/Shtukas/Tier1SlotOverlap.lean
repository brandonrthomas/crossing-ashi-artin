module

public import Shtukas.Tier1PivotOverlap
public import Shtukas.Stage3iComparisonData

@[expose] public section

/-!
# Pivot overlap and the norm bill for indicator leaves

The data are those of the scalar comparison: indicator leaves `d i a`, packets
`p i = ∑ a, d i a`, integral packet rows on the first `m` columns, and outputs
`out h` that are, at every slot, the block orders of a scalar slot certificate
for the packet orders (`SlotPresented`).

* `packet_apply`: the value of a packet at a slot is its order there.
* `slot_overlap`: for any two slots `(g, s)` and `(g', t)`,
  `∑ i, p i (g, s) * p i (g', t) ≤ ∑ h, out h (g, s) * out h (g', t)`.
* `slot_overlap_self`: equality when the two slots coincide.
* `slot_overlap_multi`: the same inequality for a finite nonempty family of slots, with
  products over the family in place of the products of two values.
* `normBill_nonneg`: the Euclidean norm bill is nonnegative. A packet of positive
  mass is active at some slot, so its row is nonzero by independence of the active
  rows; a nonzero integral row has norm at least one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.PivotOverlap

open Finset MeasureTheory Stage3i Stage3f

variable {I G : Type} [Fintype I] {m Z : ℕ}

/-- Slot presentation: at every slot the packet orders have a scalar slot certificate
with leading columns below `m`, and the outputs are its block orders. -/
def SlotPresented (d : I → Fin Z → Adm G) (rows : I → ℕ → ℚ) (out : Fin m → Adm G) : Prop :=
  ∀ g t, ∃ (row : I → ℕ → ℚ) (lead : I → ℕ),
    ScalarSlot rows (fun i => slotOrder d i g t) row lead ∧ (∀ i, lead i < m) ∧
      ∀ h : Fin m, (out h).1 g t = (blockOrder (fun i => slotOrder d i g t) lead h : ℝ)

variable {d : I → Fin Z → Adm G} {rows : I → ℕ → ℚ} {out : Fin m → Adm G}

omit [Fintype I] in
/-- The value of a packet of indicator leaves at a slot is its order there. -/
theorem packet_apply (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1) (i : I) (g : G)
    (t : ℝ) : (∑ a, d i a : Adm G).1 g t = (slotOrder d i g t : ℝ) := by
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  unfold slotOrder
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rcases hb i a g t with h | h <;> simp [h]

/-- **Pivot overlap at two slots**, for the packets and outputs of a slot presentation. -/
theorem slot_overlap (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (ht : ∀ i, rows i ∈ through ℚ m) (hp : SlotPresented d rows out) (g : G) (s : ℝ) (g' : G)
    (t : ℝ) :
    ∑ i, (∑ a, d i a : Adm G).1 g s * (∑ a, d i a : Adm G).1 g' t ≤
      ∑ h, (out h).1 g s * (out h).1 g' t := by
  obtain ⟨row, lead, T, -, ho⟩ := hp g s
  obtain ⟨row', lead', T', -, ho'⟩ := hp g' t
  simp_rw [packet_apply hb, ho, ho']
  have h := pivotOverlap ht T T'
  rw [← Fin.sum_univ_eq_sum_range
    (fun h => blockOrder (fun i => slotOrder d i g s) lead h *
      blockOrder (fun i => slotOrder d i g' t) lead' h) m] at h
  exact_mod_cast h

/-- **Pivot overlap at one slot**: the squares of the outputs and of the packets have
the same sum. -/
theorem slot_overlap_self (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (hp : SlotPresented d rows out) (g : G) (t : ℝ) :
    ∑ i, (∑ a, d i a : Adm G).1 g t * (∑ a, d i a : Adm G).1 g t =
      ∑ h, (out h).1 g t * (out h).1 g t := by
  obtain ⟨row, lead, T, hm, ho⟩ := hp g t
  simp_rw [packet_apply hb, ho]
  have h := pivotOverlap_self T hm
  rw [← Fin.sum_univ_eq_sum_range
    (fun h => blockOrder (fun i => slotOrder d i g t) lead h *
      blockOrder (fun i => slotOrder d i g t) lead h) m] at h
  exact_mod_cast h.symm

/-- **Pivot overlap at several slots**, for the packets and outputs of a slot presentation:
for a finite nonempty family of slots `(g s, t s)`,
`∑ i, ∏ s, p i (g s, t s) ≤ ∑ h, ∏ s, out h (g s, t s)`. -/
theorem slot_overlap_multi {S : Type} [Fintype S] [Nonempty S]
    (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (ht : ∀ i, rows i ∈ through ℚ m) (hp : SlotPresented d rows out) (g : S → G) (t : S → ℝ) :
    ∑ i, ∏ s, (∑ a, d i a : Adm G).1 (g s) (t s) ≤ ∑ h, ∏ s, (out h).1 (g s) (t s) := by
  choose row lead T _ ho using fun s => hp (g s) (t s)
  simp_rw [packet_apply hb, ho]
  have h := pivotOverlap_multi ht T
  rw [← Fin.sum_univ_eq_sum_range
    (fun h => ∏ s, blockOrder (fun i => slotOrder d i (g s) (t s)) (lead s) h) m] at h
  exact_mod_cast h

/-- A nonzero integral row on the first `m` columns has Euclidean norm at least one. -/
theorem one_le_rowNorm {row : ℕ → ℚ} (hm : row ∈ through ℚ m) (hz : ∀ k, ∃ z : ℤ, row k = z)
    (hne : row ≠ 0) : 1 ≤ rowNorm m row := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hkm : k < m := by
    by_contra h
    exact hk (hm k (not_lt.mp h))
  obtain ⟨z, hz⟩ := hz k
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hk (by simpa using hz)
  have h1 : (1 : ℝ) ≤ ((row k : ℚ) : ℝ) ^ 2 := by
    rw [hz]
    have h2 : (1 : ℤ) ≤ z ^ 2 := by
      have := Int.one_le_abs hz0
      nlinarith [sq_abs z]
    exact_mod_cast h2
  unfold rowNorm
  rw [Real.one_le_sqrt]
  exact h1.trans (single_le_sum (f := fun k => ((row k : ℚ) : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hkm))

variable [Fintype G]

omit [Fintype I] in
/-- A packet of positive mass is active at some slot. -/
theorem exists_active_of_mass_pos (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    {i : I} (hi : 0 < mass (∑ a, d i a)) : ∃ g t, 0 < slotOrder d i g t := by
  by_contra hn
  have hz : (∑ a, d i a : Adm G) = 0 := by
    apply Subtype.ext
    funext g t
    rw [packet_apply hb]
    have h0 : slotOrder d i g t = 0 := by
      by_contra hne
      exact hn ⟨g, t, Nat.pos_of_ne_zero hne⟩
    simp [h0]
  rw [hz, map_zero] at hi
  exact lt_irrefl _ hi

/-- **The norm bill is nonnegative.** -/
theorem normBill_nonneg (hI : Nonempty I)
    (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (ht : ∀ i, rows i ∈ through ℚ m) (hz : ∀ i k, ∃ z : ℤ, rows i k = z)
    (hp : SlotPresented d rows out) :
    0 ≤ ∑ i, if 0 < mass (∑ a, d i a) then
      mass (∑ a, d i a) * Real.log (Real.sqrt (Fintype.card I) * rowNorm m (rows i)) else 0 := by
  refine sum_nonneg fun i _ => ?_
  split_ifs with hi
  · obtain ⟨g, t, hq⟩ := exists_active_of_mass_pos hb hi
    obtain ⟨row, lead, T, -, -⟩ := hp g t
    have hne : rows i ≠ 0 :=
      (T.packets 0).ne_zero (⟨i, hq⟩ : {i // 0 < slotOrder d i g t})
    have h1 : 1 ≤ rowNorm m (rows i) := one_le_rowNorm (ht i) (hz i) hne
    have h2 : (1 : ℝ) ≤ Real.sqrt (Fintype.card I) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Fintype.card_pos
    exact mul_nonneg hi.le (Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2 h1))
  · exact le_rfl

end Shtukas.Tier1.PivotOverlap
