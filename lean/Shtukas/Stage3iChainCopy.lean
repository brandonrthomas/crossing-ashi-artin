module

public import Shtukas.Stage3iComparisonData

@[expose] public section

/-!
# One copy of a chain family (Sections 4.2, 4.3, 4.5)

* `linDescent J Z w`: the rounded linear descent `Z = a_0 ≥ ⋯ ≥ a_J = w`, steps `≤ 1 + Z/J`;
* transfer lemmas for `Stage3f.ScalarComparison`: deletion of identically zero outputs,
  reindexing, and summation over independent copies;
* `copy_comparison`: for one copy of `M'` chains with marked step vectors `V₀ ≤ V₁` (values in
  `{0,1}`, positive terminals separated) and `Z = 2^κ` leaves, `κ ≥ 1`, the comparison field of
  `ScalarFilteredJetComparison` applied with the slot certificate of
  `Stage3f.Chains.presentation`, `Stage3f.Chains.every_level` and
  `Stage3f.Chains.signed_pivots` at every slot (the packet rows have entries in `{0, ±1, ±2}`,
  hence are integral; leaves and outputs are step profiles), after deleting the identically zero
  merge minima, gives the comparison with outputs the retained order and one residue
  `a_{j+1} V₁ + (a_j - a_{j+1}) V₀` per step per chain.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter
open Shtukas.Tier1

noncomputable section

section Descents

/-- Rounded linear descent from `Z` to `w` in `J` steps. -/
def linDescent (J Z w : ℕ) : Stage3d.Descent J where
  order j := w + (Z - w) * (J - j) / J
  decreases j _ :=
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))) _

theorem linDescent_zero {J Z w : ℕ} (hJ : 0 < J) (hw : w ≤ Z) :
    (linDescent J Z w).order 0 = Z := by
  show w + (Z - w) * (J - 0) / J = Z
  rw [Nat.sub_zero, Nat.mul_div_cancel _ hJ]
  omega

theorem linDescent_last (J Z w : ℕ) : (linDescent J Z w).order J = w := by
  show w + (Z - w) * (J - J) / J = w
  simp

theorem linDescent_drop {J Z w : ℕ} (hJ : 0 < J) (_hw : w ≤ Z) {j : ℕ} (hj : j < J) :
    ((linDescent J Z w).drop j : ℝ) ≤ 1 + (Z : ℝ) / J := by
  show (((w + (Z - w) * (J - j) / J) - (w + (Z - w) * (J - (j + 1)) / J) : ℕ) : ℝ) ≤ _
  have h1 : J - j = (J - (j + 1)) + 1 := by omega
  rw [h1]
  set x := Z - w with hx
  set k := J - (j + 1)
  have hle : x * k / J ≤ x * (k + 1) / J :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  rw [show w + x * (k + 1) / J - (w + x * k / J) = x * (k + 1) / J - x * k / J by omega,
    Nat.cast_sub hle]
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have a1 : ((x * (k + 1) / J : ℕ) : ℝ) ≤ ((x * (k + 1) : ℕ) : ℝ) / J := Nat.cast_div_le
  have a2 : ((x * k : ℕ) : ℝ) < ((x * k / J : ℕ) : ℝ) * J + J := by
    exact_mod_cast Nat.lt_div_mul_add (a := x * k) hJ
  have a3 : ((x * k : ℕ) : ℝ) / J - 1 < ((x * k / J : ℕ) : ℝ) := by
    rw [div_sub_one hJr.ne', div_lt_iff₀ hJr]; linarith
  have hxZ : (x : ℝ) ≤ Z := by exact_mod_cast Nat.sub_le Z w
  have e1 : ((x * (k + 1) : ℕ) : ℝ) / J = ((x * k : ℕ) : ℝ) / J + (x : ℝ) / J := by
    push_cast; ring
  have e2 : (x : ℝ) / J ≤ (Z : ℝ) / J := div_le_div_of_nonneg_right hxZ hJr.le
  linarith

theorem linDescent_le {J Z w : ℕ} (hJ : 0 < J) (hw : w ≤ Z) {j : ℕ} (hj : j ≤ J) :
    (linDescent J Z w).order j ≤ Z := by
  have := (linDescent J Z w).order_le_start hj
  rwa [linDescent_zero hJ hw] at this

end Descents

section Transfer

variable {V : Type} [Zero V] {e : ℝ} {width mass contact : V → ℝ}

theorem sc_outputs {I H H' : Type} [Fintype I] [Fintype H] [Fintype H']
    {packet : I → V} {out : H → V} {out' : H' → V} {leaves : I → ℝ} {nb : ℝ}
    (h : Stage3f.ScalarComparison e width mass contact packet out leaves nb)
    (hsum : ∀ f : V → ℝ, f 0 = 0 → ∑ x, f (out x) = ∑ x, f (out' x))
    (hc : contact 0 = 0) (hw : width 0 * mass 0 = 0) :
    Stage3f.ScalarComparison e width mass contact packet out' leaves nb := by
  unfold Stage3f.ScalarComparison at *
  rw [← hsum contact hc, ← hsum (fun v => width v * mass v / e) (by simp only [hw, zero_div])]
  exact h

omit [Zero V] in
theorem sc_packets {I I' H : Type} [Fintype I] [Fintype I'] [Fintype H]
    {packet : I → V} {packet' : I' → V} {out : H → V} {leaves : I → ℝ} {leaves' : I' → ℝ}
    {nb nb' : ℝ} (h : Stage3f.ScalarComparison e width mass contact packet out leaves nb)
    (hsum : ∀ f : V → ℝ → ℝ, ∑ x, f (packet x) (leaves x) = ∑ x, f (packet' x) (leaves' x))
    (hnb : nb ≤ nb') : Stage3f.ScalarComparison e width mass contact packet' out leaves' nb' := by
  unfold Stage3f.ScalarComparison at *
  have := hsum (fun v l => contact v - width v * mass v / e + l)
  linarith

omit [Zero V] in
theorem sc_add {I₁ I₂ H₁ H₂ : Type} [Fintype I₁] [Fintype I₂] [Fintype H₁] [Fintype H₂]
    {p₁ : I₁ → V} {p₂ : I₂ → V} {o₁ : H₁ → V} {o₂ : H₂ → V} {l₁ : I₁ → ℝ} {l₂ : I₂ → ℝ}
    {nb₁ nb₂ : ℝ} (h₁ : Stage3f.ScalarComparison e width mass contact p₁ o₁ l₁ nb₁)
    (h₂ : Stage3f.ScalarComparison e width mass contact p₂ o₂ l₂ nb₂) :
    Stage3f.ScalarComparison e width mass contact (Sum.elim p₁ p₂) (Sum.elim o₁ o₂)
      (Sum.elim l₁ l₂) (nb₁ + nb₂) := by
  unfold Stage3f.ScalarComparison at *
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith

omit [Zero V] in
theorem sc_sigma {κ : Type} [Fintype κ] {Iκ Hκ : κ → Type} [∀ k, Fintype (Iκ k)]
    [∀ k, Fintype (Hκ k)] {packet : ∀ k, Iκ k → V} {out : ∀ k, Hκ k → V}
    {leaves : ∀ k, Iκ k → ℝ} {nb : κ → ℝ}
    (h : ∀ k, Stage3f.ScalarComparison e width mass contact (packet k) (out k) (leaves k) (nb k)) :
    Stage3f.ScalarComparison e width mass contact (fun x : (k : κ) × Iκ k => packet x.1 x.2)
      (fun x : (k : κ) × Hκ k => out x.1 x.2) (fun x => leaves x.1 x.2) (∑ k, nb k) := by
  unfold Stage3f.ScalarComparison at *
  simp only [Fintype.sum_sigma]
  calc ∑ k, ∑ h, contact (out k h)
      ≤ ∑ k, ((∑ h, width (out k h) * mass (out k h) / e) +
          (∑ i, (contact (packet k i) - width (packet k i) * mass (packet k i) / e +
            leaves k i)) + nb k) := Finset.sum_le_sum fun k _ => h k
    _ = _ := by simp only [Finset.sum_add_distrib]

end Transfer

section Columns

variable {M J : ℕ}

theorem col_eq (i : Fin M) {j : ℕ} (hj : j < J) :
    Stage3f.Chains.col J i j = M + (J - j) * M + i.val := by
  simp [Stage3f.Chains.col, hj]

theorem col_high' (i : Fin M) {j : ℕ} (hj : j < J) : M < Stage3f.Chains.col J i j := by
  rw [col_eq i hj]
  have := Nat.mul_pos (show 0 < J - j by omega) (Nat.zero_lt_of_lt i.isLt)
  omega

theorem col_bound (i : Fin M) (j : ℕ) : Stage3f.Chains.col J i j < (J + 2) * M := by
  have hM := i.isLt
  unfold Stage3f.Chains.col
  split_ifs with h
  · have := Nat.mul_le_mul_right M (Nat.sub_le J j)
    rw [Nat.add_mul, two_mul]; omega
  · rw [Nat.add_mul, two_mul]; omega

theorem col_inj' {i k : Fin M} {j l : ℕ} (hj : j < J) (hl : l < J)
    (e : Stage3f.Chains.col J i j = Stage3f.Chains.col J k l) : i = k ∧ j = l := by
  rw [col_eq i hj, col_eq k hl] at e
  have hi := i.isLt
  have hk := k.isLt
  have key : J - j = J - l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_right M (show J - j + 1 ≤ J - l by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    · have := Nat.mul_le_mul_right M (show J - l + 1 ≤ J - j by omega)
      rw [Nat.add_mul, one_mul] at this; omega
  rw [key] at e
  exact ⟨Fin.ext (by omega), by omega⟩

end Columns

section Copy

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}

/-- The vector carried by the row `(k, j)` of a chain family: `V₀ k` at the start, `V₁ k` on
the fresh rows. -/
def chainVec {M' J : ℕ} (V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E)) (p : Fin M' × Fin (J + 1)) :
    Adm (E ≃ₐ[ℚ] E) :=
  if p.2.val = 0 then V0 p.1 else V1 p.1

/-- Retained order (`none`) and step residues (`some (k, j)`). -/
def chainOut {M' J : ℕ} (a' : Fin M' → Stage3d.Descent J) (V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E))
    (o : Option (Fin M' × Fin J)) : Adm (E ≃ₐ[ℚ] E) :=
  o.elim (∑ k, ((a' k).order J : ℝ) • V0 k)
    (fun kj => ((a' kj.1).order (kj.2.val + 1) : ℝ) • V1 kj.1 +
      ((a' kj.1).drop kj.2.val : ℝ) • V0 kj.1)

/-- The column of an output. -/
def chainCol {M' J : ℕ} (o : Option (Fin M' × Fin J)) : ℕ :=
  o.elim M' (fun kj => Stage3f.Chains.col J kj.1 kj.2.val)

theorem chainCol_inj {M' J : ℕ} : Function.Injective (chainCol (M' := M') (J := J)) := by
  intro o o' h
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some kj =>
      exact absurd h (col_high' kj.1 kj.2.isLt).ne
  | some kj =>
    cases o' with
    | none => exact absurd h (col_high' kj.1 kj.2.isLt).ne'
    | some kj' =>
      obtain ⟨h1, h2⟩ := col_inj' kj.2.isLt kj'.2.isLt h
      rw [Prod.ext h1 (Fin.ext h2)]

theorem chainCol_lt {M' J : ℕ} (hM : 0 < M') (o : Option (Fin M' × Fin J)) :
    chainCol o < (J + 2) * M' := by
  cases o with
  | none => show M' < (J + 2) * M'; nlinarith
  | some kj => exact col_bound kj.1 kj.2.val

theorem card_filter_fin_lt {Z k : ℕ} (hk : k ≤ Z) :
    (univ.filter fun a : Fin Z => a.val < k).card = k := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) Z,
    ← Finset.sum_range_add_sum_Ico _ hk]
  rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (g := fun _ => 0)
      (fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1))]
  simp

omit [IsGalois ℚ E] in
theorem sum_fin_lt_smul {Z k : ℕ} (hk : k ≤ Z) (v : Adm (E ≃ₐ[ℚ] E)) :
    ∑ a : Fin Z, (if a.val < k then v else 0) = (k : ℝ) • v := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_filter_fin_lt hk,
    Nat.cast_smul_eq_nsmul]

variable (C : ScalarFilteredJetComparison L E K archReal)

/-- The chain packet rows have integer entries. -/
theorem tailRow_integral {M J : ℕ} (i : Fin M) (j k : ℕ) :
    ∃ z : ℤ, Stage3f.Chains.tailRow ℚ J i j k = z := by
  classical
  unfold Stage3f.Chains.tailRow
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩

theorem packet_integral {M J : ℕ} (p : Fin M × Fin (J + 1)) (k : ℕ) :
    ∃ z : ℤ, Stage3f.Chains.packet ℚ p k = z := by
  unfold Stage3f.Chains.packet
  split_ifs
  · exact tailRow_integral _ _ _
  · obtain ⟨a, ha⟩ := tailRow_integral (J := J) p.1 p.2 k
    obtain ⟨b, hb⟩ := tailRow_integral (J := J) p.1 (p.2.val - 1) k
    exact ⟨a - b, by simp [ha, hb]⟩

omit [IsGalois ℚ E] in
theorem chainVec_step {M' J : ℕ} {V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E)}
    (hs0 : ∀ k, IsStep (V0 k).1) (hs1 : ∀ k, IsStep (V1 k).1) (p : Fin M' × Fin (J + 1)) :
    IsStep (chainVec V0 V1 p).1 := by
  unfold chainVec
  split_ifs
  · exact hs0 _
  · exact hs1 _

omit [IsGalois ℚ E] in
theorem chainOut_step {M' J : ℕ} (a' : Fin M' → Stage3d.Descent J)
    {V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E)} (hs0 : ∀ k, IsStep (V0 k).1)
    (hs1 : ∀ k, IsStep (V1 k).1) (o : Option (Fin M' × Fin J)) :
    IsStep (chainOut a' V0 V1 o).1 := by
  cases o with
  | none =>
    simp only [chainOut, Option.elim, Submodule.coe_sum, Submodule.coe_smul]
    exact IsStep.sum _ fun k _ => (hs0 k).smul _
  | some kj =>
    simp only [chainOut, Option.elim, Submodule.coe_add, Submodule.coe_smul]
    exact ((hs1 _).smul _).add ((hs0 _).smul _)

omit [IsGalois ℚ E] in
/-- **One copy of a chain family.** -/
theorem copy_comparison {M' J Z κ : ℕ} (hM : 0 < M') (hJ : 0 < J) (hZ : Z = 2 ^ κ)
    (hκ : 1 ≤ κ) (a' : Fin M' → Stage3d.Descent J) (ha0 : ∀ k, (a' k).order 0 = Z)
    (V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E))
    (hs0 : ∀ k, IsStep (V0 k).1) (hs1 : ∀ k, IsStep (V1 k).1)
    (h0 : ∀ k g t, (V0 k).1 g t = 0 ∨ (V0 k).1 g t = 1)
    (h1 : ∀ k g t, (V1 k).1 g t = 0 ∨ (V1 k).1 g t = 1)
    (hle : ∀ k g t, (V0 k).1 g t = 1 → (V1 k).1 g t = 1)
    (hsep : ∀ g t k k', (V0 k).1 g t = 1 → (V0 k').1 g t = 1 → k = k') :
    Stage3f.ScalarComparison (absDeg E) (fun v => width v) (fun v => mass v)
      (fun v => C.contact v v)
      (fun p : Fin M' × Fin (J + 1) => ((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p)
      (chainOut a' V0 V1)
      (fun p => Stage3b.leafCharge (range ((a' p.1).order p.2)) C.energy
        (fun _ => chainVec V0 V1 p) (fun _ => (Z : ℝ)⁻¹))
      (∑ p : Fin M' × Fin (J + 1),
        if 0 < mass (((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p) then
          mass (((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p) *
            Real.log (Real.sqrt (Fintype.card (Fin M' × Fin (J + 1))) *
              rowNorm ((J + 2) * M') (Stage3f.Chains.packet ℚ p)) else 0) := by
  classical
  have hord_le : ∀ p : Fin M' × Fin (J + 1), (a' p.1).order p.2 ≤ Z := fun p => by
    have := (a' p.1).order_le_start (j := p.2.val) (by omega)
    rwa [ha0] at this
  let d : Fin M' × Fin (J + 1) → Fin Z → Adm (E ≃ₐ[ℚ] E) := fun p a =>
    if a.val < (a' p.1).order p.2 then chainVec V0 V1 p else 0
  let c : Fin Z → ℝ := fun _ => (1 / 2 : ℝ) ^ κ
  let out : Fin ((J + 2) * M') → Adm (E ≃ₐ[ℚ] E) := fun h =>
    if hh : ∃ o : Option (Fin M' × Fin J), chainCol o = h.val then chainOut a' V0 V1 hh.choose
    else 0
  have hvec01 : ∀ (p : Fin M' × Fin (J + 1)) g t, (chainVec V0 V1 p).1 g t = 0 ∨ (chainVec V0 V1 p).1 g t = 1 := by
    intro p g t; unfold chainVec; split_ifs
    · exact h0 _ g t
    · exact h1 _ g t
  -- the per-slot certificate
  have hslot : ∀ g t, ∃ (row : Fin M' × Fin (J + 1) → ℕ → ℚ) (lead : Fin M' × Fin (J + 1) → ℕ),
      Stage3f.ScalarSlot (Stage3f.Chains.packet ℚ) (fun i => slotOrder d i g t) row lead ∧
      Stage3f.UnitLevels (Stage3f.Chains.packet ℚ) row (fun i => slotOrder d i g t) ∧
      (∀ i, 0 < slotOrder d i g t → row i (lead i) ^ 2 = 1) ∧
      (∀ i, lead i < (J + 2) * M') ∧
      ∀ h : Fin ((J + 2) * M'), (out h).1 g t =
        (Stage3f.blockOrder (fun i => slotOrder d i g t) lead h : ℝ) := by
    intro g t
    let mark : Fin M' → Bool := fun k => decide ((V0 k).1 g t = 1)
    let carry : Fin M' → Bool := fun k => decide ((V1 k).1 g t = 1)
    have hord : (fun i => slotOrder d i g t) = Stage3f.Chains.inputOrder a' mark carry := by
      funext p
      unfold slotOrder Stage3f.Chains.inputOrder
      have hval : ∀ a : Fin Z, (d p a).1 g t =
          if a.val < (a' p.1).order p.2 then (chainVec V0 V1 p).1 g t else 0 := by
        intro a; simp only [d]; split_ifs <;> rfl
      have hcond : (mark p.1 = true ∨ (p.2.val ≠ 0 ∧ carry p.1 = true)) ↔
          (chainVec V0 V1 p).1 g t = 1 := by
        simp only [mark, carry, decide_eq_true_eq, chainVec]
        by_cases hp : p.2.val = 0
        · simp [hp]
        · simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
          exact ⟨fun h => h.elim (hle _ g t) id, Or.inr⟩
      by_cases hv : (chainVec V0 V1 p).1 g t = 1
      · rw [ite_eq_left (hcond.mpr hv)]
        have : (univ.filter fun a : Fin Z => (d p a).1 g t = 1) =
            univ.filter fun a : Fin Z => a.val < (a' p.1).order p.2 := by
          ext a; simp only [mem_filter, hval a]
          split_ifs with h <;> simp [h, hv]
        rw [this, card_filter_fin_lt (hord_le p)]
      · rw [ite_eq_right (fun h => hv (hcond.mp h))]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _
        rw [hval a]
        split_ifs
        · exact hv
        · norm_num
    have hsep' : Stage3f.Chains.Separated a' mark := by
      intro i k hi hk _ _
      exact hsep g t i k (of_decide_eq_true hi) (of_decide_eq_true hk)
    refine ⟨Stage3f.Chains.adapted mark ℚ, Stage3f.Chains.address mark, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hord]; exact Stage3f.Chains.presentation a' mark carry ℚ hsep'
    · rw [hord]; exact Stage3f.Chains.every_level a' mark carry ℚ
    · intro i hi
      have hi' : slotOrder d i g t = Stage3f.Chains.inputOrder a' mark carry i := congrFun hord i
      rw [hi'] at hi
      exact Stage3f.Chains.signed_pivots a' mark carry ℚ i hi
    · intro i; exact (Stage3f.Chains.finite_columns mark ℚ i).1
    · intro h
      rw [hord]
      by_cases hh : ∃ o : Option (Fin M' × Fin J), chainCol o = h.val
      · have hspec := hh.choose_spec
        have hout : out h = chainOut a' V0 V1 hh.choose := by simp only [out, dite_eq_left hh]
        rw [hout]
        generalize hh.choose = o at hspec
        cases o with
        | none =>
          change M' = h.val at hspec
          rw [← hspec, Stage3f.Chains.retained]
          simp only [chainOut, Option.elim, Submodule.coe_sum, Submodule.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mark]
          rcases h0 k g t with hk | hk <;> simp [hk]
        | some kj =>
          change Stage3f.Chains.col J kj.1 kj.2.val = h.val at hspec
          rw [← hspec, Stage3f.Chains.discarded a' mark carry kj.1 kj.2.isLt]
          simp only [chainOut, Option.elim, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mark, carry]
          have hstep := (a' kj.1).step kj.2.isLt
          rcases h0 kj.1 g t with hk | hk
          · rcases h1 kj.1 g t with hk' | hk' <;> simp [hk, hk']
          · have hk' := hle kj.1 g t hk
            simp only [hk, hk', decide_true, ↓reduceIte, mul_one]
            exact_mod_cast hstep
      · have hout : out h = 0 := by simp only [out, dite_eq_right hh]
        rw [hout]
        show (0 : ℝ) = _
        unfold Stage3f.blockOrder
        rw [Finset.sum_eq_zero]
        · simp
        intro p _
        rw [ite_eq_right]
        intro hp
        apply hh
        unfold Stage3f.Chains.address at hp
        by_cases hlt : (if mark p.1 = true then p.2.val else p.2.val - 1) < J
        · exact ⟨some (p.1, ⟨_, hlt⟩), hp⟩
        · refine ⟨none, ?_⟩
          rw [← hp]
          simp [chainCol, Stage3f.Chains.col, hlt]
  have hcmp := C.compare (Fin M' × Fin (J + 1)) ((J + 2) * M') Z c d (Stage3f.Chains.packet ℚ) out
    ⟨(⟨0, hM⟩, 0)⟩ (Nat.mul_pos (by omega) hM)
    (fun _ => ⟨κ, hκ, rfl⟩)
    (by
      simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hZ]
      push_cast
      rw [← mul_pow]; norm_num)
    (fun p a => by
      simp only [d]
      split_ifs
      · exact chainVec_step hs0 hs1 p
      · exact IsStep.zero)
    (fun p a g t => by
      simp only [d]
      split_ifs
      · exact hvec01 p g t
      · left; rfl)
    (fun p => (Stage3f.Chains.finite_columns (J := J) (fun _ => false) ℚ p).2)
    (fun p k => packet_integral p k)
    (fun h => by
      simp only [out]
      split_ifs
      · exact chainOut_step a' hs0 hs1 _
      · exact IsStep.zero)
    hslot
  -- rewrite packets, leaves and the norm bill
  have hpk : ∀ p : Fin M' × Fin (J + 1), ∑ a, d p a = ((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p := by
    intro p
    exact sum_fin_lt_smul (hord_le p) _
  have hzero_energy : C.arch (0 : Adm (E ≃ₐ[ℚ] E)) 0 + C.delta / 2 * sqForm (0 : Adm (E ≃ₐ[ℚ] E)) 0 +
      width (0 : Adm (E ≃ₐ[ℚ] E)) * mass (0 : Adm (E ≃ₐ[ℚ] E)) / absDeg E -
      C.contact (0 : Adm (E ≃ₐ[ℚ] E)) 0 = 0 := by simp
  have hlv : ∀ p : Fin M' × Fin (J + 1), (∑ a, (C.arch (d p a) (d p a) + C.delta / 2 * sqForm (d p a) (d p a) +
      width (d p a) * mass (d p a) / absDeg E - C.contact (d p a) (d p a)) / c a) =
      Stage3b.leafCharge (range ((a' p.1).order p.2)) C.energy (fun _ => chainVec V0 V1 p)
        (fun _ => (Z : ℝ)⁻¹) := by
    intro p
    have hcZ : (Z : ℝ)⁻¹ = (1 / 2 : ℝ) ^ κ := by rw [hZ]; push_cast; rw [one_div_pow, one_div]
    unfold Stage3b.leafCharge Stage3b.diagonalEnergy
    rw [Fin.sum_univ_eq_sum_range (fun i => (C.arch (if i < (a' p.1).order p.2 then
      chainVec V0 V1 p else 0) (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0) +
      C.delta / 2 * sqForm (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0)
        (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0) +
      width (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0) *
        mass (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0) / absDeg E -
      C.contact (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0)
        (if i < (a' p.1).order p.2 then chainVec V0 V1 p else 0)) / (1 / 2 : ℝ) ^ κ) Z,
      ← Finset.sum_range_add_sum_Ico _ (hord_le p)]
    rw [Finset.sum_eq_zero (s := Finset.Ico ((a' p.1).order p.2) Z) (fun i hi => by
      rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), hzero_energy, zero_div]), add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.mp hi), C.energy_diag, hcZ]
  refine sc_outputs (out := out) ?_ ?_ (by simp) (by simp)
  · refine sc_packets hcmp (fun f => Finset.sum_congr rfl fun p _ => by rw [hpk p, hlv p]) ?_
    refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
    rw [hpk p]
  · intro f hf
    refine (Fintype.sum_of_injective
      (fun o : Option (Fin M' × Fin J) => (⟨chainCol o, chainCol_lt hM o⟩ : Fin ((J + 2) * M')))
      (fun o o' h => chainCol_inj (Fin.mk.inj_iff.mp h)) _ _ ?_ ?_).symm
    · intro h hh
      have hno : ¬ ∃ o : Option (Fin M' × Fin J), chainCol o = h.val := by
        rintro ⟨o, ho⟩
        exact hh ⟨o, Fin.ext ho⟩
      simp only [out, dite_eq_right hno, hf]
    · intro o
      have hex : ∃ o' : Option (Fin M' × Fin J), chainCol o' = chainCol o := ⟨o, rfl⟩
      simp only [out]
      rw [dite_eq_left hex, chainCol_inj hex.choose_spec]

end Copy

end

end Shtukas.Stage3i
