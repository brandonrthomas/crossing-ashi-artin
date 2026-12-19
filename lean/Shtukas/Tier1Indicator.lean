module

public import Shtukas.Stage3iComparisonData

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open Finset

/-- With one unit row, both leaves equal and both shares one half, the
comparison already implies nonnegative energy on every indicator step. -/
theorem ScalarFilteredJetComparison.indicator_nonneg {L E : Type} [Field L] [NumberField L]
    [IsGalois ℚ L] [Field E] [NumberField E] [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E]
    {K : ℕ} {archReal : (ℝ → ℝ) → ℝ} (C : ScalarFilteredJetComparison L E K archReal)
    (d : Adm (E ≃ₐ[ℚ] E)) (hs : IsStep d.1) (hd : ∀ g t, d.1 g t = 0 ∨ d.1 g t = 1) :
    0 ≤ C.energy d d := by
  classical
  let R : Unit → ℕ → ℚ := fun _ k => if k = 0 then 1 else 0
  let D : Unit → Fin 2 → Adm (E ≃ₐ[ℚ] E) := fun _ _ => d
  have echelon (q : Unit → ℕ) (j : ℕ) :
      Stage3f.Echelon (fun i : {i // j < q i} => R i) (fun _ => 0) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => by simp [R], ?_⟩
    intro i k hk
    simp [R, Nat.ne_of_gt hk]
  have hc := C.compare Unit 1 2 (fun _ => 1 / 2) D R (fun _ => d + d)
    ⟨()⟩ (by decide) (fun _ => ⟨1, by decide, by simp⟩) (by norm_num [Fin.sum_univ_two])
    (fun _ _ => hs) (fun _ _ => hd)
    (fun _ k hk => by simp [R, show k ≠ 0 by omega])
    (by
      intro i k
      by_cases h : k = 0
      · exact ⟨1, by simp [R, h]⟩
      · exact ⟨0, by simp [R, h]⟩)
    (fun _ => hs.add hs) (by
      intro g t
      let q := fun i => slotOrder D i g t
      refine ⟨R, fun _ => 0, ⟨echelon q, fun _ => rfl, fun j => (echelon q j).independent⟩,
        ?_, fun _ _ => by simp [R], fun _ => Nat.zero_lt_one, ?_⟩
      · intro j
        exact ⟨1, Matrix.det_one, fun i => by simp [Matrix.one_apply, ite_smul]⟩
      · intro h
        have he : h.val = 0 := by omega
        change d.1 g t + d.1 g t = _
        rcases hd g t with hx | hx <;>
          norm_num [Stage3f.blockOrder, he, slotOrder, D, hx])
  have hr : rowNorm 1 (R ()) = 1 := by simp [rowNorm, R]
  simp only [Stage3f.ScalarComparison, Fintype.sum_unique, Fin.sum_univ_two,
    Fintype.card_unit, Nat.cast_one, Real.sqrt_one, one_mul, D,
    hr, Real.log_one, mul_zero, ite_self, add_zero] at hc
  rw [C.energy_diag]
  linarith

end Shtukas.Stage3i
