module

public import Shtukas.Stage3iBVExpectation

@[expose] public section

/-!
# The cell grid of a backward-shell profile

Each unit shell `I_ℓ = (T - ℓ - 1, T - ℓ]`, `ℓ < Lmax`, is cut into `N_ℓ = ⌈16 e^{2ℓ}⌉`
cells of width `ρ_ℓ = 1 / N_ℓ ≤ 1/16`. The cells partition `(T - Lmax, T]`, distinct cells are
separated, and every cell of `I_ℓ` inherits the shell hypotheses of a `ShellProfile`, so it
carries a random-interval sampler (`exists_cellSampler`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Filter Finset
open Shtukas.Tier1

noncomputable section

/-- Number of cells in the shell `ℓ`. -/
def cellCount (ℓ : ℕ) : ℕ := ⌈16 * Real.exp (2 * (ℓ : ℝ))⌉₊

/-- Width of the cells in the shell `ℓ`. -/
def cellWidth (ℓ : ℕ) : ℝ := 1 / (cellCount ℓ : ℝ)

theorem cellCount_ge (ℓ : ℕ) : 16 * Real.exp (2 * (ℓ : ℝ)) ≤ cellCount ℓ := Nat.le_ceil _

theorem cellCount_ge16 (ℓ : ℕ) : (16 : ℝ) ≤ cellCount ℓ := by
  have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * ℓ)
  linarith [cellCount_ge ℓ]

theorem cellCount_pos (ℓ : ℕ) : (0 : ℝ) < cellCount ℓ := by linarith [cellCount_ge16 ℓ]

theorem cellCount_le (ℓ : ℕ) : (cellCount ℓ : ℝ) ≤ 17 * Real.exp (2 * (ℓ : ℝ)) := by
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * Real.exp (2 * (ℓ : ℝ)) by positivity)
  have h2 := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * ℓ)
  unfold cellCount; linarith

theorem cellWidth_pos (ℓ : ℕ) : 0 < cellWidth ℓ := one_div_pos.mpr (cellCount_pos ℓ)

theorem cellWidth_le (ℓ : ℕ) : cellWidth ℓ ≤ 1 / 16 :=
  one_div_le_one_div_of_le (by norm_num) (cellCount_ge16 ℓ)

theorem cellCount_mul_width (ℓ : ℕ) : (cellCount ℓ : ℝ) * cellWidth ℓ = 1 := by
  unfold cellWidth; field_simp [(cellCount_pos ℓ).ne']

theorem exp_mul_cellWidth (ℓ : ℕ) :
    Real.exp ((ℓ : ℝ) + 1) * cellWidth ℓ ≤ Real.exp (1 - (ℓ : ℝ)) / 16 := by
  unfold cellWidth
  rw [mul_one_div, div_le_div_iff₀ (cellCount_pos ℓ) (by norm_num)]
  have h := cellCount_ge ℓ
  have e1 : Real.exp (1 - (ℓ : ℝ)) * Real.exp (2 * (ℓ : ℝ)) = Real.exp ((ℓ : ℝ) + 1) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (1 - (ℓ : ℝ))]

/-- Labelled cell indices of the shells below `Lmax`. -/
abbrev CellIdx (Lmax : ℕ) := Σ ℓ : Fin Lmax, Fin (cellCount ℓ)

variable {Lmax : ℕ}

def cellLeft (T : ℝ) (c : CellIdx Lmax) : ℝ :=
  T - ((c.1 : ℕ) : ℝ) - 1 + ((c.2 : ℕ) : ℝ) * cellWidth c.1

def cellRight (T : ℝ) (c : CellIdx Lmax) : ℝ := cellLeft T c + cellWidth c.1

theorem cellLeft_lt_right (T : ℝ) (c : CellIdx Lmax) : cellLeft T c < cellRight T c := by
  unfold cellRight; linarith [cellWidth_pos c.1]

theorem shell_le_cellLeft (T : ℝ) (c : CellIdx Lmax) :
    T - ((c.1 : ℕ) : ℝ) - 1 ≤ cellLeft T c := by
  unfold cellLeft
  have := cellWidth_pos c.1
  have : (0 : ℝ) ≤ ((c.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem cellRight_le_shell (T : ℝ) (c : CellIdx Lmax) : cellRight T c ≤ T - ((c.1 : ℕ) : ℝ) := by
  unfold cellRight cellLeft
  have hk : ((c.2 : ℕ) : ℝ) + 1 ≤ cellCount c.1 := by exact_mod_cast c.2.isLt
  have h1 := cellCount_mul_width c.1
  have := cellWidth_pos c.1
  nlinarith

theorem cellWidth_eq (T : ℝ) (c : CellIdx Lmax) : cellRight T c - cellLeft T c = cellWidth c.1 := by
  unfold cellRight; ring

theorem window_le_cellLeft (T : ℝ) (c : CellIdx Lmax) : T - (Lmax : ℝ) ≤ cellLeft T c := by
  have h := shell_le_cellLeft T c
  have : ((c.1 : ℕ) : ℝ) + 1 ≤ Lmax := by exact_mod_cast c.1.isLt
  linarith

theorem cellRight_le_window (T : ℝ) (c : CellIdx Lmax) : cellRight T c ≤ T := by
  have := cellRight_le_shell T c
  have : (0 : ℝ) ≤ ((c.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

theorem cell_subset_shell (T : ℝ) (c : CellIdx Lmax) :
    Ioc (cellLeft T c) (cellRight T c) ⊆
      Ioc (T - ((c.1 : ℕ) : ℝ) - 1) (T - ((c.1 : ℕ) : ℝ)) := fun _ ht =>
  ⟨(shell_le_cellLeft T c).trans_lt ht.1, ht.2.trans (cellRight_le_shell T c)⟩

/-- Two distinct cells are separated. -/
theorem cells_separated (T : ℝ) {c c' : CellIdx Lmax} (hne : c ≠ c') :
    cellRight T c ≤ cellLeft T c' ∨ cellRight T c' ≤ cellLeft T c := by
  obtain ⟨ℓ, k⟩ := c
  obtain ⟨ℓ', k'⟩ := c'
  by_cases hℓ : ℓ = ℓ'
  · subst hℓ
    have hk : k ≠ k' := fun h => hne (by rw [h])
    have hkv : (k : ℕ) ≠ (k' : ℕ) := fun h => hk (Fin.ext h)
    have hw := cellWidth_pos ℓ
    unfold cellRight cellLeft
    simp only
    rcases lt_or_gt_of_ne hkv with h | h
    · left
      have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast h
      nlinarith
    · right
      have : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
      nlinarith
  · have hv : (ℓ : ℕ) ≠ (ℓ' : ℕ) := fun h => hℓ (Fin.ext h)
    rcases lt_or_gt_of_ne hv with h | h
    · right
      have h1 := cellRight_le_shell T (⟨ℓ', k'⟩ : CellIdx Lmax)
      have h2 := shell_le_cellLeft T (⟨ℓ, k⟩ : CellIdx Lmax)
      have : ((ℓ : ℕ) : ℝ) + 1 ≤ (ℓ' : ℕ) := by exact_mod_cast h
      simp only at h1 h2
      linarith
    · left
      have h1 := cellRight_le_shell T (⟨ℓ, k⟩ : CellIdx Lmax)
      have h2 := shell_le_cellLeft T (⟨ℓ', k'⟩ : CellIdx Lmax)
      have : ((ℓ' : ℕ) : ℝ) + 1 ≤ (ℓ : ℕ) := by exact_mod_cast h
      simp only at h1 h2
      linarith

theorem indicator_Ioc_add {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (t : ℝ) :
    (Ioc x y).indicator (fun _ => (1 : ℝ)) t + (Ioc y z).indicator (fun _ => (1 : ℝ)) t =
      (Ioc x z).indicator (fun _ => (1 : ℝ)) t := by
  by_cases h1 : t ≤ x
  · rw [indicator_of_notMem (show t ∉ Ioc x y from fun h => absurd h.1 (not_lt.mpr h1)),
      indicator_of_notMem (show t ∉ Ioc y z from fun h => absurd h.1 (not_lt.mpr (h1.trans hxy))),
      indicator_of_notMem (show t ∉ Ioc x z from fun h => absurd h.1 (not_lt.mpr h1))]; ring
  by_cases h2 : t ≤ y
  · rw [indicator_of_mem (show t ∈ Ioc x y from ⟨not_le.mp h1, h2⟩),
      indicator_of_notMem (show t ∉ Ioc y z from fun h => absurd h.1 (not_lt.mpr h2)),
      indicator_of_mem (show t ∈ Ioc x z from ⟨not_le.mp h1, h2.trans hyz⟩)]; ring
  by_cases h3 : t ≤ z
  · rw [indicator_of_notMem (show t ∉ Ioc x y from fun h => h2 h.2),
      indicator_of_mem (show t ∈ Ioc y z from ⟨not_le.mp h2, h3⟩),
      indicator_of_mem (show t ∈ Ioc x z from ⟨not_le.mp h1, h3⟩)]; ring
  · rw [indicator_of_notMem (show t ∉ Ioc x y from fun h => h2 h.2),
      indicator_of_notMem (show t ∉ Ioc y z from fun h => h3 h.2),
      indicator_of_notMem (show t ∉ Ioc x z from fun h => h3 h.2)]; ring

theorem sum_steps (x ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) (t : ℝ) :
    ∑ k : Fin n, (Ioc (x + (k : ℕ) * ρ) (x + (k : ℕ) * ρ + ρ)).indicator (fun _ => (1 : ℝ)) t =
      (Ioc x (x + n * ρ)).indicator (fun _ => (1 : ℝ)) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, indicator_Ioc_add (x := x) (y := x + n * ρ) (z := x + n * ρ + ρ)
      (by nlinarith) (by linarith)]
    congr 2
    push_cast; ring

theorem sum_shells (T : ℝ) (n : ℕ) (t : ℝ) :
    ∑ ℓ : Fin n, (Ioc (T - ((ℓ : ℕ) : ℝ) - 1) (T - ((ℓ : ℕ) : ℝ))).indicator (fun _ => (1 : ℝ)) t =
      (Ioc (T - n) T).indicator (fun _ => (1 : ℝ)) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, add_comm, indicator_Ioc_add (by linarith) (by linarith)]
    push_cast; ring_nf

/-- The cells partition `(T - Lmax, T]`. -/
theorem sum_cells (T : ℝ) (Lmax : ℕ) (t : ℝ) :
    ∑ c : CellIdx Lmax, (Ioc (cellLeft T c) (cellRight T c)).indicator (fun _ => (1 : ℝ)) t =
      (Ioc (T - Lmax) T).indicator (fun _ => (1 : ℝ)) t := by
  rw [Fintype.sum_sigma, ← sum_shells T Lmax t]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := sum_steps (T - ((ℓ : ℕ) : ℝ) - 1) (cellWidth ℓ) (cellWidth_pos ℓ).le (cellCount ℓ) t
  rw [cellCount_mul_width] at h
  have e : Ioc (T - ((ℓ : ℕ) : ℝ) - 1) (T - ((ℓ : ℕ) : ℝ)) =
      Ioc (T - ((ℓ : ℕ) : ℝ) - 1) (T - ((ℓ : ℕ) : ℝ) - 1 + 1) := by congr 1; ring
  rw [e, ← h]
  rfl

end

end Shtukas.Stage3i
