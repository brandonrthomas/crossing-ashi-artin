module

public import Shtukas.Stage3iBVRandomProfile

@[expose] public section

/-!
# From Eq. (4) to the backward-shell bound (Sections 4.6–4.7)

Given Eq. (4) (`FiniteListBound L K C`) for a mass-one cutoff `K`, every admissible shell
profile `P` satisfies `BackwardShellBound`'s inequality: the shell `ℓ` is cut into
`N_ℓ = ⌈16 e^{2ℓ}⌉` cells of width `ρ_ℓ = 1/N_ℓ`, each labelled cell receives an independent
random interval whose expected profile is the cell profile (`exists_cellSampler`, through
`Stage3d.common_uniform_interval`), Eq. (4) is applied to every realization and averaged
(`CellFamily.corr_sub_baseline_le`), and the resulting costs are summed over the cells:
`∑ e^{-a}(m²ρ + H²ρ²) log(2/ρ) ≤ 306 |G| ∑_ℓ (1+ℓ) A_ℓ²` and
`∑ e^{-a} m² ρ² ≤ |G| ∑_ℓ (1+ℓ) A_ℓ²` with `H = e^{T/2} (∑_ℓ A_ℓ²)^{1/2}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Filter Finset
open Shtukas.Tier1

noncomputable section

section Numerics

theorem exp_mass_sq_le {a b m A : ℝ} (hab : b - a ≤ 1) (hm0 : 0 ≤ m)
    (hm : m ≤ Real.exp (b / 2) * A) : Real.exp (-a) * m ^ 2 ≤ 3 * A ^ 2 := by
  have h1 : m ^ 2 ≤ Real.exp b * A ^ 2 := by
    calc m ^ 2 ≤ (Real.exp (b / 2) * A) ^ 2 := pow_le_pow_left₀ hm0 hm 2
      _ = Real.exp b * A ^ 2 := by rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
  have h2 : Real.exp (-a) * Real.exp b ≤ 3 := by
    rw [← Real.exp_add]
    calc Real.exp (-a + b) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (-a) * m ^ 2 ≤ Real.exp (-a) * (Real.exp b * A ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp (-a) * Real.exp b) * A ^ 2 := by ring
    _ ≤ 3 * A ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem log_two_div_cellWidth_le (ℓ : ℕ) : Real.log (2 / cellWidth ℓ) ≤ 34 * (1 + (ℓ : ℝ)) := by
  have hN := cellCount_le ℓ
  have hpos := cellCount_pos ℓ
  have e : 2 / cellWidth ℓ = 2 * (cellCount ℓ : ℝ) := by
    unfold cellWidth; rw [div_div_eq_mul_div, div_one]
  rw [e]
  have h1 : Real.log (2 * (cellCount ℓ : ℝ)) ≤ Real.log (34 * Real.exp (2 * (ℓ : ℝ))) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 : Real.log 34 ≤ 34 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  linarith

theorem log_two_div_cellWidth_nonneg (ℓ : ℕ) : 0 ≤ Real.log (2 / cellWidth ℓ) := by
  have h := cellWidth_le ℓ
  have h0 := cellWidth_pos ℓ
  exact Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)

theorem exp_cellWidth_le (ℓ : ℕ) : Real.exp ((ℓ : ℝ) + 1) * cellWidth ℓ ≤ Real.exp (-(ℓ : ℝ)) := by
  have h := exp_mul_cellWidth ℓ
  have e : Real.exp (1 - (ℓ : ℝ)) = Real.exp 1 * Real.exp (-(ℓ : ℝ)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  rw [e] at h
  have := Real.exp_one_lt_d9
  have := Real.exp_pos (-(ℓ : ℝ))
  nlinarith

theorem sum_decay (n : ℕ) : ∑ ℓ ∈ range n, (1 + (ℓ : ℝ)) * Real.exp (-(ℓ : ℝ)) ≤ 6 := by
  have hr0 : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
  have hr : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    have : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hterm : ∀ ℓ : ℕ, (1 + (ℓ : ℝ)) * Real.exp (-(ℓ : ℝ)) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) ^ ℓ := by
    intro ℓ
    have h1 := Real.add_one_le_exp ((ℓ : ℝ) / 2)
    have e1 : Real.exp (-(1 / 2 : ℝ)) ^ ℓ = Real.exp (-((ℓ : ℝ) / 2)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have e2 : Real.exp ((ℓ : ℝ) / 2) * Real.exp (-(ℓ : ℝ)) = Real.exp (-((ℓ : ℝ) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, ← e2]
    have := Real.exp_pos (-(ℓ : ℝ))
    nlinarith
  have h1r : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 (by linarith)
  rw [pow_zero, ← Finset.range_eq_Ico] at hg
  have h3 : 1 / (1 - Real.exp (-(1 / 2 : ℝ))) ≤ 3 := by
    rw [div_le_iff₀ h1r]; linarith
  calc ∑ ℓ ∈ range n, (1 + (ℓ : ℝ)) * Real.exp (-(ℓ : ℝ))
      ≤ ∑ ℓ ∈ range n, 2 * Real.exp (-(1 / 2 : ℝ)) ^ ℓ := Finset.sum_le_sum fun ℓ _ => hterm ℓ
    _ = 2 * ∑ ℓ ∈ range n, Real.exp (-(1 / 2 : ℝ)) ^ ℓ := by rw [Finset.mul_sum]
    _ ≤ 6 := by linarith

theorem shell_cost1 (ℓ : ℕ) {A S : ℝ} (hS : 0 ≤ S) :
    (cellCount ℓ : ℝ) * ((3 * A ^ 2 * cellWidth ℓ + Real.exp ((ℓ : ℝ) + 1) * S * cellWidth ℓ ^ 2) *
        Real.log (2 / cellWidth ℓ)) ≤
      102 * ((1 + (ℓ : ℝ)) * A ^ 2) + 34 * ((1 + (ℓ : ℝ)) * Real.exp (-(ℓ : ℝ))) * S := by
  have hN := cellCount_mul_width ℓ
  have hρ := cellWidth_pos ℓ
  have hL := log_two_div_cellWidth_le ℓ
  have hL0 := log_two_div_cellWidth_nonneg ℓ
  have he := exp_cellWidth_le ℓ
  have e : (cellCount ℓ : ℝ) * ((3 * A ^ 2 * cellWidth ℓ + Real.exp ((ℓ : ℝ) + 1) * S *
      cellWidth ℓ ^ 2) * Real.log (2 / cellWidth ℓ)) =
      (3 * A ^ 2 + (Real.exp ((ℓ : ℝ) + 1) * cellWidth ℓ) * S) *
        ((cellCount ℓ : ℝ) * cellWidth ℓ) * Real.log (2 / cellWidth ℓ) := by ring
  rw [e, hN, mul_one]
  have h1 : 3 * A ^ 2 + (Real.exp ((ℓ : ℝ) + 1) * cellWidth ℓ) * S ≤
      3 * A ^ 2 + Real.exp (-(ℓ : ℝ)) * S := by
    linarith [mul_le_mul_of_nonneg_right he hS]
  have h2 : 0 ≤ 3 * A ^ 2 + Real.exp (-(ℓ : ℝ)) * S :=
    add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le hS)
  have h3 : 0 ≤ 3 * A ^ 2 + (Real.exp ((ℓ : ℝ) + 1) * cellWidth ℓ) * S :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.exp_pos _).le hρ.le) hS)
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  calc (3 * A ^ 2 + (Real.exp ((ℓ : ℝ) + 1) * cellWidth ℓ) * S) * Real.log (2 / cellWidth ℓ)
      ≤ (3 * A ^ 2 + Real.exp (-(ℓ : ℝ)) * S) * (34 * (1 + (ℓ : ℝ))) :=
        mul_le_mul h1 hL hL0 h2
    _ = _ := by ring

theorem shell_cost2 (ℓ : ℕ) (A : ℝ) :
    (cellCount ℓ : ℝ) * (3 * A ^ 2 * cellWidth ℓ ^ 2) ≤ (1 + (ℓ : ℝ)) * A ^ 2 := by
  have hN := cellCount_mul_width ℓ
  have hρ := cellWidth_le ℓ
  have hρ0 := cellWidth_pos ℓ
  have e : (cellCount ℓ : ℝ) * (3 * A ^ 2 * cellWidth ℓ ^ 2) =
      3 * A ^ 2 * cellWidth ℓ * ((cellCount ℓ : ℝ) * cellWidth ℓ) := by ring
  rw [e, hN, mul_one]
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hA := sq_nonneg A
  nlinarith

theorem sum_over_cells {G : Type*} [Fintype G] (Lmax : ℕ) (φ : ℕ → ℝ) :
    ∑ k : G × CellIdx Lmax, φ (k.2.1 : ℕ) =
      (Fintype.card G : ℝ) * ∑ ℓ ∈ range Lmax, (cellCount ℓ : ℝ) * φ ℓ := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun ℓ => (cellCount ℓ : ℝ) * φ ℓ) Lmax

end Numerics

section Family

variable {G : Type} [Fintype G] {T : ℝ} {Lmax : ℕ}

/-- The labelled cell family of a shell profile `F` on `(T - Lmax, T]`. -/
def shellFamily (F : G → ℝ → ℝ)
    (smp : ∀ k : G × CellIdx Lmax, CellSampler (cellProfile (F k.1) (cellLeft T k.2)
      (cellRight T k.2)) (cellLeft T k.2) (cellRight T k.2)) :
    CellFamily G (G × CellIdx Lmax) where
  lab := Prod.fst
  a k := cellLeft T k.2
  b k := cellRight T k.2
  h k := cellProfile (F k.1) (cellLeft T k.2) (cellRight T k.2)
  s := smp
  lo := T - Lmax
  hi := T
  lt k := cellLeft_lt_right T k.2
  width k := by rw [cellWidth_eq]; exact cellWidth_le _
  lo_le k := window_le_cellLeft T k.2
  le_hi k := cellRight_le_window T k.2
  sep k k' hne hlab := cells_separated T (fun hc => hne (Prod.ext hlab hc))

/-- The mean profile of the cell family is the shell profile itself. -/
theorem shellFamily_meanProfile (F : G → ℝ → ℝ)
    (smp : ∀ k : G × CellIdx Lmax, CellSampler (cellProfile (F k.1) (cellLeft T k.2)
      (cellRight T k.2)) (cellLeft T k.2) (cellRight T k.2))
    (hF : ∀ τ t, t ∉ Ioc (T - (Lmax : ℝ)) T → F τ t = 0) :
    (shellFamily F smp).meanProfile = F := by
  classical
  funext σ x
  have hsum : ∑ k, (shellFamily F smp).meanTerm k σ x =
      ∑ c : CellIdx Lmax, (Ioc (cellLeft T c) (cellRight T c)).indicator (fun _ => (1 : ℝ)) x *
        (Real.exp (x / 2) * F σ x) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [CellFamily.meanTerm, shellFamily, cellProfile]
    by_cases hx : x ∈ Ioc (cellLeft T c) (cellRight T c) <;> simp [hx]
  unfold CellFamily.meanProfile
  rw [hsum, ← Finset.sum_mul, sum_cells]
  by_cases hx : x ∈ Ioc (T - Lmax) T
  · rw [indicator_of_mem hx, one_mul, ← mul_assoc, ← Real.exp_add,
      show -(x / 2) + x / 2 = 0 by ring, Real.exp_zero, one_mul]
  · rw [indicator_of_notMem hx, zero_mul, mul_zero, hF σ x hx]

end Family

open Classical in
/-- **Sections 4.6–4.7.** Eq. (4) with a mass-one cutoff implies the backward-shell bound. -/
theorem backwardShellBound_of_finiteListBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    {K : ℕ}
    (hK : ∀ p : ℕ, p.Prime → K < p →
      ∑ c : (L ≃ₐ[ℚ] L), Shtukas.Stage3g.frobeniusWeight L c p = 1)
    {C : ℝ} (hC : 0 ≤ C) (hFL : FiniteListBound L K C) : BackwardShellBound L := by
  refine ⟨K, hK, 306 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * C + 1, by positivity,
    fun T Lmax P => ?_⟩
  have hyp : ∀ k : (L ≃ₐ[ℚ] L) × CellIdx Lmax,
      ∃ s : CellSampler (cellProfile (P.F k.1) (cellLeft T k.2) (cellRight T k.2))
        (cellLeft T k.2) (cellRight T k.2),
        s.m ≤ Real.exp (cellRight T k.2 / 2) * P.A (k.2.1 : ℕ) := by
    rintro ⟨τ, c⟩
    obtain ⟨-, evar, hev0, hvar, hbd⟩ := P.shell_bound τ (c.1 : ℕ) c.1.isLt
    exact exists_cellSampler ⟨cellLeft_lt_right T c, P.nonneg τ, hev0,
      (eVariationOn.mono _ (cell_subset_shell T c)).trans hvar,
      fun t ht => hbd t (cell_subset_shell T c ht),
      fun t ht => P.right_cont τ t ⟨(window_le_cellLeft T c).trans_lt ht.1,
        ht.2.le.trans (cellRight_le_window T c)⟩⟩
  choose smp hsm using hyp
  set Φ := shellFamily (T := T) P.F smp with hΦ
  have hmean : Φ.meanProfile = P.F := shellFamily_meanProfile P.F smp P.support
  set S := ∑ ℓ ∈ range Lmax, P.A ℓ ^ 2 with hS
  set Q := ∑ ℓ ∈ range Lmax, (1 + (ℓ : ℝ)) * P.A ℓ ^ 2 with hQ
  set H := Real.exp (T / 2) * Real.sqrt S with hHdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ℓ _ => sq_nonneg _
  have hSQ : S ≤ Q := Finset.sum_le_sum fun ℓ _ => by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith [sq_nonneg (P.A ℓ)]
  have hcard : (0 : ℝ) < Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have hAS : ∀ ℓ, ℓ < Lmax → P.A ℓ ≤ Real.sqrt S := by
    intro ℓ hℓ
    have h1 : P.A ℓ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun ℓ => P.A ℓ ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_range.mpr hℓ)
    calc P.A ℓ = Real.sqrt (P.A ℓ ^ 2) := (Real.sqrt_sq (P.A_nonneg ℓ)).symm
      _ ≤ Real.sqrt S := Real.sqrt_le_sqrt h1
  have hH : ∀ k, (Φ.s k).m ≤ H := by
    rintro ⟨τ, c⟩
    show (smp (τ, c)).m ≤ Real.exp (T / 2) * Real.sqrt S
    have h1 := hsm (τ, c)
    have h2 : Real.exp (cellRight T c / 2) ≤ Real.exp (T / 2) :=
      Real.exp_le_exp.mpr (by linarith [cellRight_le_window T c])
    exact h1.trans (mul_le_mul h2 (hAS _ c.1.isLt) (P.A_nonneg _) (Real.exp_pos _).le)
  have hH2 : ∀ c : CellIdx Lmax, Real.exp (-cellLeft T c) * H ^ 2 ≤
      Real.exp (((c.1 : ℕ) : ℝ) + 1) * S := by
    intro c
    rw [hHdef, mul_pow, Real.sq_sqrt hS0, sq (Real.exp _), ← Real.exp_add, add_halves,
      ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [shell_le_cellLeft T c])) hS0
  -- the two cost sums
  let φ1 : ℕ → ℝ := fun ℓ => (3 * P.A ℓ ^ 2 * cellWidth ℓ +
    Real.exp ((ℓ : ℝ) + 1) * S * cellWidth ℓ ^ 2) * Real.log (2 / cellWidth ℓ)
  let φ2 : ℕ → ℝ := fun ℓ => 3 * P.A ℓ ^ 2 * cellWidth ℓ ^ 2
  have per1 : ∀ k : (L ≃ₐ[ℚ] L) × CellIdx Lmax, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 *
      (Φ.b k - Φ.a k) + H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k)) ≤
        φ1 (k.2.1 : ℕ) := by
    rintro ⟨τ, c⟩
    show Real.exp (-cellLeft T c) * ((smp (τ, c)).m ^ 2 * (cellRight T c - cellLeft T c) +
      H ^ 2 * (cellRight T c - cellLeft T c) ^ 2) * Real.log (2 / (cellRight T c - cellLeft T c))
        ≤ φ1 (c.1 : ℕ)
    rw [cellWidth_eq]
    have e1 : Real.exp (-cellLeft T c) * (smp (τ, c)).m ^ 2 ≤ 3 * P.A (c.1 : ℕ) ^ 2 :=
      exp_mass_sq_le (by rw [cellWidth_eq]; linarith [cellWidth_le (c.1 : ℕ)])
        (smp (τ, c)).m_nonneg (hsm (τ, c))
    have hρ := cellWidth_pos (c.1 : ℕ)
    have hL0 := log_two_div_cellWidth_nonneg (c.1 : ℕ)
    calc Real.exp (-cellLeft T c) * ((smp (τ, c)).m ^ 2 * cellWidth (c.1 : ℕ) +
          H ^ 2 * cellWidth (c.1 : ℕ) ^ 2) * Real.log (2 / cellWidth (c.1 : ℕ))
        = (Real.exp (-cellLeft T c) * (smp (τ, c)).m ^ 2 * cellWidth (c.1 : ℕ) +
            Real.exp (-cellLeft T c) * H ^ 2 * cellWidth (c.1 : ℕ) ^ 2) *
              Real.log (2 / cellWidth (c.1 : ℕ)) := by ring
      _ ≤ φ1 (c.1 : ℕ) :=
          mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right e1 hρ.le)
            (mul_le_mul_of_nonneg_right (hH2 c) (sq_nonneg _))) hL0
  have per2 : ∀ k : (L ≃ₐ[ℚ] L) × CellIdx Lmax,
      Real.exp (-Φ.a k) * (Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) ^ 2 ≤ φ2 (k.2.1 : ℕ) := by
    rintro ⟨τ, c⟩
    show Real.exp (-cellLeft T c) * (smp (τ, c)).m ^ 2 * (cellRight T c - cellLeft T c) ^ 2
        ≤ φ2 (c.1 : ℕ)
    rw [cellWidth_eq]
    have e1 : Real.exp (-cellLeft T c) * (smp (τ, c)).m ^ 2 ≤ 3 * P.A (c.1 : ℕ) ^ 2 :=
      exp_mass_sq_le (by rw [cellWidth_eq]; linarith [cellWidth_le (c.1 : ℕ)])
        (smp (τ, c)).m_nonneg (hsm (τ, c))
    exact mul_le_mul_of_nonneg_right e1 (sq_nonneg _)
  have hC1 : ∑ k, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) +
      H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k)) ≤
        306 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Q := by
    have hdec := sum_decay Lmax
    calc _ ≤ ∑ k : (L ≃ₐ[ℚ] L) × CellIdx Lmax, φ1 (k.2.1 : ℕ) :=
          Finset.sum_le_sum fun k _ => per1 k
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ℓ ∈ range Lmax, (cellCount ℓ : ℝ) * φ1 ℓ :=
          sum_over_cells Lmax φ1
      _ ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ℓ ∈ range Lmax, (102 * ((1 + (ℓ : ℝ)) * P.A ℓ ^ 2) +
            34 * ((1 + (ℓ : ℝ)) * Real.exp (-(ℓ : ℝ))) * S) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => shell_cost1 ℓ hS0) hcard.le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (102 * Q + 34 * S *
            ∑ ℓ ∈ range Lmax, (1 + (ℓ : ℝ)) * Real.exp (-(ℓ : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (102 * Q + 34 * S * 6) := by
          gcongr
      _ ≤ 306 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Q := by nlinarith
  have hC2 : (∑ k, Real.exp (-Φ.a k) * (Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) ^ 2) /
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ Q := by
    rw [div_le_iff₀ hcard]
    calc _ ≤ ∑ k : (L ≃ₐ[ℚ] L) × CellIdx Lmax, φ2 (k.2.1 : ℕ) :=
          Finset.sum_le_sum fun k _ => per2 k
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ ℓ ∈ range Lmax, (cellCount ℓ : ℝ) * φ2 ℓ :=
          sum_over_cells Lmax φ2
      _ ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Q :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => shell_cost2 ℓ (P.A ℓ)) hcard.le
      _ = Q * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by ring
  have main := CellFamily.corr_sub_baseline_le L Φ hC hFL hH
  rw [hmean] at main
  have hCC : C * (∑ k, Real.exp (-Φ.a k) * ((Φ.s k).m ^ 2 * (Φ.b k - Φ.a k) +
      H ^ 2 * (Φ.b k - Φ.a k) ^ 2) * Real.log (2 / (Φ.b k - Φ.a k))) ≤
        C * (306 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Q) := mul_le_mul_of_nonneg_left hC1 hC
  have hfin : (306 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * C + 1) * Q =
      C * (306 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Q) + Q := by ring
  rw [hfin]
  linarith

end

end Shtukas.Stage3i
