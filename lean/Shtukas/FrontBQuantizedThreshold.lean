module

public import Shtukas.FrontBGroupPosDef

@[expose] public section

/-!
# Quantized threshold refinement

-/

/-!
# Quantized threshold refinement: the character-witness threshold estimate

The character-witness bound gives: for central `θ` with integral irreducible pairings `s_ρ = ∑ θ χ_ρ`, a failure of
positive definiteness is witnessed by `χ_ρ/d_ρ` with value `≤ -N/d_ρ³`, so a post-approximation
coefficient below `3N/(16 d_max³)` suffices.

This file proves, with no gaps and on `FrontB.groupForm`:

* `scalar_of_central` — a central kernel acts on an (absolutely) irreducible matrix representation
  by a scalar (Schur's lemma in commutant form is the irreducibility hypothesis);
* `scalar_eq_pairing_div` — that scalar is `s/d`, with `s = ∑ θ σ · tr ρ(σ)` (χ, **not** conj χ);
* `groupForm_character_witness` — the character witness is *exact*: `Q_θ(χ/d) = s·N/d³`, under the
  Schur-orthogonality normalisation `∑ |χ|² = N` (a hypothesis here);
* `exists_matrixCoeff_witness`, `matrixCoeff_witness_re_le` — **correction/improvement**:
  a unitary matrix coefficient `ρ(·)ᵢⱼ` (pigeonhole; only unitarity is used, no orthogonality)
  has `|φ| ≤ 1` and `Re Q_θ(φ) ≤ -N/d²` once `Re s ≤ -1`; this is better by a factor `d`;
* `groupForm_re_split`, `exists_real_half_witness` — at `γ = 0` (real `θ`) the real/imaginary
  split loses at most a factor `2` **provided the more negative part is chosen** (the raw
  selector `w649883` takes the real part whenever it is negative and does not guarantee this);
* `signal_slope_eq` — `c_π(3κ/4)` with `c_π = 1/(2π)` and `κ = π k_*` equals `3k_*/8`;
* `quantized_threshold` — both sideband cases give the uniform constant `3N/(16 d²)`;
  `threshold_037_le` shows `3N/(16 d³)` is the weaker (still valid) bound and
  `character_threshold_037` re-derives that constant exactly from its own witness;
* `not_isPosDef_of_negative_irreducible_pairing` — capstone: central `θ`, unitary irreducible `ρ`,
  `Re ∑ θ χ_ρ ≤ -1` ⟹ `¬ IsPosDef θ` with an explicit `|φ| ≤ 1` witness of value `≤ -N/d²`.

What is *not* formalised (and is arithmetic input): centrality of `θ_γ` and integrality of
`s_ρ` (they come from the residue identity (8) and Brauer induction, not from the abstract package
`ClassLogDerivatives`).  Group-specific optimum: `(3/16)·min_ρ m_ρ/d_ρ` where `m_ρ` is the largest
`‖φ‖²` of a `|φ| ≤ 1` function in the `ρ`-isotypic component (`N/d ≤ m_ρ ≤ N`); see
`work/py/threshold_check.py` (S₃: `m = N` for `d = 2`; A₄: `m = N` for `d = 3`).
-/

open scoped BigOperators ComplexOrder
open Matrix

namespace Shtukas.FrontB.Quantized

open Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G]

/-! ### Eigenfunctions of the left-translation operator -/

theorem groupForm_of_eigen (θ φ : G → ℂ) (c : ℂ)
    (h : ∀ τ, ∑ σ, θ σ * φ (σ * τ) = c * φ τ) :
    groupForm θ φ = c * ∑ τ, ((‖φ τ‖ ^ 2 : ℝ) : ℂ) := by
  unfold groupForm
  calc ∑ σ, θ σ * ∑ τ, φ (σ * τ) * starRingEnd ℂ (φ τ)
      = ∑ τ, (∑ σ, θ σ * φ (σ * τ)) * starRingEnd ℂ (φ τ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ τ, c * (φ τ * starRingEnd ℂ (φ τ)) := by
        simp_rw [h, mul_assoc]
    _ = c * ∑ τ, ((‖φ τ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Schur scalar of a central kernel -/

/-- A central kernel commutes with the representation; irreducibility in commutant form
(every commuting matrix is scalar, i.e. Schur's lemma over `ℂ`) makes it a scalar. -/
theorem scalar_of_central {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (θ : G → ℂ)
    (hcent : ∀ g σ, θ (g * σ * g⁻¹) = θ σ)
    (hirr : ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ g, M * ρ g = ρ g * M) → ∃ c : ℂ, M = c • 1) :
    ∃ c : ℂ, ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  apply hirr
  intro g
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
  refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ fun σ => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv]
  have hc := hcent g⁻¹ σ
  rw [inv_inv] at hc
  rw [hc]
  congr 2
  group

variable {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (θ : G → ℂ) (c : ℂ)

theorem matrixCoeff_eigen (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (i j : Fin d) (τ : G) : ∑ σ, θ σ * ρ (σ * τ) i j = c * ρ τ i j := by
  have h := congrArg (fun M => (M * ρ τ) i j) hscalar
  simp only [Finset.sum_mul, smul_mul_assoc, one_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  simpa only [map_mul] using h

theorem trace_eigen (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ)) (τ : G) :
    ∑ σ, θ σ * (ρ (σ * τ)).trace = c * (ρ τ).trace := by
  simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => matrixCoeff_eigen ρ θ c hscalar i i τ

/-- The Schur scalar is `s/d` with `s = ∑ σ, θ σ · χ_ρ(σ)` — the pairing **with χ, not conj χ**. -/
theorem scalar_eq_pairing_div (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ∑ σ, θ σ * (ρ σ).trace = c * d := by
  have h := congrArg Matrix.trace hscalar
  simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at h
  exact h

/-! ### Unitary bounds -/

theorem unitary_row_sq {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i : Fin d) : ∑ k, ‖U i k‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h' : ∑ k, ((‖U i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj]
    rfl
  exact_mod_cast h'

theorem unitary_trace_norm_le {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : ‖U.trace‖ ≤ d := by
  calc ‖U.trace‖ = ‖∑ i, U i i‖ := rfl
    _ ≤ ∑ i, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i
    _ = d := by simp

/-! ### The character witness, exactly -/

/-- Exact value of the character witness `χ_ρ/d`: `Q_θ(χ/d) = c·(∑|χ|²)/d²`; with the Schur
orthogonality normalisation `∑ |χ|² = N` and `c = s/d` this is `s·N/d³`. -/
theorem groupForm_character_witness (hd : 0 < d)
    (hunit : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (horth : ∑ τ, ‖(ρ τ).trace‖ ^ 2 = Fintype.card G) :
    (∀ τ, ‖(ρ τ).trace / d‖ ≤ 1) ∧
      groupForm θ (fun τ => (ρ τ).trace / d) =
        (∑ σ, θ σ * (ρ σ).trace) * (Fintype.card G : ℂ) / (d : ℂ) ^ 3 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun τ => ?_, ?_⟩
  · rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast hd)]
    exact unitary_trace_norm_le (hunit τ)
  · rw [groupForm_of_eigen θ _ c fun τ => by
      rw [← mul_div_assoc, ← trace_eigen ρ θ c hscalar τ, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [scalar_eq_pairing_div ρ θ c hscalar]
    have : ∑ τ, ((‖(ρ τ).trace / (d : ℂ)‖ ^ 2 : ℝ) : ℂ) = (Fintype.card G : ℂ) / (d : ℂ) ^ 2 := by
      simp_rw [norm_div, Complex.norm_natCast, div_pow]
      push_cast
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast horth
    rw [this]
    field_simp

/-! ### Improvement: a unitary matrix coefficient (factor `d` better) -/

theorem exists_matrixCoeff_witness (hd : 0 < d)
    (hunit : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧
      groupForm θ φ = c * ∑ τ, ((‖φ τ‖ ^ 2 : ℝ) : ℂ) ∧
      (Fintype.card G : ℝ) / d ≤ ∑ τ, ‖φ τ‖ ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have htot : ∑ p : Fin d × Fin d, ∑ τ, ‖ρ τ p.1 p.2‖ ^ 2 = (Fintype.card G : ℝ) * d := by
    rw [Finset.sum_comm]
    have hrow : ∀ τ : G, ∑ p : Fin d × Fin d, ‖ρ τ p.1 p.2‖ ^ 2 = d := fun τ => by
      rw [Fintype.sum_prod_type]
      simp [unitary_row_sq (hunit τ)]
    simp [hrow]
  have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (Fintype.card G : ℝ) / d) (g := fun p => ∑ τ, ‖ρ τ p.1 p.2‖ ^ 2)
    (by
      rw [htot, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
      rfl)
  exact ⟨fun τ => ρ τ i j, fun τ => entry_norm_bound_of_unitary (hunit τ) i j,
    groupForm_of_eigen θ _ c fun τ => matrixCoeff_eigen ρ θ c hscalar i j τ, hij⟩

theorem matrixCoeff_witness_re_le (hd : 0 < d)
    (hunit : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hs : (∑ σ, θ σ * (ρ σ).trace).re ≤ -1) :
    ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧
      (groupForm θ φ).re ≤ -((Fintype.card G : ℝ) / (d : ℝ) ^ 2) := by
  obtain ⟨φ, hφ1, hQ, hmass⟩ := exists_matrixCoeff_witness ρ θ c hd hunit hscalar
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : c.re * d ≤ -1 := by
    have := congrArg Complex.re (scalar_eq_pairing_div ρ θ c hscalar)
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at this
    linarith
  have hc' : c.re ≤ -1 / d := by rw [le_div_iff₀ hd']; linarith
  refine ⟨φ, hφ1, ?_⟩
  rw [hQ, ← Complex.ofReal_sum, Complex.re_mul_ofReal]
  have hN : (0 : ℝ) ≤ (Fintype.card G : ℝ) / d := by positivity
  calc c.re * ∑ τ, ‖φ τ‖ ^ 2 ≤ (-1 / d) * ((Fintype.card G : ℝ) / d) := by
        have hcneg : c.re ≤ 0 := hc'.trans (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        nlinarith [mul_le_mul_of_nonpos_left hmass hcneg]
    _ = -((Fintype.card G : ℝ) / (d : ℝ) ^ 2) := by field_simp

/-! ### `γ = 0`: real kernels and the real/imaginary split -/

theorem groupForm_re_split (r : G → ℝ) (φ : G → ℂ) :
    (groupForm (fun σ => (r σ : ℂ)) φ).re =
      (groupForm (fun σ => (r σ : ℂ)) (fun τ => ((φ τ).re : ℂ))).re +
        (groupForm (fun σ => (r σ : ℂ)) (fun τ => ((φ τ).im : ℂ))).re := by
  simp only [groupForm, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, neg_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- The **argmin** real witness: at most a factor `2` is lost. -/
theorem exists_real_half_witness (r : G → ℝ) (φ : G → ℂ) :
    ∃ x : G → ℝ, (∀ τ, |x τ| ≤ ‖φ τ‖) ∧
      2 * (groupForm (fun σ => (r σ : ℂ)) (fun τ => (x τ : ℂ))).re ≤
        (groupForm (fun σ => (r σ : ℂ)) φ).re := by
  rw [groupForm_re_split]
  by_cases h : (groupForm (fun σ => (r σ : ℂ)) (fun τ => ((φ τ).re : ℂ))).re ≤
      (groupForm (fun σ => (r σ : ℂ)) (fun τ => ((φ τ).im : ℂ))).re
  · exact ⟨fun τ => (φ τ).re, fun τ => Complex.abs_re_le_norm _, by linarith⟩
  · exact ⟨fun τ => (φ τ).im, fun τ => Complex.abs_im_le_norm _, by linarith⟩

/-! ### The constant -/

/-- `k = c_π · (3κ/4)` with `c_π = 1/(2π)` (`M71019:48,144`) and `κ = π k_*`
(`w423961`, `M90937:27`, multiplies the `w393973` constant by `π`). -/
theorem signal_slope_eq (kstar : ℝ) :
    1 / (2 * Real.pi) * (3 / 4 * (Real.pi * kstar)) = 3 * kstar / 8 := by
  field_simp
  ring

/-- Uniform constant for both sideband cases: `γ ≠ 0` uses `k_* = -Re Q(φ)/2`
(`M70045:68–69`), `γ = 0` uses `k_* = -Re Q(x)` for the argmin real witness (`M70045:43`). -/
theorem quantized_threshold (hd : 0 < d)
    (hunit : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hs : (∑ σ, θ σ * (ρ σ).trace).re ≤ -1) :
    (∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧
        3 * (Fintype.card G : ℝ) / (16 * (d : ℝ) ^ 2) ≤
          1 / (2 * Real.pi) * (3 / 4 * (Real.pi * (-(groupForm θ φ).re / 2)))) ∧
      (∀ r : G → ℝ, θ = (fun σ => (r σ : ℂ)) →
        ∃ x : G → ℝ, (∀ τ, |x τ| ≤ 1) ∧
          3 * (Fintype.card G : ℝ) / (16 * (d : ℝ) ^ 2) ≤
            1 / (2 * Real.pi) * (3 / 4 * (Real.pi *
              (-(groupForm θ (fun τ => (x τ : ℂ))).re)))) := by
  obtain ⟨φ, hφ1, hφ⟩ := matrixCoeff_witness_re_le ρ θ c hd hunit hscalar hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : 3 * (Fintype.card G : ℝ) / (16 * (d : ℝ) ^ 2) =
      3 * ((Fintype.card G : ℝ) / (d : ℝ) ^ 2 / 2) / 8 := by field_simp; ring
  refine ⟨⟨φ, hφ1, ?_⟩, fun r hr => ?_⟩
  · rw [signal_slope_eq, key]; linarith
  · subst hr
    obtain ⟨x, hx1, hx⟩ := exists_real_half_witness r φ
    refine ⟨x, fun τ => (hx1 τ).trans (hφ1 τ), ?_⟩
    rw [signal_slope_eq, key]; linarith

/-- The character-witness bound `3N/(16 d³)` is implied by (weaker than) the matrix-coefficient constant. -/
theorem threshold_037_le (N : ℝ) (hN : 0 ≤ N) (hd : 1 ≤ d) :
    3 * N / (16 * (d : ℝ) ^ 3) ≤ 3 * N / (16 * (d : ℝ) ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [pow_pos (by linarith : (0 : ℝ) < d) 2]

/-- Exact character-witness constant: with `∑|χ|² = N`, `Re s ≤ -1` gives
`Re Q(χ/d) ≤ -N/d³`, hence `k ≥ 3N/(16 d³)` (γ ≠ 0 sideband). -/
theorem character_threshold_037 (hd : 0 < d)
    (hunit : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hscalar : ∑ σ, θ σ • ρ σ = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (horth : ∑ τ, ‖(ρ τ).trace‖ ^ 2 = Fintype.card G)
    (hs : (∑ σ, θ σ * (ρ σ).trace).re ≤ -1) :
    3 * (Fintype.card G : ℝ) / (16 * (d : ℝ) ^ 3) ≤
      1 / (2 * Real.pi) * (3 / 4 * (Real.pi *
        (-(groupForm θ (fun τ => (ρ τ).trace / d)).re / 2))) := by
  obtain ⟨-, hQ⟩ := groupForm_character_witness ρ θ c hd hunit hscalar horth
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [signal_slope_eq, hQ]
  set s := ∑ σ, θ σ * (ρ σ).trace
  have hre : (s * (Fintype.card G : ℂ) / (d : ℂ) ^ 3).re = s.re * Fintype.card G / (d : ℝ) ^ 3 := by
    rw [show (d : ℂ) ^ 3 = (((d : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re,
      show (Fintype.card G : ℂ) = ((Fintype.card G : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_mul_ofReal]
  rw [hre]
  have hN : (0 : ℝ) ≤ Fintype.card G := by positivity
  have : s.re * Fintype.card G ≤ -(Fintype.card G : ℝ) := by nlinarith
  have h3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have e : 3 * (-(s.re * Fintype.card G / (d : ℝ) ^ 3) / 2) / 8 * (16 * (d : ℝ) ^ 3) =
      -(3 * (s.re * Fintype.card G)) := by field_simp; ring
  rw [e]
  linarith

/-- Capstone (no Schur-scalar hypothesis): a central kernel whose pairing with a unitary,
irreducible (commutant-form) representation has real part `≤ -1` is not positive definite in
the same character-pairing convention, with an explicit bounded witness of size `≤ -N/d²`. -/
theorem not_isPosDef_of_negative_irreducible_pairing (hd : 0 < d)
    (hunit : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hcent : ∀ g σ, θ (g * σ * g⁻¹) = θ σ)
    (hirr : ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ g, M * ρ g = ρ g * M) → ∃ c : ℂ, M = c • 1)
    (hs : (∑ σ, θ σ * (ρ σ).trace).re ≤ -1) :
    ¬ IsPosDef θ ∧ ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧
      (groupForm θ φ).re ≤ -((Fintype.card G : ℝ) / (d : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := scalar_of_central ρ θ hcent hirr
  obtain ⟨φ, hφ1, hφ⟩ := matrixCoeff_witness_re_le ρ θ c hd hunit hc hs
  refine ⟨fun hpos => ?_, φ, hφ1, hφ⟩
  have h0 : 0 ≤ (groupForm θ φ).re := hpos φ
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) / (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  linarith

end Shtukas.FrontB.Quantized
