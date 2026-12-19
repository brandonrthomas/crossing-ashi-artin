module

public import Mathlib

@[expose] public section

/-!
# Front B — Group positive definiteness and character pairing

Provenance: `groupForm` = raw `w365541` (`P/M63710.lean:14`), `IsPosDef` = raw `w959766` (`P/M41277.lean:26–27`); `involution_inequalities` mirrors raw `w961033` (`P/M14354.lean:78`); `matrixTrace_positivePairing` (averaged Gram matrix, arbitrary complex representations) is new.
Several proofs are de-obfuscated transcriptions of the Alpöge archive proofs cited above.
-/

/-! The Stage 4B convention has **no** conjugate on the character in the final pairing. -/

open scoped BigOperators ComplexOrder
open Matrix

namespace Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G]

/-- The group autocorrelation quadratic form, with left translation. -/
noncomputable def groupForm (θ φ : G → ℂ) : ℂ :=
  ∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)

/-- Positive definiteness in the exact unnormalized Stage 4B convention. -/
def IsPosDef (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * star (φ τ)).re

/-- Character pairing dual to the group quadratic form. -/
def PositivePairing (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, IsPosDef θ → 0 ≤ (∑ g : G, θ g * χ g).re

/-- Normalized group average, the multiplicity of the trivial representation for a character. -/
noncomputable def groupAverage (χ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, χ g

private theorem trace_outer {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    (A * vecMulVec v (star v)).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem row_autocorrelation {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    ∑ j, (star v ᵥ* (A * B)) j * star ((star v ᵥ* B) j) =
      star v ⬝ᵥ ((A * (B * Bᴴ)) *ᵥ v) := by
  have hc : (fun j => star ((star v ᵥ* B) j)) = Bᴴ *ᵥ v := by
    change star (star v ᵥ* B) = _
    rw [star_vecMul, star_star]
  change (star v ᵥ* (A * B)) ⬝ᵥ (fun j => star ((star v ᵥ* B) j)) = _
  rw [hc, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]

/-- General matrix representations, not just unitary ones. The inverse of the averaged Gram
matrix supplies the trace normalization. -/
theorem matrixTrace_positivePairing {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    PositivePairing (fun g => (ρ g).trace) := by
  classical
  intro θ hθ
  let P : Matrix (Fin d) (Fin d) ℂ := ∑ t : G, ρ t * (ρ t)ᴴ
  have hP : P.PosDef := by
    refine Matrix.posDef_sum Finset.univ_nonempty fun t _ => ?_
    have hinj : Function.Injective (ρ t).vecMul := by
      intro x y hxy
      change x ᵥ* ρ t = y ᵥ* ρ t at hxy
      have hxy' : x ᵥ* ρ t ᵥ* ρ t⁻¹ = y ᵥ* ρ t ᵥ* ρ t⁻¹ := by rw [hxy]
      simpa only [vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one] using hxy'
    simpa only [Matrix.mul_one] using PosDef.one.mul_mul_conjTranspose_same hinj
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP.inv.posSemidef
  have hInv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  let φ : Fin m → Fin d → G → ℂ := fun k j t => (star (v k) ᵥ* ρ t) j
  have trace_eq (σ : G) : ∑ k, ∑ j, ∑ t, φ k j (σ * t) * star (φ k j t) = (ρ σ).trace := by
    have e : (ρ σ).trace = (ρ σ * P * P⁻¹).trace := by
      rw [Matrix.mul_assoc, hInv, Matrix.mul_one]
    rw [e, hv, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_outer, Finset.sum_comm]
    simp only [φ, map_mul, row_autocorrelation]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec]
    simp [P, Matrix.mul_sum]
  have assemble : ∑ σ, θ σ * (ρ σ).trace =
      ∑ k, ∑ j, ∑ σ, θ σ * ∑ t, φ k j (σ * t) * star (φ k j t) := by
    simp_rw [← trace_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change 0 ≤ (∑ σ, θ σ * (ρ σ).trace).re
  rw [assemble, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hθ (φ k j)

/-- Every genuine complex character has nonnegative real pairing with a positive-definite kernel. -/
theorem character_positivePairing {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : PositivePairing ρ.character := by
  classical
  let b := Module.finBasis ℂ V
  let matrixRep : G →* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    { toFun := fun g => LinearMap.toMatrix b b (ρ g)
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, Module.End.mul_eq_comp]
        exact LinearMap.toMatrix_comp b b b _ _ }
  have h (g : G) : ρ.character g = (matrixRep g).trace :=
    LinearMap.trace_eq_matrix_trace ℂ b (ρ g)
  rw [funext h]
  exact matrixTrace_positivePairing matrixRep

/-- Average character equals the trace of the projection onto invariants. -/
theorem groupAverage_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    groupAverage ρ.character = (Module.finrank ℂ ρ.invariants : ℂ) := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hG
  rw [groupAverage, ← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average, _root_.map_sum]

open scoped Classical in
/-- Twice the kernel of the negative involution projection (at an involution). -/
noncomputable def minusKernel (t : G) (g : G) : ℂ :=
  (if g = 1 then 1 else 0) - (if g = t then 1 else 0)

open scoped Classical in
/-- Twice the kernel of the positive involution projection minus the group average. -/
noncomputable def plusCenteredKernel (t : G) (g : G) : ℂ :=
  (if g = 1 then 1 else 0) + (if g = t then 1 else 0) +
    ((-(2 / (Nat.card G : ℝ)) : ℝ) : ℂ)

private theorem correlate_translate (φ : G → ℂ) (t : G) :
    ∑ x, Complex.normSq (φ (t * x)) = ∑ x, Complex.normSq (φ x) :=
  Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)

/-- A sum of autocorrelations over the whole group is the square of the total mass. -/
theorem sum_autocorrelations (φ : G → ℂ) :
    ∑ σ, ∑ t, φ (σ * t) * starRingEnd ℂ (φ t) = ((Complex.normSq (∑ t, φ t) : ℝ) : ℂ) := by
  rw [Finset.sum_comm, ← Complex.mul_conj, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight t) _ _ (fun _ => rfl)

omit [Group G] in
private theorem total_normSq_le (φ : G → ℂ) :
    Complex.normSq (∑ t, φ t) ≤ Nat.card G * ∑ t, Complex.normSq (φ t) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc
    ‖∑ t, φ t‖ ^ 2 ≤ (∑ t, ‖φ t‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact sq_sum_le_card_mul_sum_sq

@[simp] theorem sum_minusKernel (t : G) (f : G → ℂ) :
    ∑ g, minusKernel t g * f g = f 1 - f t := by
  classical
  simp [minusKernel, sub_mul, Finset.sum_sub_distrib, ite_mul]

@[simp] theorem sum_plusCenteredKernel (t : G) (f : G → ℂ) :
    ∑ g, plusCenteredKernel t g * f g = f 1 + f t +
      ((-(2 / (Nat.card G : ℝ)) : ℝ) : ℂ) * ∑ g, f g := by
  classical
  simp [plusCenteredKernel, add_mul, Finset.sum_add_distrib, ite_mul, ← Finset.mul_sum]

/-- The difference kernel is positive even when `t` is not an involution. -/
theorem minusKernel_posDef (t : G) : IsPosDef (minusKernel t) := by
  intro φ
  change 0 ≤ (∑ σ, minusKernel t σ * ∑ τ, φ (σ * τ) * starRingEnd ℂ (φ τ)).re
  rw [sum_minusKernel]
  have h : 0 ≤ ∑ x, Complex.normSq (φ (t * x) - φ x) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    correlate_translate, ← Finset.mul_sum] at h
  simp only [one_mul, Complex.sub_re, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]
  linarith

/-- The centered sum kernel is positive by Cauchy–Schwarz on the translated sum. -/
theorem plusCenteredKernel_posDef (t : G) : IsPosDef (plusCenteredKernel t) := by
  intro φ
  change 0 ≤ (∑ σ, plusCenteredKernel t σ * ∑ τ, φ (σ * τ) * starRingEnd ℂ (φ τ)).re
  rw [sum_plusCenteredKernel, sum_autocorrelations]
  have h := total_normSq_le (fun x => φ (t * x) + φ x)
  have hsum : ∑ x, (φ (t * x) + φ x) = 2 * ∑ x, φ x := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)
  rw [hsum, Complex.normSq_mul] at h
  simp only [Complex.normSq_add, Finset.sum_add_distrib, correlate_translate, ← Finset.mul_sum] at h
  have hcard : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have htwo : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  rw [htwo] at h
  have bound : 2 / (Nat.card G : ℝ) * Complex.normSq (∑ x, φ x) ≤
      ∑ x, Complex.normSq (φ x) + ∑ x, (φ (t * x) * starRingEnd ℂ (φ x)).re := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcard]
    nlinarith
  simp only [one_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.mul_conj,
    Complex.ofReal_re]
  linarith

/-- The exact archimedean inequalities, including subtraction of the trivial multiplicity. -/
theorem involution_inequalities (χ : G → ℂ) (hχ : PositivePairing χ) (t : G) (_ht : t * t = 1) :
    0 ≤ ((χ 1 - χ t) / 2).re ∧ 0 ≤ ((χ 1 + χ t) / 2 - groupAverage χ).re := by
  constructor
  · have h := hχ _ (minusKernel_posDef t)
    rw [sum_minusKernel] at h
    rw [Complex.div_ofNat_re]
    linarith
  · have h := hχ _ (plusCenteredKernel_posDef t)
    rw [sum_plusCenteredKernel] at h
    have hcard : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have eq : (χ 1 + χ t) / 2 - groupAverage χ =
        (χ 1 + χ t + ((-(2 / (Nat.card G : ℝ)) : ℝ) : ℂ) * ∑ g, χ g) / 2 := by
      unfold groupAverage
      push_cast
      field_simp
      ring
    rw [eq, Complex.div_ofNat_re]
    linarith

end Shtukas.FrontB
