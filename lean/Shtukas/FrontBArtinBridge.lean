module

public import Shtukas.FrontBBrauerOrderCore
public import Shtukas.FrontBExplicitFormula
public import Shtukas.ArtinFlow
public import Shtukas.ArtinCriticalSignedBrauer

@[expose] public section

/-!
# Front B — Bridges to the earlier Artin modules

Provenance: Calls `Shtukas.ArtinFlow.bochner_virtual_character_negativity` and `Shtukas.ArtinCritical.critical_coefficient_two_minus_delta_suffices` directly.
-/

/-! Exact changes of variables between the two projects' finite quadratic forms and their
centered scalar inequalities. They are bridges, not arithmetic implications between hypotheses. -/

open scoped BigOperators Classical

namespace Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G]

/-- For a real central function and a real test, `h = σ τ` converts the Stage 4B
form to the Bochner form of `ArtinFlow`. Centrality moves `h τ⁻¹` to `τ⁻¹ h`. -/
theorem groupForm_eq_bochner (θ v : G → ℝ) (hcentral : ∀ a b, θ (a * b) = θ (b * a)) :
    (groupForm (fun σ => (θ σ : ℂ)) (fun τ => (v τ : ℂ))).re =
      ∑ g : G, ∑ h : G, v g * v h * θ (g⁻¹ * h) := by
  simp only [groupForm, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun σ => ?_
  change θ σ * (v (σ * g) * v g) = v g * v (σ * g) * θ (g⁻¹ * (σ * g))
  rw [← mul_assoc g⁻¹ σ g, hcentral (g⁻¹ * σ) g, ← mul_assoc g g⁻¹ σ, mul_inv_cancel, one_mul]
  ring

/-- The `ArtinFlow` theorem produces a witness against the Stage 4B convention
when a real central virtual character has a negative coefficient. -/
theorem not_posDef_of_negative_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : ι → G → ℝ) (c : ι → ℝ) (k : ι) (dk : ℝ) (hdk : 0 < dk)
    (hcentral : ∀ i a b, χ i (a * b) = χ i (b * a))
    (hconv : ∀ i g, ∑ h : G, χ i (g⁻¹ * h) * χ k h =
      if i = k then ((Fintype.card G : ℝ) / dk) * χ k g else 0)
    (hnorm : ∑ g : G, χ k g * χ k g = (Fintype.card G : ℝ)) (hk : c k < 0) :
    ¬ IsPosDef (fun g => ((∑ i, c i * χ i g : ℝ) : ℂ)) := by
  intro h
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have bad := Shtukas.ArtinFlow.bochner_virtual_character_negativity χ c k dk hdk hG hconv hnorm hk
  have hpos : 0 ≤ (groupForm (fun g => ((∑ i, c i * χ i g : ℝ) : ℂ))
      (fun τ => (χ k τ : ℂ))).re := h (fun τ => (χ k τ : ℂ))
  have hcnt (a b : G) : ∑ i, c i * χ i (a * b) = ∑ i, c i * χ i (b * a) :=
    Finset.sum_congr rfl fun i _ => by rw [hcentral i a b]
  rw [groupForm_eq_bochner (fun g => ∑ i, c i * χ i g) (χ k) hcnt] at hpos
  exact (not_lt_of_ge hpos) bad

/-- A sum over *all* left shifts is the trivial-isotypic term. Division by `|G|` gives
the coefficient of the uniform group measure, not a critical error coefficient. -/
theorem uniform_shift_mass (A B : G → ℝ) :
    (∑ σ : G, ∑ τ : G, A τ * B (σ * τ)) / Fintype.card G =
      (∑ τ, A τ) * (∑ τ, B τ) / Fintype.card G := by
  congr 1
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (A τ * ·) (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl)

/-- With the two different time weights of the archive, the uniform shift mass is exactly
`weighted mass × mass / |G|`. No bound on that mass itself is needed. -/
theorem trivialMassTerm_eq_uniform_shifts (T : ℝ) (F : G → ℝ → ℝ) :
    trivialMassTerm T F = (∑ σ : G, ∑ τ : G,
      (∫ u in (0 : ℝ)..T, F τ u * Real.exp (-u)) * (∫ u in (0 : ℝ)..T, F (σ * τ) u)) /
        Fintype.card G :=
  (uniform_shift_mass (fun τ => ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-u))
    (fun τ => ∫ u in (0 : ℝ)..T, F τ u)).symm

/-- A left shift is read off by two group delta tests. This is the finite distinction
lost when one keeps only a class-blind scalar statistic. -/
theorem shift_selector (σ a : G) :
    (∑ τ : G, (if τ = 1 then (1 : ℝ) else 0) * (if σ * τ = a then 1 else 0)) =
      if σ = a then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul]
  simp

omit [Group G] in
/-- At the level of the scalar contradiction only, substitute `T = B²`, center by
the exact uniform mass, and use the existing critical-coefficient certificate. The `2 - δ` analogue here
would bound the *centered excess*, never the uniform component. This version takes bounds
at every positive mass; the Stage 4B theorem itself needs only selected profiles. -/
theorem critical_coefficient_on_mass_squared (F : ℝ → G → ℝ → ℝ) (time prime E : ℝ → ℝ) (δ K : ℝ)
    (m : ℕ) (hδ : 0 < δ) (hδ' : δ < 2) (hm : 1 ≤ m)
    (hupper : ∀ B > 0, prime B ≤ trivialMassTerm (time B) (F B) + ((1 - δ / 2) * B ^ 2 + K))
    (hneg : ∀ B > 0, trivialMassTerm (time B) (F B) - prime B ≤ -(m : ℝ) * (1 - δ / 4) * B ^ 2 + E B)
    (hsmall : ∀ η > 0, ∃ R : ℝ, ∀ B ≥ R, E B ≤ η * B ^ 2) : False := by
  let W (T : ℝ) := trivialMassTerm (time (√T)) (F (√T)) - prime (√T)
  refine Shtukas.ArtinCritical.critical_coefficient_two_minus_delta_suffices δ K m hδ hδ' hm W
    (fun T => E (√T)) ?_ ?_ ?_
  · intro T hT
    have h := hupper (√T) (Real.sqrt_pos.mpr hT)
    rw [Real.sq_sqrt hT.le] at h
    dsimp [W]
    linarith
  · intro T hT
    simpa [W, Real.sq_sqrt hT.le] using hneg (√T) (Real.sqrt_pos.mpr hT)
  · intro η hη
    obtain ⟨R, hR⟩ := hsmall η hη
    refine ⟨(max R 0) ^ 2, fun T hT => ?_⟩
    have hT' := (sq_nonneg (max R 0)).trans hT
    have h := hR (√T) ((le_max_left _ _).trans (by
      rw [← Real.sqrt_sq (le_max_right R 0)]
      exact Real.sqrt_le_sqrt hT))
    simpa [Real.sq_sqrt hT'] using h

/-- The complete formal seam: exact profile inputs force all critical-line orders
nonnegative, and the abstract Hecke/Brauer package supplies the entire numerator. -/
theorem artin_numerator_from_stage4B {ι : Type*} [Fintype ι] {sh : G → ℕ → ℝ}
    (P : BrauerOrderData G ι) (D : ClassLogDerivatives sh) (m : ℕ)
    (hχ : PositivePairing P.character) (hm : groupAverage P.character = (m : ℂ))
    (hS : SpectralInput D) (hPrime : PrimeContourInput D) (h0 : ∑ σ, D.theta 0 σ = 0)
    (hApprox : ApproximationFromCorrelation sh) (hQ : ShiftedPrimePowerBound sh) (hGood : FrobeniusWeights sh)
    (hOrder : ∀ γ : ℝ, ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, D.theta γ g * inducedCharacter (P.H i) (P.ψ i) g) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s, 1 < s.re → P.signedProduct s / (s - 1) ^ m = f s / (s - 1) ^ m) :=
  P.artinHolomorphyCore hχ m hm D.theta
    (posDef_from_shifted_prime_powers D hS hPrime h0 hApprox hQ hGood) hOrder

end Shtukas.FrontB
