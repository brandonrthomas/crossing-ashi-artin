module

public import Mathlib

@[expose] public section

/-!
# Front B — Shifted prime-power correlation and class log-derivatives

Provenance: `ShiftedPrimePowerBound` ⇔ raw `w285283` (`P/M45704.lean:35–53`), `ClassLogDerivatives` ≅ raw `v478720` (`P/M98670.lean:21–34`), `ApproximationFromCorrelation` ⇔ statement of raw `w789340` (`P/M32764.lean:21–37`).
Several proofs are de-obfuscated transcriptions of the Alpöge archive proofs cited above.
-/

/-! Exact Stage 4B hypotheses and profiles, with separate symbols for the smoothing parameter
`δ` of the correlation bound and the small contour displacement `shift`. -/

open MeasureTheory Complex
open scoped BigOperators Classical

namespace Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G]

/-- Nonnegative Frobenius class weights, of total mass one at all but finitely many primes. -/
def FrobeniusWeights (sh : G → ℕ → ℝ) : Prop :=
  (∀ c p, 0 ≤ sh c p) ∧ (∀ p, ∑ c, sh c p ≤ 1) ∧
    {p : ℕ | p.Prime ∧ ∑ c, sh c p ≠ 1}.Finite

noncomputable def stepProfile (η : ℝ) (samples : ℕ → ℝ) (start : ℕ) (u : ℝ) : ℝ :=
  if (start : ℝ) * η ≤ u then samples ⌊(u - start * η) / η⌋₊ else 0

noncomputable def assembleSteps {ι : Type*} [Fintype ι] (η : ℝ)
    (profile : G → ℕ → ℕ → ℕ → ℝ) (label : ι → G) (size start : ι → ℕ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with label i = τ,
    stepProfile η (profile τ ⌊(start i : ℝ) * η⌋₊ (size i)) (start i) u

/-- The exact prime-power shift and cutoffs. `shift = 0` is the undamped correlation. -/
noncomputable def dampedCorrelation (sh : G → ℕ → ℝ) (K₀ : ℕ) (T shift : ℝ)
    (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊Real.exp T⌋₊ with p.Prime ∧ K₀ < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * Real.exp (-(shift * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * Real.exp (-u)

noncomputable def primeCorrelation (sh : G → ℕ → ℝ) (K₀ : ℕ) (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  dampedCorrelation sh K₀ T 0 f

noncomputable def weightedMass (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ, ∫ u in (0 : ℝ)..T, f τ u * Real.exp (-u)

noncomputable def mass (T : ℝ) (f : G → ℝ → ℝ) : ℝ := ∑ τ, ∫ u in (0 : ℝ)..T, f τ u

noncomputable def trivialMassTerm (T : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  weightedMass T f * mass T f / Fintype.card G

/-- `M45704:35–53`: literal raw correlation hypothesis, including its order of quantifiers. -/
def ShiftedPrimePowerBound (sh : G → ℕ → ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β ≤ 1 / 10 → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ C₁ : ℝ, ∃ K₀ : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T ≥ T₀,
      ∃ η : ℝ, 0 < η ∧ η ≤ β ∧ ∃ profile : G → ℕ → ℕ → ℕ → ℝ,
        (∀ (τ : G) (b n k : ℕ), 0 ≤ profile τ b n k ∧ profile τ b n k ≤ n) ∧
        (∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → profile τ b n k = 0) ∧
        (∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
          c₁ * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), profile τ b n k) ∧
        ∀ (ι : Type) [Fintype ι] (label : ι → G) (size start : ι → ℕ),
          (∀ i, Real.exp (ε * T) ≤ size i ∧ (size i : ℝ) ≤ Real.exp (9 / 10 * T)) →
          (∀ i, (start i : ℝ) * η + β ≤ T) →
          (∀ i j, i ≠ j → label i = label j →
            (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
          primeCorrelation sh K₀ T (assembleSteps η profile label size start) ≤
            trivialMassTerm T (assembleSteps η profile label size start) +
              ∑ i, (size i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
                (C₁ * Real.log (size i) + δ * T) +
              Real.exp (ε * T) * (1 + weightedMass T (assembleSteps η profile label size start))

noncomputable def FourierOn (T : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * Complex.exp (t * u * I)

def SupportedBV (T : ℝ) (F : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (F τ) ∧ BoundedVariationOn (F τ) (Set.Icc 0 T) ∧
    ∀ u, u ∉ Set.Icc 0 T → F τ u = 0

noncomputable def primeProfile (F : G → ℝ → ℝ) : G → ℝ → ℝ :=
  fun τ u => Real.exp (u / 2) * F τ u

noncomputable def packetProfile (γ : ℝ) (ψ : G → ℂ) (u₀ T : ℝ) : G → ℝ → ℝ := fun τ u =>
  if 0 ≤ u ∧ u ≤ T then u₀ / (u₀ + u) * (1 + (ψ τ * Complex.exp (γ * u * I)).re) else 0

noncomputable def packetMass (u₀ T : ℝ) : ℝ := u₀ * Real.log (1 + T / u₀)

noncomputable def profileEnergy (T : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∑ τ, ∫ u in (0 : ℝ)..T, F τ u ^ 2

noncomputable def approximationError (A C₁ ε δ T : ℝ) : ℝ :=
  A * ((2 * ε * T) ^ 2 * (|C₁| * Real.log (1 + 1 / (2 * ε)) +
    δ * (1 + 1 / (2 * ε))) + (1 + |C₁|) * (2 * ε * T))

/-- At fixed parameters the first two normalized error terms do not shrink with the window. -/
theorem approximationError_div_packetMass_sq (A C₁ δ : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    let L := Real.log (1 + 1 / (2 * ε))
    let B := packetMass (2 * ε * T) T
    approximationError A C₁ ε δ T / B ^ 2 =
      A * (|C₁| / L + δ * Real.exp L / L ^ 2 + (1 + |C₁|) / (L * B)) := by
  let L := Real.log (1 + 1 / (2 * ε))
  let u := 2 * ε * T
  have hu : 0 < u := by dsimp [u]; positivity
  have hArg : 1 < 1 + 1 / (2 * ε) := by
    have h : 0 < 1 / (2 * ε) := by positivity
    linarith
  have hL : 0 < L := Real.log_pos hArg
  have eL : Real.exp L = 1 + 1 / (2 * ε) := Real.exp_log (by linarith)
  have hB : packetMass u T = u * L := by
    unfold packetMass
    rw [show T / u = 1 / (2 * ε) by dsimp [u]; field_simp]
  change approximationError A C₁ ε δ T / packetMass u T ^ 2 =
    A * (|C₁| / L + δ * Real.exp L / L ^ 2 + (1 + |C₁|) / (L * packetMass u T))
  rw [hB]
  unfold approximationError
  change A * (u ^ 2 * (|C₁| * L + δ * (1 + 1 / (2 * ε))) + (1 + |C₁|) * u) / (u * L) ^ 2 =
    A * (|C₁| / L + δ * Real.exp L / L ^ 2 + (1 + |C₁|) / (L * (u * L)))
  rw [← eL]
  field_simp [hu.ne', hL.ne']

/-- The output of the analytic approximation theorem `M32764:21–37`. -/
def PacketApproximation (sh : G → ℕ → ℝ) (γ : ℝ) (ψ : G → ℂ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
    ∃ (K₀ : ℕ) (A C₁ : ℝ), ∀ ε δ T₀ : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
      ∃ T ≥ T₀, ∃ F P Q : G → ℝ → ℝ,
        SupportedBV T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
        profileEnergy T F ≤ C₀ * (2 * ε * T) ∧
        (∀ τ u, F τ u = packetProfile γ ψ (2 * ε * T) T τ u + P τ u + Q τ u) ∧
        (∀ τ, IntervalIntegrable (P τ) volume 0 T ∧ IntervalIntegrable (Q τ) volume 0 T) ∧
        (∀ τ t, ‖FourierOn T (P τ) t‖ ≤ C₀ * m * packetMass (2 * ε * T) T * β ∧
          (t ≠ 0 → ‖FourierOn T (P τ) t‖ ≤ C₀ * m * packetMass (2 * ε * T) T / |t|)) ∧
        (∀ τ t, ‖FourierOn T (Q τ) t‖ ≤ C₀ * (1 + |γ|) * packetMass (2 * ε * T) T / m ∧
          (t ≠ 0 → ‖FourierOn T (Q τ) t‖ ≤ C₀ * (1 + |γ|) * packetMass (2 * ε * T) T / |t|)) ∧
        primeCorrelation sh K₀ T (primeProfile F) ≤
          trivialMassTerm T (primeProfile F) + approximationError A C₁ ε δ T

/-- The arithmetic analytic seam, not a proof of the raw correlation hypothesis or of its
profile approximation theorem. -/
def ApproximationFromCorrelation (sh : G → ℕ → ℝ) : Prop :=
  ShiftedPrimePowerBound sh → FrobeniusWeights sh → ∀ (γ : ℝ) (ψ : G → ℂ),
    (∀ τ, ‖ψ τ‖ ≤ 1) → PacketApproximation sh γ ψ

noncomputable def classSeriesTerm (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) *
      (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

/-- Exact finite log-derivative package, `M98670:21–34`. -/
structure ClassLogDerivatives (sh : G → ℕ → ℝ) where
  index : Type
  [finite : Fintype index]
  fn : index → ℂ → ℂ
  coef : G → index → ℂ
  C : ℝ
  B : ℝ
  entire : ∀ k, Differentiable ℂ (fn k)
  nonzero : ∀ k s, 1 / 2 < (s : ℂ).re → fn k s ≠ 0
  polynomial : ∀ k s, 0 ≤ (s : ℂ).re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  hermitian : ∀ σ k, coef σ⁻¹ k = star (coef σ k)
  logDerivative : ∀ σ s, 1 < (s : ℂ).re → HasSum (classSeriesTerm sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] ClassLogDerivatives.finite

namespace ClassLogDerivatives

variable {sh : G → ℕ → ℝ} (D : ClassLogDerivatives sh)

noncomputable def theta (γ : ℝ) (σ : G) : ℂ :=
  ∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)

noncomputable def coefficientMass : ℝ := ∑ k, ∑ σ, ‖D.coef σ k‖

noncomputable def realLogDerivative (k : D.index) (shift t : ℝ) : ℝ :=
  (logDeriv (D.fn k) (1 / 2 + shift + t * I)).re

noncomputable def spectralFunctional (T shift : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∑ k, ∫ t : ℝ, D.realLogDerivative k shift t *
    (∑ σ, D.coef σ k * ∑ τ, FourierOn T (F (σ * τ)) t * star (FourierOn T (F τ) t)).re

noncomputable def spectralEnergy (T shift : ℝ) (F : G → ℝ → ℝ) : ENNReal :=
  ∑ k, ∫⁻ t : ℝ, ENNReal.ofReal (|D.realLogDerivative k shift t| * ∑ τ, ‖FourierOn T (F τ) t‖ ^ 2)

end ClassLogDerivatives

noncomputable def tiltedMassTerm (T shift : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  (∑ τ, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - shift) * u))) *
    (∑ τ, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - shift) * u)) / Fintype.card G

noncomputable def trivialContourTerm (T shift : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, ((1 / 2 + shift + t * I - 1)⁻¹).re * ‖∑ τ, FourierOn T (F τ) t‖ ^ 2 /
    Fintype.card G

end Shtukas.FrontB
