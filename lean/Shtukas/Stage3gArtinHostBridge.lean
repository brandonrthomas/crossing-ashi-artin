module

public import Shtukas.Stage3gArtinEulerFactors
public import Shtukas.Stage3dHarmonicPoleContradiction

@[expose] public section

/-!
# Wiring the Stage 3a/3d Artin host to number-field Artin Euler factors

The promoted Stage 3d capstones `artin_of_stage3d_reflected_shell` and
`artin_of_stage3d_shell` (and the Stage 3a `artin_of_host`) are instantiated on
`G = Gal(L/ℚ)` and `sh = frobeniusWeight L`, the arithmetic Frobenius class weights of a
Galois number field `L/ℚ`. The two arithmetic fields of `ArtinInput` (`weights` and
`central`) are discharged by theorems; the remaining analytic inputs are explicit.

Main results:

* `frobeniusWeight_isFrobeniusWeights`, `frobeniusWeight_central`: the host axioms for the
  arithmetic weights.
* `powerMass_frobeniusWeight_character`, `character_classSeriesTerm_frobeniusWeight`,
  `eulerFactor_at_unramified`: at an unramified prime `p` with Frobenius `σ`, every Euler
  factor is `det (1 - z • ρ σ)`, the power pushforward of the weights pairs with `χ_ρ` to
  `tr ρ(σ ^ j)`, and the host's class series has the Artin coefficient
  `log p · tr ρ(σ ^ j) · p ^ (-j s)`.
* `regularizedProduct_of_stage3d` (and `_of_stage3d_shell`, `_of_host`): the regularized
  product statement with zeros on the critical line, for nontrivial irreducible `ρ`, from
  the host conclusion `ArtinConclusion`.
* `regularizedArtinGRH_rat`, `regularizedArtinHolomorphy_rat`: the target statements over
  the base `ℚ` for a fixed `L`.
* `regularizedArtinGRH_of_stage3d`, `regularizedArtinHolomorphy_of_stage3d`: the exact
  target propositions `RegularizedArtinGRH` and `RegularizedArtinHolomorphy`.

These are conditional results. Their hypotheses are the explicit host inputs
(`Stage3dRationalHost`, which includes the zero-free fields `ClassLogDerivatives.nonzero` and
`BrauerOrderData.Xi_nonzero`), inductivity of Artin L-functions (`ArtinInductionToRat`) and,
for the GRH form, `RiemannHypothesis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open NumberField IsDedekindDomain
open Shtukas.FrontB Shtukas.FrontB.Phase4 Shtukas.Stage3a
  Shtukas.Stage3d

namespace Shtukas.Stage3g

/-! ### The arithmetic Frobenius weights satisfy the host axioms -/

section Weights

variable (L : Type) [Field L] [NumberField L]

/-- The host's `FrobeniusWeights`: nonnegative, mass at most one, mass one at all but
finitely many primes (the primes below the different ideal). -/
theorem frobeniusWeight_isFrobeniusWeights [IsGalois ℚ L] :
    FrobeniusWeights (frobeniusWeight L) :=
  ⟨frobeniusWeight_nonneg, sum_frobeniusWeight_le_one,
    finite_setOf_sum_frobeniusWeight_ne_one⟩

/-- The host's centrality field `ArtinInput.central`. -/
theorem frobeniusWeight_central :
    ∀ (g σ : L ≃ₐ[ℚ] L) (p : ℕ), frobeniusWeight L (g * σ * g⁻¹) p = frobeniusWeight L σ p :=
  frobeniusWeight_conj

variable {L}

/-- **Power sums at unramified primes.** If `σ` is a Frobenius at an unramified prime over
`p`, the `j`-th power pushforward of the Frobenius weights pairs with the character of
any representation to `tr ρ(σ ^ j)`. -/
theorem powerMass_frobeniusWeight_character [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    {σ : L ≃ₐ[ℚ] L} (hσ : σ ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) (j : ℕ) :
    ∑ c, powerMass (fun d => (frobeniusWeight L d p : ℂ)) j c * ρ.character c =
      LinearMap.trace ℂ V (ρ (σ ^ j)) := by
  refine powerMass_character _ ρ.character σ j ?_ fun d hd => ?_
  · exact_mod_cast sum_frobeniusWeight_eq_one hp ⟨σ, hσ⟩
  · obtain ⟨hp', hd'⟩ := frobeniusWeight_ne_zero (by exact_mod_cast hd)
    obtain ⟨g, rfl⟩ := isConj_iff.mp (isConj_of_mem_unramifiedFrobenii hd' hσ)
    rw [conj_pow, Representation.char_conj]

/-- **Euler factors and power sums at an unramified prime.** Every Euler factor at the
place `p` is `det (1 - z • ρ σ)`, and the host's power masses read off the traces of the
powers `(ρ σ) ^ j`, i.e. the coefficients of `-z d/dz log det (1 - z • ρ σ)`. -/
theorem eulerFactor_at_unramified [IsGalois ℚ L] {p : ℕ} (hp : p.Prime) {σ : L ≃ₐ[ℚ] L}
    (hσ : σ ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)) {V : Type} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) :
    (∀ P : ℂ → ℂ, IsEulerFactor ρ (ratPlace ⟨p, hp⟩) P →
      ∀ z, P z = LinearMap.det (1 - z • ρ σ)) ∧
    ∀ j : ℕ, ∑ c, powerMass (fun d => (frobeniusWeight L d p : ℂ)) j c * ρ.character c =
      LinearMap.trace ℂ V (ρ σ ^ j) := by
  refine ⟨fun P hP z => hP.eq_det_of_mem_unramifiedFrobenii hσ z, fun j => ?_⟩
  rw [powerMass_frobeniusWeight_character hp hσ ρ j, map_pow]

/-- **Log-derivative coefficients.** The host's class log-derivative series for the
Frobenius weights, paired with a character, has at the unramified prime power `p ^ j` the
Artin coefficient `log p · tr ρ(σ ^ j) · p ^ (-j s)`. -/
theorem character_classSeriesTerm_frobeniusWeight [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    {σ : L ≃ₐ[ℚ] L} (hσ : σ ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) {j : ℕ} (hj : 1 ≤ j)
    (s : ℂ) :
    ∑ c, ρ.character c * classSeriesTerm (frobeniusWeight L) c s (p, j) =
      (Real.log p : ℂ) * LinearMap.trace ℂ V (ρ (σ ^ j)) * (p : ℂ) ^ (-((j : ℂ) * s)) := by
  classical
  let w : (L ≃ₐ[ℚ] L) → ℂ := fun d => (frobeniusWeight L d p : ℂ)
  have he (c : L ≃ₐ[ℚ] L) :
      ((∑ d with d ^ j = c, frobeniusWeight L d p : ℝ) : ℂ) = powerMass w j c := by
    simp [powerMass, w]
  have hpm := powerMass_frobeniusWeight_character hp hσ ρ j
  unfold classSeriesTerm
  simp only [hp, hj, and_self, ite_true, Complex.ofReal_mul, he]
  rw [← hpm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Weights

/-! ### Host inputs over a Galois number field `L/ℚ` -/

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (L) in
/-- The analytic fields of the promoted `ArtinInput` on `G = Gal(L/ℚ)` and
`sh = frobeniusWeight L`: unitary Fourier blocks, class log-derivatives of the Frobenius
weights, the spectral and contour inputs, the zero-sum normalization, and Brauer/residue
data for the Fourier blocks. The arithmetic fields `weights` and `central` are not
inputs (see `FrobeniusAnalyticInput.toArtinInput`). -/
structure FrobeniusAnalyticInput (ι β : Type) [Fintype β] where
  U : UnitaryFourierData (L ≃ₐ[ℚ] L) ι
  D : ClassLogDerivatives (frobeniusWeight L)
  spectral : SpectralInput D
  contour : PrimeContourInput D
  zero_sum : ∑ σ, D.theta 0 σ = 0
  brauer : ι → BrauerOrderData (L ≃ₐ[ℚ] L) β
  residue : ∀ i, BrauerResidueInput D (brauer i)
  character : ∀ i, (brauer i).character = fun g => (U.rep i g).trace

/-- The promoted `ArtinInput` on `Gal(L/ℚ)` with `sh = frobeniusWeight L`; its arithmetic
fields are the proved theorems `frobeniusWeight_isFrobeniusWeights` and
`frobeniusWeight_central`. -/
def FrobeniusAnalyticInput.toArtinInput {ι β : Type} [Fintype β]
    (A : FrobeniusAnalyticInput L ι β) : ArtinInput (L ≃ₐ[ℚ] L) ι β (frobeniusWeight L) where
  U := A.U
  D := A.D
  weights := frobeniusWeight_isFrobeniusWeights L
  spectral := A.spectral
  contour := A.contour
  central := frobeniusWeight_central L
  zero_sum := A.zero_sum
  brauer := A.brauer
  residue := A.residue
  character := A.character

variable (L) in
/-- The `L`-level host inputs: the analytic part of `ArtinInput` and the Stage 3d
reflected shell estimate for the arithmetic Frobenius weights. -/
structure Stage3dHostInput where
  ι : Type
  β : Type
  [fintypeβ : Fintype β]
  analytic : FrobeniusAnalyticInput L ι β
  shell : ReflectedShellInput (frobeniusWeight L)

attribute [instance] Stage3dHostInput.fintypeβ

/-- The `ρ`-level inputs: a Brauer decomposition of `χ_ρ` into Hecke characters with
completed Hecke factors (`BrauerOrderData`), the unramified log-derivative matching
(`BrauerResidueInput`), and the identification of the Artin Euler product on `Re s > 1`
with the signed product of the pole-removed Hecke factors (Brauer induction together with
the Hecke and Artin Euler products; `finrank V^G = 0` for nontrivial irreducible `ρ`).
It does not assert holomorphy of the Artin L-function: the signed product is a priori only
meromorphic (the exponents `n i` may be negative). It does contain the zero location of the
completed Hecke factors (`BrauerOrderData.Xi_nonzero`, GRH for Hecke L-functions). -/
structure BrauerArtinData (H : Stage3dHostInput L) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) where
  brauer : BrauerOrderData (L ≃ₐ[ℚ] L) H.β
  residue : BrauerResidueInput H.analytic.D brauer
  character : brauer.character = ρ.character
  eulerProduct : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (brauer.signedProduct s)

/-- The minimal correlation host of Stage 3a for the arithmetic Frobenius weights, from the
Stage 3d shell input and the proved weight axioms. -/
theorem minimalHost_frobeniusWeight (H : Stage3dHostInput L) (γ : ℝ) (ψ : (L ≃ₐ[ℚ] L) → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) : MinimalCorrelationHost H.analytic.D γ ψ 0 :=
  minimalHost_of_stage3d_shell H.analytic.D (frobeniusWeight_isFrobeniusWeights L)
    (shell_of_reflected H.shell (frobeniusWeight_central L)) γ ψ hψ

/-- The host conclusion `ArtinConclusion` together with the Euler product identification
yields the regularized product statement for a nontrivial irreducible `ρ`. -/
theorem regularizedProduct_of_artinConclusion {ι β : Type} [Fintype β]
    {A : ArtinInput (L ≃ₐ[ℚ] L) ι β (frobeniusWeight L)} {Q : BrauerOrderData (L ≃ₐ[ℚ] L) β}
    (hA : ArtinConclusion A.D Q) {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (L ≃ₐ[ℚ] L) V} (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1)
    (heuler : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (Q.signedProduct s)) :
    RegularizedProduct ZerosOnCriticalLine ρ := by
  obtain ⟨-, f, hf, hzero, hsp⟩ := hA
  rw [regularizedProduct_iff]
  refine ⟨f, hf, hzero, fun s hs => ?_⟩
  rw [finrank_invariants_eq_zero_of_isIrreducible hirr hnt, pow_zero, div_one, ← hsp s hs]
  exact heuler s hs

/-- **Capstone (irreducible, reflected shell).** The literal Stage 3d capstone
`artin_of_stage3d_reflected_shell` on `G = Gal(L/ℚ)`, `sh = frobeniusWeight L` gives the
regularized product statement (zeros on the critical line) for a nontrivial irreducible
representation, for every choice of its Euler factors. -/
theorem regularizedProduct_of_stage3d (H : Stage3dHostInput L) {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V)
    (B : BrauerArtinData H ρ) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    RegularizedProduct ZerosOnCriticalLine ρ :=
  regularizedProduct_of_artinConclusion
    (artin_of_stage3d_reflected_shell H.analytic.toArtinInput H.shell B.brauer B.residue ρ
      B.character hirr hnt) hirr hnt B.eulerProduct

/-- The same through the unreflected Stage 3d capstone `artin_of_stage3d_shell`. -/
theorem regularizedProduct_of_stage3d_shell {ι β : Type} [Fintype β]
    (A : FrobeniusAnalyticInput L ι β) (shell : StageShellInput (frobeniusWeight L)) {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V)
    (Q : BrauerOrderData (L ≃ₐ[ℚ] L) β) (hq : BrauerResidueInput A.D Q)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1)
    (heuler : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (Q.signedProduct s)) :
    RegularizedProduct ZerosOnCriticalLine ρ :=
  regularizedProduct_of_artinConclusion
    (artin_of_stage3d_shell A.toArtinInput shell Q hq ρ hρ hirr hnt) hirr hnt heuler

/-- The same through the Stage 3a host theorem `artin_of_host`, for any per-block host
family of minimal correlation hosts (for instance `minimalHost_frobeniusWeight`). -/
theorem regularizedProduct_of_host {ι β : Type} [Fintype β] (A : FrobeniusAnalyticInput L ι β)
    (m κ : ι → ℝ) (gap : ∀ i, κ i < m i / 4)
    (host : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : (L ≃ₐ[ℚ] L) → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (m i) φ ∧
        MinimalCorrelationHost A.D γ (sideband γ φ) (κ i))
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) (Q : BrauerOrderData (L ≃ₐ[ℚ] L) β)
    (hq : BrauerResidueInput A.D Q) (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible)
    (hnt : ∃ g, ρ g ≠ 1)
    (heuler : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
        (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (Q.signedProduct s)) :
    RegularizedProduct ZerosOnCriticalLine ρ :=
  regularizedProduct_of_artinConclusion
    (artin_of_host A.toArtinInput m κ gap host Q hq ρ hρ hirr hnt) hirr hnt heuler

variable (L) in
/-- Brauer data for every nontrivial irreducible representation of `Gal(L/ℚ)`. -/
def BrauerArtinFamily (H : Stage3dHostInput L) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (L ≃ₐ[ℚ] L) W), σ.IsIrreducible → (∃ g, σ g ≠ 1) →
      Nonempty (BrauerArtinData H σ)

/-- **Capstone over `ℚ` (GRH form).** For a Galois number field `L/ℚ`, the target
statement of `RegularizedArtinGRH` at `K = ℚ`: every representation of `Gal(L/ℚ)` (any
dimension, reducible or not) and every choice of Euler factors. The nontrivial irreducible
constituents go through `artin_of_stage3d_reflected_shell`, the trivial constituents
through `ζ` and the Riemann hypothesis. -/
theorem regularizedArtinGRH_rat (H : Stage3dHostInput L) (hB : BrauerArtinFamily L H)
    (RH : RiemannHypothesis) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) (P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ)
    (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants) :=
  regularizedProduct_rat (fun _ _ => ZerosOnCriticalLine.mul) zerosOnCriticalLine_one
    (zerosOnCriticalLine_zetaRegularized RH)
    (fun W _ _ _ σ hirr hnt => regularizedProduct_of_stage3d H σ (hB W σ hirr hnt).some hirr hnt)
    V ρ P hP

/-- **Capstone over `ℚ` (holomorphy form).** `RegularizedHolomorphy ρ` for every
representation of `Gal(L/ℚ)`; no Riemann hypothesis is needed. -/
theorem regularizedArtinHolomorphy_rat (H : Stage3dHostInput L) (hB : BrauerArtinFamily L H)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) : RegularizedHolomorphy ρ := by
  refine ⟨exists_isEulerFactor ρ, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hp⟩ := regularizedProduct_rat (Z := fun _ => True) (fun _ _ _ _ => trivial)
    trivial trivial (fun W _ _ _ σ hirr hnt =>
      (regularizedProduct_of_stage3d H σ (hB W σ hirr hnt).some hirr hnt).mono
        fun _ _ => trivial) V ρ P hP
  exact ⟨f, hf, hp⟩

end Host

/-! ### The exact target propositions -/

/-- **Explicit host hypothesis over `ℚ`.** For every Galois number field `M/ℚ`, Stage 3d
host inputs on `Gal(M/ℚ)` with `sh = frobeniusWeight M`, and Brauer data for each
nontrivial irreducible representation of `Gal(M/ℚ)`. These inputs include the zero-free
fields of the promoted host (`ClassLogDerivatives.nonzero` for `Re s > 1/2` and
`BrauerOrderData.Xi_nonzero` off `Re s = 1/2`), so both target propositions derived from
it are conditional on these GRH-type inputs for the auxiliary and Hecke functions. -/
def Stage3dRationalHost : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    ∃ H : Stage3dHostInput M, BrauerArtinFamily M H

/-- **`RegularizedArtinGRH`**, the exact target proposition, from: the Stage 3d host
over `ℚ` (through `artin_of_stage3d_reflected_shell` on `Gal(M/ℚ)` and
`frobeniusWeight M`), the Riemann hypothesis, and inductivity of Artin L-functions. -/
theorem regularizedArtinGRH_of_stage3d (red : ArtinInductionToRat) (RH : RiemannHypothesis)
    (host : Stage3dRationalHost) : RegularizedArtinGRH :=
  regularizedArtinGRH_of_rational red RH fun M _ _ _ W _ _ _ σ hirr hnt => by
    obtain ⟨H, hB⟩ := host M
    exact regularizedProduct_of_stage3d H σ (hB W σ hirr hnt).some hirr hnt

/-- **`RegularizedArtinHolomorphy`**, the exact target proposition, from the Stage 3d host
over `ℚ` and inductivity of Artin L-functions (no Riemann hypothesis). -/
theorem regularizedArtinHolomorphy_of_stage3d (red : ArtinInductionToRat)
    (host : Stage3dRationalHost) : RegularizedArtinHolomorphy :=
  regularizedArtinHolomorphy_of_rational red fun M _ _ _ W _ _ _ σ hirr hnt => by
    obtain ⟨H, hB⟩ := host M
    exact (regularizedProduct_of_stage3d H σ (hB W σ hirr hnt).some hirr hnt).mono
      fun _ _ => trivial

/-- `RegularizedArtinGRH` with the concrete inductivity hypothesis
(`Ind ∘ Inf` models; only their Euler product identity is assumed). -/
theorem regularizedArtinGRH_of_stage3d_induced (red : ArtinInductionToRatInduced)
    (RH : RiemannHypothesis) (host : Stage3dRationalHost) : RegularizedArtinGRH :=
  regularizedArtinGRH_of_stage3d (artinInductionToRat_of_induced red) RH host

/-- `RegularizedArtinHolomorphy` with the concrete inductivity hypothesis. -/
theorem regularizedArtinHolomorphy_of_stage3d_induced (red : ArtinInductionToRatInduced)
    (host : Stage3dRationalHost) : RegularizedArtinHolomorphy :=
  regularizedArtinHolomorphy_of_stage3d (artinInductionToRat_of_induced red) host

end Shtukas.Stage3g
