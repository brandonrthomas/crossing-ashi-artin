module

public import Shtukas.Stage3hRouteAOrder

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Capstones: `RegularizedArtinGRH` and `RegularizedArtinHolomorphy` from the shell bound

Hypotheses: the backward-shell bound `BackwardShellBound M` for the finite Galois extensions
`M/ℚ`, the classical analytic theory of Artin L-functions (`ClassicalArtinMeromorphy`: Brauer
meromorphy, the Euler product and its logarithmic derivative, Brauer–Hecke nonvanishing on
`Re s ≥ 1`, the functional equation), and the inductivity of Artin L-functions
(`ArtinInductionToRat`). No zero-location hypothesis is assumed: the Riemann hypothesis is
proved from `BackwardShellBound ℚ` (`riemannHypothesis_of_shell`), and the zeros of every
nontrivial irreducible `L(s, σ)` in `Re s > 0` are located on the critical line by Sections 6
and 7.1 (Route A).
-/

noncomputable section

namespace Shtukas.Stage3h

open Shtukas.Tier1
open Shtukas.Stage3g (frobeniusWeight RegularizedProduct ZerosOnCriticalLine
  RationalIrreducibleRegularized ArtinInductionToRat)

/-- The shell bound for every finite Galois extension of `ℚ`. -/
def ShellBoundAll : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M], BackwardShellBound M

/-- **Sections 6 and 7.1 (Route A)** for one nontrivial irreducible representation over `ℚ`. -/
theorem regularizedProduct_of_shell_routeA {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (hS : BackwardShellBound M) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {σ : Representation ℂ (M ≃ₐ[ℚ] M) V} (A : ClassicalArtinData σ) (hirr : σ.IsIrreducible)
    (hnt : ∃ g, σ g ≠ 1) : RegularizedProduct ZerosOnCriticalLine σ := by
  classical
  have hβ : (0 : ℝ) < 1 / 8 := by norm_num
  have hβ2 : (1 / 8 : ℝ) ≤ 1 / 2 := by norm_num
  set S := shellUpper_of_shell hS hβ hβ2 with hSdef
  have hsh : S.sh = fun p c => frobeniusWeight M c p := rfl
  have hline : ∀ γ : ℝ, 0 ≤ meromorphicOrderAt A.L (1 / 2 + γ * Complex.I) :=
    A.order_nonneg_on_line S hsh hβ hβ2 hS.choose_spec.2.choose_spec.1
      hS.choose_spec.2.choose_spec.2 hirr hnt
  exact A.regularizedProduct hirr hnt (A.order_nonneg_of_line S hsh hβ hβ2 hirr hnt hline)
    (fun s hs hs' => A.order_eq_zero_of_re_ne_half S hsh hβ hβ2 hirr hnt hs hs')
    (fun _ _ hf => hf)

/-- The nontrivial irreducible case over `ℚ` of the Stage 3g reduction. -/
theorem rationalIrreducibleRegularized_of_shell (hS : ShellBoundAll)
    (hC : ClassicalArtinMeromorphy) : RationalIrreducibleRegularized ZerosOnCriticalLine :=
  fun M _ _ _ V _ _ _ σ hirr hnt =>
    regularizedProduct_of_shell_routeA (hS M) (hC M V σ hirr hnt).some hirr hnt

/-- **`RegularizedArtinGRH`** (the exact target proposition, `Iff.rfl` with
`ArtinGeneralizedRiemannHypothesis.Statement`) from the shell bound, the classical Artin
theory and inductivity, via Stage 3g `regularizedArtinGRH_of_rational`. The Riemann
hypothesis it needs is `riemannHypothesis_of_shell`. -/
theorem regularizedArtinGRH_of_shell_routeA (hS : ShellBoundAll) (hC : ClassicalArtinMeromorphy)
    (red : ArtinInductionToRat) : Shtukas.Stage3g.RegularizedArtinGRH :=
  Shtukas.Stage3g.regularizedArtinGRH_of_rational red (riemannHypothesis_of_shell (hS ℚ))
    (rationalIrreducibleRegularized_of_shell hS hC)

/-- **`RegularizedArtinHolomorphy`** (the exact target proposition, `Iff.rfl` with
`ArtinRegularizedHolomorphy.Statement`), via Stage 3g
`regularizedArtinHolomorphy_of_rational`. -/
theorem regularizedArtinHolomorphy_of_shell_routeA (hS : ShellBoundAll)
    (hC : ClassicalArtinMeromorphy) (red : ArtinInductionToRat) :
    Shtukas.Stage3g.RegularizedArtinHolomorphy :=
  Shtukas.Stage3g.regularizedArtinHolomorphy_of_rational red
    fun M _ _ _ V _ _ _ σ hirr hnt =>
      (rationalIrreducibleRegularized_of_shell hS hC M V σ hirr hnt).mono fun _ _ => trivial

end Shtukas.Stage3h
