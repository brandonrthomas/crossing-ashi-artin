module

public import Shtukas.Stage3hRouteAArtinGRH
public import Shtukas.Stage3iFiniteListToEq4

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Tier1

open Stage3i Stage3h NumberField IsDedekindDomain

/-- Comparison data and the rational carry identity suffice over the base field. -/
theorem riemannHypothesis_of_comparison {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}
    (C : ScalarFilteredJetComparison ℚ E K archReal) (hcar : CarryZeroInput archReal) :
    RiemannHypothesis :=
  riemannHypothesis_of_shell (backwardShellBound_of_comparison C hcar)

/-- The overfield, cutoff and rational functional may depend on the base field. -/
def ComparisonAll : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (_ : Algebra L E) (_ : IsScalarTower ℚ L E) (K : ℕ) (archReal : (ℝ → ℝ) → ℝ),
      Nonempty (ScalarFilteredJetComparison L E K archReal) ∧ CarryZeroInput archReal

theorem ComparisonAll.shell (h : ComparisonAll) : ShellBoundAll := by
  intro L _ _ _
  obtain ⟨E, _, _, _, _, _, K, archReal, ⟨C⟩, hc⟩ := h L
  exact backwardShellBound_of_comparison C hc

theorem regularizedArtinGRH_of_comparison (h : ComparisonAll) (a : ClassicalArtinMeromorphy)
    (r : Stage3g.ArtinInductionToRat) : Stage3g.RegularizedArtinGRH :=
  regularizedArtinGRH_of_shell_routeA h.shell a r

theorem regularizedArtinHolomorphy_of_comparison (h : ComparisonAll) (a : ClassicalArtinMeromorphy)
    (r : Stage3g.ArtinInductionToRat) : Stage3g.RegularizedArtinHolomorphy :=
  regularizedArtinHolomorphy_of_shell_routeA h.shell a r

/-- Unregularized holomorphy for each nontrivial irreducible. -/
theorem artinHolomorphy_of_comparison (h : ComparisonAll) (a : ClassicalArtinMeromorphy)
    (r : Stage3g.ArtinInductionToRat) :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ g, ρ g ≠ 1) →
      (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, Stage3g.IsEulerFactor ρ v P) ∧
      ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, Stage3g.IsEulerFactor ρ v (P v)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hi hn
  have hz : ρ.invariants = ⊥ := by
    refine (hi ρ.invariants (fun g x hx => ?_)).resolve_right ?_
    · rw [(Representation.mem_invariants _ _).mp hx g]
      exact hx
    · intro ht
      obtain ⟨g, hg⟩ := hn
      exact hg (LinearMap.ext fun v => (Representation.mem_invariants _ _).mp
        (show v ∈ ρ.invariants by rw [ht]; trivial) g)
  obtain ⟨he, hp⟩ := regularizedArtinHolomorphy_of_comparison h a r K L V ρ
  refine ⟨he, fun P hP => ?_⟩
  obtain ⟨f, hf, hprod⟩ := hp P hP
  have hr : Module.finrank ℂ ρ.invariants = 0 := by rw [hz, finrank_bot]
  refine ⟨f, hf, fun s hs => ?_⟩
  have hh := hprod s hs
  rw [hr, pow_zero, div_one] at hh
  exact hh

end Shtukas.Tier1
