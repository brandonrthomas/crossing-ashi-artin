import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-!
# The product test

A consequence of the product formula `ColdPrice.ProductFormula` of OpenAI's Lean library, proved
against that library (Lean v4.34.1). It is the first step of the argument in the appendix of the
paper that passes from `ColdPrice.exists_pf` to the simultaneous adelic comparison.

For a finite family of nonzero tensors `T j` with integral entries, on arbitrary layouts, the
product formula applied to the tensor product of the family gives one family of samples `P` that
satisfies the sum of the individual inequalities. A repeated index encodes a multiplicity, so this
is the inequality for every combination of the tests with nonnegative integer coefficients.
It is not the componentwise statement, and it contains no mixture, measure or compactness argument.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

namespace ProductTest

variable {A K I : Type} [Field A] [Field K] [NumberField K] [Fintype I]
variable {X : I → Type} [∀ j, Finite (X j)]

/-- The archimedean term is additive on tensor products of nonzero tensors. -/
lemma arch_family (T : ∀ j, X j → K) (hn : ∀ j, T j ≠ 0) :
    Price.arch (tpi T) = ∑ j, Price.arch (T j) := by
  classical
  unfold Price.arch
  simp only [Price.archEu_tpi]
  simp_rw [Real.log_prod (fun j _ => (Price.archEu_pos _ (hn j)).ne')]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- One family of samples for the sum of finitely many test inequalities. -/
theorem family_test (H : ColdPrice A) (hH : H.ProductFormula)
    (i : K →+* A) (L : ∀ j, Layout Plane (X j)) (T : ∀ j, X j → K)
    (hn : ∀ j, T j ≠ 0) (hi : ∀ j x, IsIntegral ℤ (T j x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ v : s, H.Sample i t v,
      0 ≤ ∑ j, ((∑ v : s, v.val.place.weight *
        ((P v).price.real (L j) (i ∘ T j) - H.real (L j) (i ∘ T j))) +
          t * Price.arch (T j)) := by
  classical
  have hint : ∀ x, IsIntegral ℤ (tpi T x) := by
    intro x
    unfold tpi
    exact IsIntegral.prod (fun j => T j (x j)) (fun j _ => hi j (x j))
  obtain ⟨P, hp⟩ := hH i (Layout.pi L) (tpi_ne_zero hn) hint s ht
  refine ⟨P, ?_⟩
  have hmap : i ∘ tpi T = tpi (fun j => i ∘ T j) := by
    funext x
    simp [tpi]
  have hn' : ∀ j, (i ∘ T j) ≠ 0 := by
    intro j h
    apply hn j
    funext x
    apply i.injective
    simpa [Function.comp_def] using congrFun h x
  rw [hmap, arch_family T hn] at hp
  simp_rw [FlexPrice.real_tpi _ _ hn'] at hp
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum] at hp
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hp
  simpa only [Finset.sum_add_distrib, Finset.mul_sum] using hp

/-- The same with the price of the library's existence theorem, over an algebraic closure of `ℚ`. -/
theorem family_test_exists (i : K →+* AlgebraicClosure ℚ) :
    ∃ H : ColdPrice (AlgebraicClosure ℚ),
      ∀ (L : ∀ j, Layout Plane (X j)) (T : ∀ j, X j → K),
        (∀ j, T j ≠ 0) → (∀ j x, IsIntegral ℤ (T j x)) →
        ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
        ∃ P : ∀ v : s, H.Sample i t v,
          0 ≤ ∑ j, ((∑ v : s, v.val.place.weight *
            ((P v).price.real (L j) (i ∘ T j) - H.real (L j) (i ∘ T j))) +
              t * Price.arch (T j)) := by
  obtain ⟨H, hH⟩ := ColdPrice.exists_pf (AlgebraicClosure ℚ)
  exact ⟨H, fun L T hn hi s _ ht => family_test H hH i L T hn hi s ht⟩

end ProductTest

#print axioms ProductTest.arch_family
#print axioms ProductTest.family_test
#print axioms ProductTest.family_test_exists
