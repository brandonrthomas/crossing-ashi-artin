module

public import Shtukas.Tier1ShellInterface

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Character identities for a nontrivial irreducible representation

For a nontrivial irreducible complex representation `σ` of a finite group with character `χ`:
`∑_g χ(g) = 0`, and by Schur's lemma
`∑_τ conj χ(τ) χ(h τ) = κ χ(h)` with `κ = (∑_τ |χ(τ)|²) / dim > 0`.
-/

noncomputable section

namespace Shtukas.Stage3h

open Finset

section Characters

variable {G : Type} [Group G] [Fintype G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (σ : Representation ℂ G V)

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem character_conj (g h : G) : σ.character (h * g * h⁻¹) = σ.character g := by
  rw [Representation.char_mul_comm, inv_mul_cancel_left]

omit [Fintype G] in
theorem character_one : σ.character 1 = Module.finrank ℂ V := by
  simp [Representation.character]

omit [Fintype G] in
theorem finrank_ne_zero_of_nontrivial (hnt : ∃ g, σ g ≠ 1) : Module.finrank ℂ V ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := hnt
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  exact hg (Subsingleton.elim _ _)

omit [FiniteDimensional ℂ V] in
/-- **Orthogonality to the trivial character.** -/
theorem sum_character_eq_zero (hirr : σ.IsIrreducible) (hnt : ∃ g, σ g ≠ 1) :
    ∑ g, σ.character g = 0 := by
  have hP : ∀ v, (∑ g, σ g) v ∈ σ.invariants := by
    intro v
    rw [Representation.mem_invariants]
    intro h
    simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]
    have : ∀ g, σ h (σ g v) = σ (h * g) v := fun g => by rw [map_mul]; rfl
    simp only [this]
    exact Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun _ => rfl
  have h0 : (∑ g, σ g) = 0 := by
    ext v
    have := hP v
    rw [Shtukas.Stage3g.invariants_eq_bot_of_isIrreducible hirr hnt,
      Submodule.mem_bot] at this
    simpa using this
  have : ∑ g, σ.character g = LinearMap.trace ℂ V (∑ g, σ g) := by
    simp [Representation.character, map_sum]
  rw [this, h0, map_zero]

/-- The Schur constant `κ = (∑_τ |χ(τ)|²)/dim`. -/
def schurConst : ℝ := (∑ τ, Complex.normSq (σ.character τ)) / Module.finrank ℂ V

theorem schurConst_pos (hnt : ∃ g, σ g ≠ 1) : 0 < schurConst σ := by
  have hd := finrank_ne_zero_of_nontrivial σ hnt
  have hdpos : (0 : ℝ) < Module.finrank ℂ V := by exact_mod_cast Nat.pos_of_ne_zero hd
  refine div_pos ?_ hdpos
  calc (0 : ℝ) < Complex.normSq (σ.character 1) := by
        rw [character_one, Complex.normSq_natCast]; positivity
    _ ≤ ∑ τ, Complex.normSq (σ.character τ) :=
        single_le_sum (f := fun τ => Complex.normSq (σ.character τ))
          (fun τ _ => Complex.normSq_nonneg _) (mem_univ 1)

/-- **Schur's lemma for the twisted character sum.** -/
theorem sum_conj_character_mul (hirr : σ.IsIrreducible) (hnt : ∃ g, σ g ≠ 1) (h : G) :
    ∑ τ, starRingEnd ℂ (σ.character τ) * σ.character (h * τ) =
      (schurConst σ : ℂ) * σ.character h := by
  have := hirr
  let P : V →ₗ[ℂ] V := ∑ τ, starRingEnd ℂ (σ.character τ) • σ τ
  have hcomm : ∀ g, P ∘ₗ σ g = σ g ∘ₗ P := by
    intro g
    ext v
    simp only [P, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul]
    have e1 : ∀ τ, σ τ (σ g v) = σ (τ * g) v := fun τ => by rw [map_mul]; rfl
    have e2 : ∀ τ, σ g (σ τ v) = σ (g * τ) v := fun τ => by rw [map_mul]; rfl
    simp only [e1, e2]
    refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ (fun τ => ?_)
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
    rw [character_conj]
    congr 2
    group
  let Pi : σ.IntertwiningMap σ := ⟨P, hcomm⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := σ)).2 Pi
  have hPc : P = c • LinearMap.id := by
    have h1 : (c • (1 : σ.IntertwiningMap σ)).toLinearMap = P := by
      have := congrArg Representation.IntertwiningMap.toLinearMap hc
      rwa [Representation.IntertwiningMap.algebraMap_apply] at this
    rw [← h1]; ext v; rfl
  have htr : LinearMap.trace ℂ V P = ∑ τ, (Complex.normSq (σ.character τ) : ℂ) := by
    simp only [P, map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun τ _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have htr' : LinearMap.trace ℂ V P = c * Module.finrank ℂ V := by
    rw [hPc, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hd := finrank_ne_zero_of_nontrivial σ hnt
  have hc' : c = (schurConst σ : ℂ) := by
    unfold schurConst
    push_cast
    rw [← htr, htr']
    field_simp
  have hh : LinearMap.trace ℂ V (σ h ∘ₗ P) =
      ∑ τ, starRingEnd ℂ (σ.character τ) * σ.character (h * τ) := by
    have : σ h ∘ₗ P = ∑ τ, starRingEnd ℂ (σ.character τ) • σ (h * τ) := by
      ext v
      simp only [P, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul]
      refine sum_congr rfl fun τ _ => ?_
      rw [map_mul]; rfl
    rw [this]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [← hh, hPc, LinearMap.comp_smul, map_smul, LinearMap.comp_id, smul_eq_mul, hc']
  rfl

end Characters

end Shtukas.Stage3h
