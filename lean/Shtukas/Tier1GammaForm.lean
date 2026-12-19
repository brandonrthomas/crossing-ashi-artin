module

public import Shtukas.Tier1GammaComparison

@[expose] public section

/-!
# The fixed gamma form is a quadratic form on steps

The gamma pairing of two profiles is the delay integral of their correlations,

`gammaPairing u v = gammaDelay (shiftCorr 1 u v) (conjCorr u v)`,

so that `gammaPairing u u = gammaE E u`. When `u` is a step profile the delay
integrand is integrable for every admissible `v`, and therefore the pairing is
additive in each argument (`gammaPairing_add_left`, `gammaPairing_add_right`); it is
homogeneous without any hypothesis. This gives a bilinear map on step profiles
against admissible profiles (`gammaStepForm`). Composing with a linear projection of
the admissible profiles onto the step profiles and symmetrizing gives a symmetric
bilinear form on all admissible profiles whose diagonal on steps is the fixed gamma
form (`exists_gamma_form`).

The restriction to steps is what gives integrability: for a general admissible profile
the delay integrand need not be integrable near delay zero, and additivity of the delay
integral is then not available.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.Concrete

open NumberField MeasureTheory Set Finset Filter Stage3i Classical
open Shtukas.Tier1.Correlation

/-- The step profiles as a subspace of the admissible profiles. -/
def stepProfiles (G : Type*) : Submodule ℝ (Adm G) where
  carrier := {u | IsStep u.1}
  zero_mem' := IsStep.zero
  add_mem' := fun ha hb => IsStep.add ha hb
  smul_mem' := fun c _ h => IsStep.smul c h

theorem mem_stepProfiles {G : Type*} {u : Adm G} : u ∈ stepProfiles G ↔ IsStep u.1 := Iff.rfl

section Delay

theorem delayIntegrand_add (f c f' c' : ℝ → ℝ) (x : ℝ) :
    delayIntegrand (f + f') (c + c') x = delayIntegrand f c x + delayIntegrand f' c' x := by
  simp only [delayIntegrand, Pi.add_apply]
  ring

theorem delayIntegrand_smul (a : ℝ) (f c : ℝ → ℝ) (x : ℝ) :
    delayIntegrand (a • f) (a • c) x = a * delayIntegrand f c x := by
  simp only [delayIntegrand, Pi.smul_apply, smul_eq_mul]
  ring

/-- The delay integral is additive on integrable delay integrands. -/
theorem gammaDelay_add {f c f' c' : ℝ → ℝ} (h : IntegrableOn (delayIntegrand f c) (Ioi 0))
    (h' : IntegrableOn (delayIntegrand f' c') (Ioi 0)) :
    gammaDelay (f + f') (c + c') = gammaDelay f c + gammaDelay f' c' := by
  simp only [gammaDelay_eq, delayIntegrand_add, Pi.add_apply]
  rw [integral_add h h']
  ring

theorem gammaDelay_smul (a : ℝ) (f c : ℝ → ℝ) :
    gammaDelay (a • f) (a • c) = a * gammaDelay f c := by
  simp only [gammaDelay_eq, delayIntegrand_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

end Delay

variable (E : Type) [Field E] [NumberField E]

section Correlations

variable (σ : G E) (a : ℝ) (u u' v v' : Profile E)

theorem shiftCorr_add_left :
    shiftCorr E σ (u + u') v = shiftCorr E σ u v + shiftCorr E σ u' v := by
  obtain ⟨M, lo, hi, hU⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hU'⟩ := exists_window u'.2
  obtain ⟨M'', lo'', hi'', hV⟩ := exists_window v.2
  funext x
  simp only [shiftCorr, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => (hU g).pair_add_left (hU' g) (hV (σ * g)) x

theorem shiftCorr_add_right :
    shiftCorr E σ u (v + v') = shiftCorr E σ u v + shiftCorr E σ u v' := by
  obtain ⟨M, lo, hi, hU⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hV⟩ := exists_window v.2
  obtain ⟨M'', lo'', hi'', hV'⟩ := exists_window v'.2
  funext x
  simp only [shiftCorr, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => (hU g).pair_add_right (hV (σ * g)) (hV' (σ * g)) x

theorem shiftCorr_smul_left : shiftCorr E σ (a • u) v = a • shiftCorr E σ u v := by
  funext x
  simp only [shiftCorr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => pair_smul_left a (u.1 g) (v.1 (σ * g)) x

theorem shiftCorr_smul_right : shiftCorr E σ u (a • v) = a • shiftCorr E σ u v := by
  funext x
  simp only [shiftCorr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => pair_smul_right a (u.1 g) (v.1 (σ * g)) x

theorem conjCorr_add_left : conjCorr E (u + u') v = conjCorr E u v + conjCorr E u' v := by
  funext x
  simp only [conjCorr, shiftCorr_add_left, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem conjCorr_add_right : conjCorr E u (v + v') = conjCorr E u v + conjCorr E u v' := by
  funext x
  simp only [conjCorr, shiftCorr_add_right, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem conjCorr_smul_left : conjCorr E (a • u) v = a • conjCorr E u v := by
  funext x
  simp only [conjCorr, shiftCorr_smul_left, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem conjCorr_smul_right : conjCorr E u (a • v) = a • conjCorr E u v := by
  funext x
  simp only [conjCorr, shiftCorr_smul_right, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

end Correlations

/-- The gamma pairing of two profiles: the delay integral of their correlations. -/
def gammaPairing (u v : Profile E) : ℝ := gammaDelay (shiftCorr E 1 u v) (conjCorr E u v)

/-- On the diagonal the gamma pairing is the fixed gamma form. -/
theorem gammaPairing_self (u : Profile E) : gammaPairing E u u = gammaE E u :=
  (gammaE_eq E u).symm

section Pairing

variable {E}

theorem gammaPairing_add_left {u u' : Profile E} (hu : IsStep u.1) (hu' : IsStep u'.1)
    (v : Profile E) :
    gammaPairing E (u + u') v = gammaPairing E u v + gammaPairing E u' v := by
  unfold gammaPairing
  rw [shiftCorr_add_left, conjCorr_add_left]
  exact gammaDelay_add (integrableOn_delay_shiftCorr E u v hu)
    (integrableOn_delay_shiftCorr E u' v hu')

theorem gammaPairing_add_right {u : Profile E} (hu : IsStep u.1) (v v' : Profile E) :
    gammaPairing E u (v + v') = gammaPairing E u v + gammaPairing E u v' := by
  unfold gammaPairing
  rw [shiftCorr_add_right, conjCorr_add_right]
  exact gammaDelay_add (integrableOn_delay_shiftCorr E u v hu)
    (integrableOn_delay_shiftCorr E u v' hu)

theorem gammaPairing_smul_left (a : ℝ) (u v : Profile E) :
    gammaPairing E (a • u) v = a * gammaPairing E u v := by
  unfold gammaPairing
  rw [shiftCorr_smul_left, conjCorr_smul_left]
  exact gammaDelay_smul a _ _

theorem gammaPairing_smul_right (a : ℝ) (u v : Profile E) :
    gammaPairing E u (a • v) = a * gammaPairing E u v := by
  unfold gammaPairing
  rw [shiftCorr_smul_right, conjCorr_smul_right]
  exact gammaDelay_smul a _ _

end Pairing

/-- The gamma pairing as a bilinear map on step profiles against admissible profiles. -/
def gammaStepForm : stepProfiles (G E) →ₗ[ℝ] Profile E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => gammaPairing E u.1 v)
    (fun u u' v => gammaPairing_add_left u.2 u'.2 v)
    (fun a u v => gammaPairing_smul_left a u.1 v)
    (fun u v v' => gammaPairing_add_right u.2 v v')
    (fun a u v => gammaPairing_smul_right a u.1 v)

theorem gammaStepForm_apply (u : stepProfiles (G E)) (v : Profile E) :
    gammaStepForm E u v = gammaPairing E u.1 v := rfl

/-- **The fixed gamma form is a quadratic form on steps**: there is a symmetric bilinear
form on the admissible profiles whose diagonal on step profiles is the fixed gamma
form. -/
theorem exists_gamma_form :
    ∃ arch : Profile E →ₗ[ℝ] Profile E →ₗ[ℝ] ℝ,
      (∀ u v, arch u v = arch v u) ∧ ∀ u : Profile E, IsStep u.1 → arch u u = gammaE E u := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (stepProfiles (G E))
  refine ⟨(1 / 2 : ℝ) • ((gammaStepForm E).comp ((stepProfiles (G E)).projectionOnto q hq) +
    ((gammaStepForm E).comp ((stepProfiles (G E)).projectionOnto q hq)).flip),
    fun u v => ?_, fun u hu => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, add_comm]
  · have hπ : (stepProfiles (G E)).projectionOnto q hq u = ⟨u, hu⟩ :=
      Submodule.projectionOnto_apply_left hq ⟨u, hu⟩
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
      LinearMap.comp_apply, hπ, gammaStepForm_apply, gammaPairing_self, smul_eq_mul]
    ring

end Shtukas.Tier1.Concrete
