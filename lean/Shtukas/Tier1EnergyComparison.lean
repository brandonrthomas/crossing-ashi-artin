module

public import Shtukas.Tier1SlotOverlap
public import Shtukas.Tier1EnergyAssembly
public import Shtukas.Tier1GammaForm
public import Shtukas.Tier1ContactForm

@[expose] public section

/-!
# Positivity of the fixed energy on steps implies the comparison

For a number field `E` the fixed energy of a profile is

`energyE E u = gammaE E u + deltaE E / 2 * sqForm u u + width u * mass u / absDeg E
  - finiteE E u`.

The main result is `SC_of_energyE_nonneg`: if the fixed energy is nonnegative on step
profiles, then the comparison `SC E` holds. There is no other hypothesis.

The proof needs the energy to be a quadratic form on steps. In the general statement
`SC_of_quadratic_energy_nonneg` this is a hypothesis: a bilinear form whose diagonal on
steps is the energy. Such a form exists (`exists_energy_form`): the gamma form is a
quadratic form on steps (`exists_gamma_form`) and the finite contacts are a quadratic
form on all admissible profiles (`contactForm_self`). The form can also be assembled
from the two forms of `Rules` (`SC_of_energy_nonneg`, `SC_of_rules`).

For the data of `SC` the right side minus the left side of the comparison is exactly
(`comparison_margin_eq`)

`∑ h, energyE (out h) + ∑ i, ∑ a, c a * energyE (d i a / c a - p i)
   + (∑ i, gammaE (p i) - ∑ h, gammaE (out h)) + normBill`,

where `p i = ∑ a, d i a`. This identity uses no positivity. The third term is
nonnegative (`sum_gammaE_out_le`) and so is the norm bill
(`PivotOverlap.normBill_nonneg`); positivity of the energy is applied to the outputs
and to the differences `d i a / c a - p i`, which are steps.

The proof combines

* pivot overlap at pairs of slots (`PivotOverlap.slot_overlap`,
  `PivotOverlap.slot_overlap_self`), which uses only the slot certificates and the
  packet rows;
* its integrated forms: equality of the squared masses (`sum_sqForm_eq`) and the
  comparison of the gamma terms (`sum_gammaE_le`);
* the algebraic assembly (`EnergyAssembly.margin_eq`,
  `EnergyAssembly.scalarComparison_of_energy`).

The unit level determinants and the unit pivots of the certificates in `SC` are not
used, and neither is symmetry of the two forms of `Rules`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.Concrete

open NumberField MeasureTheory Set Finset Filter Stage3i Classical
open Shtukas.Tier1.PivotOverlap Shtukas.Tier1.EnergyAssembly

variable (E : Type) [Field E] [NumberField E]

/-- The fixed energy: gamma term, discriminant term and baseline, minus the finite
contacts. -/
def energyE (u : Profile E) : ℝ :=
  gammaE E u + deltaE E / 2 * sqForm u u + width u * mass u / absDeg E - finiteE E u

/-- The fixed energy is the energy of the abstract assembly for the fixed forms. -/
theorem energyE_eq (u : Profile E) :
    energyE E u = energy (absDeg E) (deltaE E) (fun v => width v) (fun v => mass v)
      (fun v => finiteE E v) (fun v => gammaE E v) (fun v => sqForm v v) u := rfl

/-- **The fixed energy is a quadratic form on steps**: it is the diagonal, on step
profiles, of a bilinear form on the admissible profiles. The gamma term is given by
`exists_gamma_form` and the finite contacts by `contactForm`; the other two terms are
bilinear as they stand. -/
theorem exists_energy_form :
    ∃ W : Profile E →ₗ[ℝ] Profile E →ₗ[ℝ] ℝ,
      ∀ u : Profile E, IsStep u.1 → W u u = energyE E u := by
  obtain ⟨arch, -, harch⟩ := exists_gamma_form E
  refine ⟨Stage3b.ashiEnergy arch ((deltaE E / 2) • sqForm) (contactForm E) width mass
    (absDeg E), fun u hu => ?_⟩
  simp only [Stage3b.ashiEnergy, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul,
    harch u hu, contactForm_self, energyE]

section Margin

variable {E}
variable {I : Type} [Fintype I] {m Z : ℕ} {c : Fin Z → ℝ} {d : I → Fin Z → Adm (E ≃ₐ[ℚ] E)}
  {rows : I → ℕ → ℚ} {out : Fin m → Adm (E ≃ₐ[ℚ] E)}

/-- The outputs and the packets have the same total squared mass. -/
theorem sum_sqForm_out_eq (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (hp : SlotPresented d rows out) :
    ∑ h, sqForm (out h) (out h) = ∑ i, sqForm (∑ a, d i a) (∑ a, d i a) :=
  (sum_sqForm_eq E _ _ fun g t => slot_overlap_self hb hp g t).symm

/-- The gamma terms of the outputs are at most those of the packets. -/
theorem sum_gammaE_out_le (hd : ∀ i a, IsStep (d i a).1)
    (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (ht : ∀ i, rows i ∈ Stage3f.through ℚ m) (ho : ∀ h, IsStep (out h).1)
    (hp : SlotPresented d rows out) :
    ∑ h, gammaE E (out h) ≤ ∑ i, gammaE E (∑ a, d i a) :=
  sum_gammaE_le E _ _
    (fun i => by
      rw [Submodule.coe_sum]
      exact IsStep.sum _ fun a _ => hd i a)
    ho (fun g s g' t => slot_overlap hb ht hp g s g' t) (fun g t => slot_overlap_self hb hp g t)

/-- **The margin of the comparison.** For indicator step leaves and outputs presented
by slot certificates, the right side minus the left side of the comparison is the
energy of the outputs, plus the dispersion of the leaves, plus the difference of the
gamma terms, plus the norm bill. No positivity is used. -/
theorem comparison_margin_eq (hc : ∀ a, c a ≠ 0) (hs : ∑ a, c a = 1)
    (hd : ∀ i a, IsStep (d i a).1) (hb : ∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1)
    (hp : SlotPresented d rows out) (normBill : ℝ) :
    margin (absDeg E) (fun v => width v) (fun v => mass v) (fun v => finiteE E v)
        (fun i => ∑ a, d i a) out (fun i => ∑ a, energyE E (d i a) / c a) normBill =
      (∑ h, energyE E (out h)) +
        (∑ i, ∑ a, c a * energyE E ((c a)⁻¹ • d i a - ∑ a, d i a)) +
        ((∑ i, gammaE E (∑ a, d i a)) - ∑ h, gammaE E (out h)) + normBill := by
  obtain ⟨W, hW⟩ := exists_energy_form E
  exact margin_eq (stepProfiles (G E)) W (absDeg E) (deltaE E) (fun v => width v)
    (fun v => mass v) (fun v => finiteE E v) (fun v => gammaE E v) (fun v => sqForm v v)
    (fun v hv => hW v hv) c hc hs d hd out (sum_sqForm_out_eq hb hp) normBill

end Margin

/-- **Positivity implies the comparison.** If on step profiles the fixed energy is the
diagonal of a bilinear form and is nonnegative, then the comparison `SC E` holds. -/
theorem SC_of_quadratic_energy_nonneg
    (W : Profile E →ₗ[ℝ] Profile E →ₗ[ℝ] ℝ)
    (hW : ∀ u : Profile E, IsStep u.1 → W u u = energyE E u)
    (hpos : ∀ u : Profile E, IsStep u.1 → 0 ≤ energyE E u) : SC E := by
  intro I _ _ m Z c d rows out hI hm hc hs hd hb ht hz ho hp
  have hpres : SlotPresented d rows out := fun g t => by
    obtain ⟨row, lead, T, -, -, hl, hout⟩ := hp g t
    exact ⟨row, lead, T, hl, hout⟩
  have hc0 : ∀ a, 0 < c a := fun a => by
    obtain ⟨k, -, hk⟩ := hc a
    rw [hk]
    positivity
  exact scalarComparison_of_energy (stepProfiles (G E)) W (absDeg E) (deltaE E)
    (fun v => width v) (fun v => mass v) (fun v => finiteE E v) (fun v => gammaE E v)
    (fun v => sqForm v v) (fun v hv => hW v hv) (fun v hv => hpos v hv) c hc0 hs d hd out ho
    (sum_sqForm_out_eq hb hpres) (sum_gammaE_out_le hd hb ht ho hpres)
    (normBill_nonneg hI hb ht hz hpres)

/-- **Positivity of the fixed energy on steps implies the comparison.** -/
theorem SC_of_energyE_nonneg
    (hpos : ∀ u : Profile E, IsStep u.1 → 0 ≤ energyE E u) : SC E := by
  obtain ⟨W, hW⟩ := exists_energy_form E
  exact SC_of_quadratic_energy_nonneg E W hW hpos

/-- **Positivity implies the comparison**, with the quadratic structure given by an
archimedean form and a contact form that realize the fixed forms on steps, as in
`Rules`. Symmetry of the two forms is not needed. -/
theorem SC_of_energy_nonneg
    (arch contact : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ)
    (infinite_eq : ∀ u : Profile E, IsStep u.1 → arch u u = gammaE E u)
    (finite_eq : ∀ u : Profile E, IsStep u.1 → contact u u = finiteE E u)
    (hpos : ∀ u : Profile E, IsStep u.1 → 0 ≤ energyE E u) : SC E :=
  SC_of_quadratic_energy_nonneg E
    (Stage3b.ashiEnergy arch ((deltaE E / 2) • sqForm) contact width mass (absDeg E))
    (fun u hu => by
      simp only [Stage3b.ashiEnergy, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul,
        infinite_eq u hu, finite_eq u hu, energyE])
    hpos

variable {E}

/-- **Positivity implies the comparison**, from the local rules. -/
theorem SC_of_rules {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] [IsGalois ℚ E]
    [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} (R : Rules E L K)
    (hpos : ∀ u : Profile E, IsStep u.1 → 0 ≤ energyE E u) : SC E :=
  SC_of_energy_nonneg E R.arch R.contact R.infinite_eq R.finite_eq hpos

/-! ### Consequences through the existing chain

The two statements below only compose `SC_of_energyE_nonneg` with `Tier1Concrete`. -/

/-- The Riemann hypothesis from the local rules, positivity of the fixed energy on
steps and the explicit formula: `riemannHypothesis` with its comparison hypothesis
discharged by `SC_of_energyE_nonneg`. -/
theorem riemannHypothesis_of_energy_nonneg [IsGalois ℚ E] {K : ℕ} (R : Rules E ℚ K)
    (hpos : ∀ u : Profile E, IsStep u.1 → 0 ≤ energyE E u) (hc : FullCarry) :
    RiemannHypothesis :=
  riemannHypothesis R (SC_of_energyE_nonneg E hpos) hc

/-- `FixedAll` from positivity of the fixed energy on steps: over every Galois number
field there is a Galois field with the local rules whose fixed energy is nonnegative
on steps. -/
theorem fixedAll_of_energy_nonneg
    (h : ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
        (_ : Algebra M F) (_ : IsScalarTower ℚ M F) (K : ℕ),
        (∀ u : Profile F, IsStep u.1 → 0 ≤ energyE F u) ∧ Nonempty (Rules F M K)) :
    FixedAll := by
  intro M _ _ _
  obtain ⟨F, _, _, _, _, _, K, hpos, ⟨R⟩⟩ := h M
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, K,
    SC_of_energyE_nonneg F hpos, ⟨R⟩⟩

end Shtukas.Tier1.Concrete
