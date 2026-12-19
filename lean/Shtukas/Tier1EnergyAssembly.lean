module

public import Shtukas.Stage3fScalarBlockPresentation

@[expose] public section

/-!
# The margin of the scalar comparison for a quadratic energy

This file is the algebraic part of the passage from positivity of an energy to
`Stage3f.ScalarComparison`. It is stated for an abstract real vector space `V` with a
subspace `step`, functionals `width`, `mass`, `contact`, `gam`, `sq` on `V`, and the
energy

`energy v = gam v + δ / 2 * sq v + width v * mass v / e - contact v`.

The `margin` of a comparison is its right side minus its left side, so the comparison
holds exactly when the margin is nonnegative (`scalarComparison_iff_margin`).

Let the leaves `d i a` have shares `c a` of sum one, let `p i = ∑ a, d i a` be the
packets, and price a packet by `∑ a, energy (d i a) / c a`. If on `step` the energy is
the diagonal of a bilinear form, the leaves lie in `step`, and the outputs and the
packets have the same total of `sq`, then (`margin_eq`)

`margin = ∑ h, energy (out h) + ∑ i, ∑ a, c a * energy (d i a / c a - p i)
            + (∑ i, gam (p i) - ∑ h, gam (out h)) + normBill`.

No positivity is used for this identity. Its second term comes from the dispersion
identity for a quadratic form (`leaf_dispersion`). Consequently the comparison holds
when the energy is nonnegative on `step`, the gamma terms of the outputs are at most
those of the packets, and the norm bill is nonnegative (`scalarComparison_of_energy`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.EnergyAssembly

open Finset Stage3f

variable {V : Type}

section Margin

variable {I H : Type} [Fintype I] [Fintype H]

/-- The energy attached to a gamma term, a squared mass, a baseline and a contact. -/
def energy (e δ : ℝ) (width mass contact gam sq : V → ℝ) (v : V) : ℝ :=
  gam v + δ / 2 * sq v + width v * mass v / e - contact v

/-- The right side minus the left side of the scalar comparison. -/
def margin (e : ℝ) (width mass contact : V → ℝ) (packet : I → V) (output : H → V)
    (leaves : I → ℝ) (normBill : ℝ) : ℝ :=
  (∑ h, width (output h) * mass (output h) / e) +
    (∑ i, (contact (packet i) - width (packet i) * mass (packet i) / e + leaves i)) +
    normBill - ∑ h, contact (output h)

theorem scalarComparison_iff_margin (e : ℝ) (width mass contact : V → ℝ) (packet : I → V)
    (output : H → V) (leaves : I → ℝ) (normBill : ℝ) :
    ScalarComparison e width mass contact packet output leaves normBill ↔
      0 ≤ margin e width mass contact packet output leaves normBill := by
  unfold ScalarComparison margin
  constructor <;> intro h <;> linarith

/-- The margin in terms of the energy, for arbitrary packets, outputs and leaf prices. -/
theorem margin_eq_energy (e δ : ℝ) (width mass contact gam sq : V → ℝ) (packet : I → V)
    (output : H → V) (leaves : I → ℝ) (normBill : ℝ) :
    margin e width mass contact packet output leaves normBill =
      (∑ h, energy e δ width mass contact gam sq (output h)) +
        (∑ i, (leaves i - energy e δ width mass contact gam sq (packet i))) +
        ((∑ i, gam (packet i)) - ∑ h, gam (output h)) +
        δ / 2 * ((∑ i, sq (packet i)) - ∑ h, sq (output h)) + normBill := by
  simp only [margin, energy, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

end Margin

variable [AddCommGroup V] [Module ℝ V]

/-- Dispersion of leaves priced by a quadratic form: with shares of sum one, the leaf
charge exceeds the charge of the packet by a combination of values of the form with
the shares as coefficients. -/
theorem leaf_dispersion (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {Z : ℕ} (c : Fin Z → ℝ) (d : Fin Z → V)
    (hc : ∀ a, c a ≠ 0) (hs : ∑ a, c a = 1) :
    ∑ a, W (d a) (d a) / c a - W (∑ a, d a) (∑ a, d a) =
      ∑ a, c a * W ((c a)⁻¹ • d a - ∑ a, d a) ((c a)⁻¹ • d a - ∑ a, d a) :=
  Stage3b.dispersion_variance univ W d c (∑ a, d a) (fun a _ => hc a) hs rfl

section Assembly

variable {I H : Type} [Fintype I] [Fintype H] {Z : ℕ}
  (step : Submodule ℝ V) (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e δ : ℝ) (width mass contact gam sq : V → ℝ)

/-- **Margin identity.** For leaves priced by an energy that is quadratic on `step`,
the margin is the energy of the outputs, plus the dispersion of the leaves, plus the
difference of the gamma terms, plus the norm bill. -/
theorem margin_eq
    (hW : ∀ v ∈ step, W v v = energy e δ width mass contact gam sq v)
    (c : Fin Z → ℝ) (hc : ∀ a, c a ≠ 0) (hs : ∑ a, c a = 1)
    (d : I → Fin Z → V) (hd : ∀ i a, d i a ∈ step) (out : H → V)
    (hsq : ∑ h, sq (out h) = ∑ i, sq (∑ a, d i a)) (normBill : ℝ) :
    margin e width mass contact (fun i => ∑ a, d i a) out
        (fun i => ∑ a, energy e δ width mass contact gam sq (d i a) / c a) normBill =
      (∑ h, energy e δ width mass contact gam sq (out h)) +
        (∑ i, ∑ a, c a * energy e δ width mass contact gam sq ((c a)⁻¹ • d i a - ∑ a, d i a)) +
        ((∑ i, gam (∑ a, d i a)) - ∑ h, gam (out h)) + normBill := by
  have hleaf : ∀ i, (∑ a, energy e δ width mass contact gam sq (d i a) / c a) -
      energy e δ width mass contact gam sq (∑ a, d i a) =
      ∑ a, c a * energy e δ width mass contact gam sq ((c a)⁻¹ • d i a - ∑ a, d i a) := by
    intro i
    have hp : (∑ a, d i a) ∈ step := Submodule.sum_mem _ fun a _ => hd i a
    have h1 : ∑ a, energy e δ width mass contact gam sq (d i a) / c a =
        ∑ a, W (d i a) (d i a) / c a :=
      sum_congr rfl fun a _ => by rw [hW _ (hd i a)]
    have h2 : ∑ a, c a * W ((c a)⁻¹ • d i a - ∑ a, d i a) ((c a)⁻¹ • d i a - ∑ a, d i a) =
        ∑ a, c a * energy e δ width mass contact gam sq ((c a)⁻¹ • d i a - ∑ a, d i a) :=
      sum_congr rfl fun a _ => by
        rw [hW _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hd i a)) hp)]
    rw [h1, ← hW _ hp, leaf_dispersion W c (d i) hc hs, h2]
  rw [margin_eq_energy e δ width mass contact gam sq, sum_congr rfl fun i _ => hleaf i, hsq,
    sub_self, mul_zero, add_zero]

/-- **Assembly.** A nonnegative quadratic energy on `step`, equality of the squared
masses, the gamma comparison and a nonnegative norm bill give the scalar comparison. -/
theorem scalarComparison_of_energy
    (hW : ∀ v ∈ step, W v v = energy e δ width mass contact gam sq v)
    (hpos : ∀ v ∈ step, 0 ≤ energy e δ width mass contact gam sq v)
    (c : Fin Z → ℝ) (hc : ∀ a, 0 < c a) (hs : ∑ a, c a = 1)
    (d : I → Fin Z → V) (hd : ∀ i a, d i a ∈ step)
    (out : H → V) (ho : ∀ h, out h ∈ step)
    (hsq : ∑ h, sq (out h) = ∑ i, sq (∑ a, d i a))
    (hgam : ∑ h, gam (out h) ≤ ∑ i, gam (∑ a, d i a))
    {normBill : ℝ} (hn : 0 ≤ normBill) :
    ScalarComparison e width mass contact (fun i => ∑ a, d i a) out
      (fun i => ∑ a, energy e δ width mass contact gam sq (d i a) / c a) normBill := by
  rw [scalarComparison_iff_margin,
    margin_eq step W e δ width mass contact gam sq hW c (fun a => (hc a).ne') hs d hd out hsq]
  have h1 : 0 ≤ ∑ h, energy e δ width mass contact gam sq (out h) :=
    sum_nonneg fun h _ => hpos _ (ho h)
  have h2 : 0 ≤ ∑ i, ∑ a,
      c a * energy e δ width mass contact gam sq ((c a)⁻¹ • d i a - ∑ a, d i a) :=
    sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (hc a).le
      (hpos _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hd i a))
        (Submodule.sum_mem _ fun a _ => hd i a)))
  linarith

end Assembly

end Shtukas.Tier1.EnergyAssembly
