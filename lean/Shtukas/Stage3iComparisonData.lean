module

public import Shtukas.Stage3iStepProfiles

@[expose] public section

/-!
# The scalar filtered-jet comparison and the rational carry input (Sections 4.1–4.2, 5)

For a totally imaginary Galois overfield `E/ℚ` of `L` with `e = [E:ℚ]` and `s = [E:L]` (the
fibres of the restriction `Gal(E/ℚ) → Gal(L/ℚ)`), `ScalarFilteredJetComparison L E K archReal`
records

* the archimedean form `A_Γ`, the weighted contact volume `C`, the normalized discriminant
  `δ_E`, and hence the energy `W = A_Γ + (δ_E/2) r(·²) + b r/e - C` as a bilinear form;
* the rank-one, zero-flag, unit-pivot, unit-determinant specialization (SC) of the filtered-jet
  volume comparison (ASHI Theorem 8.4): for every nonempty finite integral packet matrix and
  indicator step leaves with common dyadic shares `2^{-λ}`, `λ ≥ 1`, certified at every slot by
  `Stage3f.ScalarSlot`, `Stage3f.UnitLevels` and pivots `±1`, with step outputs (the choices
  are stepwise constant), `Stage3f.ScalarComparison` holds with leaf energies `∑_a W(d_a)/c_a`
  and the Euclidean norm bill `∑_{r(p_i)>0} r(p_i) log(√k ‖L_i‖)`;
* the local rules on step profiles: the Frobenius contact bound `C(q) ≥ s 𝒫(F)` for lifted
  nonnegative profiles, the gamma self term of one interval, the kernel domination of the
  archimedean pair terms, the archimedean Galois lift `A_Γ(D̂) = e A_real(D)`, and the local
  contact rule `C_v(D̂) = e C_p^0(D) + (e/2) δ_v r_ℚ(D²)` with `∑_{v|p} n_v = 1`,
  `∑ n_v δ_v = δ_E`.

Every field constrains the forms on step profiles only, so the forms on the ambient space `Adm`
are an arbitrary extension of forms on step profiles.

`CarryZeroInput archReal` is the zero-bucket sampling input of Section 5 for the rational
energy `W_ℚ(D_X)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter Topology
open Shtukas.Tier1

noncomputable section

/-- Euclidean norm of a rational row on its first `m` columns. -/
def rowNorm (m : ℕ) (row : ℕ → ℚ) : ℝ := Real.sqrt (∑ k ∈ range m, ((row k : ℚ) : ℝ) ^ 2)

/-- The order of a packet at a slot: the number of its marked leaves there. -/
def slotOrder {I G : Type*} {Z : ℕ} (d : I → Fin Z → Adm G) (i : I) (g : G) (t : ℝ) : ℕ :=
  (univ.filter fun a => (d i a).1 g t = 1).card

/-- The archimedean pair kernel against `dx/x dy/y` in log-frequency. -/
def archKernel (same : Prop) [Decidable same] (s t : ℝ) : ℝ :=
  (if same then 1 / (2 * |Real.exp s - Real.exp t|) else 0) + 1 / (2 * (Real.exp s + Real.exp t))

variable (L E : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E]

/-- Restriction of automorphisms from `E` to `L`. -/
abbrev resHom : (E ≃ₐ[ℚ] E) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L

/-- `s = [E:L]`, the common size of the fibres of the restriction. -/
def relDeg : ℕ := Nat.card (resHom L E).ker

/-- `e = [E:ℚ]`. -/
def absDeg : ℝ := (Fintype.card (E ≃ₐ[ℚ] E) : ℝ)

open Classical in
/-- **The scalar filtered-jet comparison for `E/ℚ` over `L`** (see the module docstring). -/
structure ScalarFilteredJetComparison (K : ℕ) (archReal : (ℝ → ℝ) → ℝ) where
  /-- `E` is totally imaginary: every archimedean place is complex, so `A_Γ` is the Galois lift
  of the complex gamma factor (`arch_interval`, `arch_carry`). -/
  totally_imaginary : NumberField.IsTotallyComplex E
  arch : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ
  contact : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ
  delta : ℝ
  arch_symm : ∀ u v, arch u v = arch v u
  contact_symm : ∀ u v, contact u v = contact v u
  /-- ASHI Theorem 8.4, rank-one scalar blocks with unit pivots and unit level determinants. -/
  compare : ∀ (I : Type) [Fintype I] [DecidableEq I] (m Z : ℕ) (c : Fin Z → ℝ)
      (d : I → Fin Z → Adm (E ≃ₐ[ℚ] E)) (rows : I → ℕ → ℚ) (out : Fin m → Adm (E ≃ₐ[ℚ] E)),
      Nonempty I → 0 < m →
      (∀ a, ∃ k : ℕ, 1 ≤ k ∧ c a = (1 / 2 : ℝ) ^ k) → ∑ a, c a = 1 →
      (∀ i a, IsStep (d i a).1) →
      (∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1) →
      (∀ i, rows i ∈ Stage3f.through ℚ m) →
      (∀ i k, ∃ z : ℤ, rows i k = z) →
      (∀ h, IsStep (out h).1) →
      (∀ g t, ∃ (row : I → ℕ → ℚ) (lead : I → ℕ),
        Stage3f.ScalarSlot rows (fun i => slotOrder d i g t) row lead ∧
        Stage3f.UnitLevels rows row (fun i => slotOrder d i g t) ∧
        (∀ i, 0 < slotOrder d i g t → row i (lead i) ^ 2 = 1) ∧
        (∀ i, lead i < m) ∧
        ∀ h : Fin m, (out h).1 g t =
          (Stage3f.blockOrder (fun i => slotOrder d i g t) lead h : ℝ)) →
      Stage3f.ScalarComparison (absDeg E) (fun v => width v) (fun v => mass v)
        (fun v => contact v v) (fun i => ∑ a, d i a) out
        (fun i => ∑ a, (arch (d i a) (d i a) + delta / 2 * sqForm (d i a) (d i a) +
          width (d i a) * mass (d i a) / absDeg E - contact (d i a) (d i a)) / c a)
        (∑ i, if 0 < mass (∑ a, d i a) then
          mass (∑ a, d i a) * Real.log (Real.sqrt (Fintype.card I) * rowNorm m (rows i)) else 0)
  /-- Frobenius contacts of a lifted nonnegative profile (`C(q) ≥ s 𝒫(F)`). -/
  contact_frobenius : ∀ (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) (hf : IsAdm (liftProf (resHom L E) f)),
      IsAdm f → IsStep f → (∀ σ t, 0 ≤ f σ t) →
      (relDeg L E : ℝ) * primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K
          (fun σ t => Real.exp (-(t / 2)) * f σ t) ≤
        contact ⟨liftProf (resHom L E) f, hf⟩ ⟨liftProf (resHom L E) f, hf⟩
  /-- Gamma self term of one marked interval `[A, Ae^β)`, `A = e^{t₀}`. -/
  arch_interval : ∀ (g : E ≃ₐ[ℚ] E) (t₀ β : ℝ), 0 < β → β ≤ 1 / 8 →
      2 * arch ⟨intervalProf g t₀ β, intervalProf_mem g t₀ β⟩
          ⟨intervalProf g t₀ β, intervalProf_mem g t₀ β⟩ =
        Real.exp (-t₀) * (-(Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) *
          (1 - Real.exp (-β)) + β * Real.exp (-β) -
            (1 - Real.exp (-β)) * Real.log (1 - Real.exp (-β)))
  /-- Negative pair kernels: `1/(2|x-y|)` on one label and `1/(2(x+y))` across labels. -/
  arch_cross : ∀ u v : Adm (E ≃ₐ[ℚ] E), IsStep u.1 → IsStep v.1 →
      (∀ g t, 0 ≤ u.1 g t) → (∀ g t, 0 ≤ v.1 g t) →
      (∀ g t, u.1 g t * v.1 g t = 0) →
      ENNReal.ofReal |arch u v| ≤ ∑ g, ∑ g', ∫⁻ s, ∫⁻ t,
        ENNReal.ofReal (u.1 g s * v.1 g' t * archKernel (g = g') s t)
  /-- Galois lift of the gamma form on a common carry. -/
  arch_carry : ∀ A β X : ℝ, 0 < A → 0 < β → ∀ hD : IsAdm (carryProf (G := E ≃ₐ[ℚ] E) A β X),
      arch ⟨_, hD⟩ ⟨_, hD⟩ = absDeg E * archReal (carryQ A β X)
  /-- Local contact rule on a common carry, grouped by rational primes. -/
  contact_carry : ∀ A β X : ℝ, 0 < A → 0 < β → ∀ hD : IsAdm (carryProf (G := E ≃ₐ[ℚ] E) A β X),
      ∃ (Pl : Type) (primes : Finset ℕ) (places : ℕ → Finset Pl) (n δv : Pl → ℝ)
        (localCost : ℕ → Pl → ℝ),
        (∀ p ∈ primes, ∑ v ∈ places p, n v = 1) ∧
        delta = ∑ p ∈ primes, ∑ v ∈ places p, n v * δv v ∧
        (∀ p ∈ primes, ∀ v ∈ places p, localCost p v =
          absDeg E * primeContactQ (carryQ A β X) p +
            absDeg E * δv v * ratMass (fun t => carryQ A β X t * carryQ A β X t) / 2) ∧
        ∑ p ∈ primes, primeContactQ (carryQ A β X) p = ratContact (carryQ A β X) ∧
        contact ⟨_, hD⟩ ⟨_, hD⟩ = ∑ p ∈ primes, ∑ v ∈ places p, n v * localCost p v

/-- **Rational carry input** (Section 5): zero buckets sampled from zero counts, and the
grouped explicit formula for the rational energy of the carry. -/
def CarryZeroInput (archReal : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ A β : ℝ, 0 < A → 0 < β → β ≤ 1 / 8 →
    ∃ (r : ℕ → Finset ℕ) (z w : ℕ → ℕ → ℂ) (C : ℝ),
      (∀ k : ℕ, Stage3e.Sample (Stage3e.slopeU A β) (Stage3e.slopeV A β) (C * (k + 1)) k (r k)
        (z k)) ∧
      (∀ k : ℕ, Stage3e.Sample (Stage3e.slopeU A β) (Stage3e.slopeV A β) (C * (k + 1)) k (r k)
        (w k)) ∧
      (∀ k, ∀ i ∈ r k, (z k i).re + (w k i).re = 1) ∧
      ∀ᶠ X in atTop, ratEnergy archReal (carryQ A β X) =
        (∑' k, Stage3e.bucket (Stage3e.slopeU A β) (Stage3e.slopeV A β) X (r k) (z k)
          (w k)).re / 2

variable {L E}

/-- The unshifted rational carry limit `W_ℚ(D_X) → 0`. -/
theorem ratEnergy_tendsto_zero {archReal : (ℝ → ℝ) → ℝ} (hcar : CarryZeroInput archReal)
    {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβ' : β ≤ 1 / 8) :
    Tendsto (fun X => ratEnergy archReal (carryQ A β X)) atTop (𝓝 0) := by
  obtain ⟨r, z, w, C, hz, hw, he, hf⟩ := hcar A β hA hβ hβ'
  have hu : 0 < Stage3e.slopeU A β := div_pos (Real.exp_pos _) hA
  exact Stage3e.carry_self_energy_tendsto_zero hu (Stage3e.slopeV_pos hA hβ) hz hw he hf

namespace ScalarFilteredJetComparison

variable {K : ℕ} {archReal : (ℝ → ℝ) → ℝ} (C : ScalarFilteredJetComparison L E K archReal)

/-- The energy `W` as a bilinear form. -/
def energy : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ :=
  C.arch + (C.delta / 2) • sqForm +
    (1 / (2 * absDeg E)) • ((LinearMap.mul ℝ ℝ).compl₁₂ width mass +
      (LinearMap.mul ℝ ℝ).compl₁₂ mass width) - C.contact

omit [IsGalois ℚ E] in
theorem energy_apply (u v : Adm (E ≃ₐ[ℚ] E)) :
    C.energy u v = C.arch u v + C.delta / 2 * sqForm u v +
      (width u * mass v + mass u * width v) / (2 * absDeg E) - C.contact u v := by
  simp only [energy, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_eq_mul]
  ring

omit [IsGalois ℚ E] in
theorem absDeg_pos : 0 < absDeg E := by
  unfold absDeg
  have : 0 < Fintype.card (E ≃ₐ[ℚ] E) := Fintype.card_pos
  exact_mod_cast this

omit [IsGalois ℚ E] in
theorem energy_diag (v : Adm (E ≃ₐ[ℚ] E)) :
    C.energy v v = C.arch v v + C.delta / 2 * sqForm v v + width v * mass v / absDeg E -
      C.contact v v := by
  rw [energy_apply]
  have := (absDeg_pos (E := E)).ne'
  field_simp
  ring

omit [IsGalois ℚ E] in
theorem energy_symm (u v : Adm (E ≃ₐ[ℚ] E)) : C.energy u v = C.energy v u := by
  rw [energy_apply, energy_apply, C.arch_symm, C.contact_symm, sqForm_symm]
  ring

omit [IsGalois ℚ E] in
/-- **Exact descent of the carry energy**, `W_E(D̂_X) = e W_ℚ(D_X)`. -/
theorem energy_carry {A β X : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hD : IsAdm (carryProf (G := E ≃ₐ[ℚ] E) A β X)) :
    C.energy ⟨_, hD⟩ ⟨_, hD⟩ = absDeg E * ratEnergy archReal (carryQ A β X) := by
  obtain ⟨Pl, primes, places, n, δv, localCost, hn, hd, hc, hsum, hcon⟩ :=
    C.contact_carry A β X hA hβ hD
  have hw : width (⟨_, hD⟩ : Adm (E ≃ₐ[ℚ] E)) = absDeg E * ratWidth (carryQ A β X) := by
    rw [width_apply]
    simp [carryProf, ratWidth, absDeg]
  have hm : mass (⟨_, hD⟩ : Adm (E ≃ₐ[ℚ] E)) = absDeg E * ratMass (carryQ A β X) := by
    rw [mass_apply]
    simp [carryProf, ratMass, absDeg]
  have hs : sqForm (⟨_, hD⟩ : Adm (E ≃ₐ[ℚ] E)) ⟨_, hD⟩ =
      absDeg E * ratMass (fun t => carryQ A β X t * carryQ A β X t) := by
    rw [sqForm_apply]
    simp [carryProf, ratMass, absDeg]
  have key := Stage3e.ramified_descent_exact primes places n δv
    (fun p => primeContactQ (carryQ A β X) p) localCost (absDeg_pos (E := E)).ne' hn hd hc
    (a := archReal (carryQ A β X)) (b := ratWidth (carryQ A β X)) (r := ratMass (carryQ A β X))
  rw [energy_diag, C.arch_carry A β X hA hβ hD, hw, hm, hs, hcon]
  unfold ratEnergy
  rw [← hsum]
  linarith [key]

omit [IsGalois ℚ E] in
/-- `W_E(D̂_X) → 0`. -/
theorem energy_carry_tendsto (hcar : CarryZeroInput archReal) {A β : ℝ} (hA : 0 < A)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 8) :
    Tendsto (fun X => C.energy ⟨_, carryProf_mem (G := E ≃ₐ[ℚ] E) (X := X) hA hβ⟩
      ⟨_, carryProf_mem (G := E ≃ₐ[ℚ] E) (X := X) hA hβ⟩) atTop (𝓝 0) := by
  have h := (ratEnergy_tendsto_zero hcar hA hβ hβ').const_mul (absDeg E)
  rw [mul_zero] at h
  exact h.congr fun X => (C.energy_carry hA hβ _).symm

end ScalarFilteredJetComparison

end

end Shtukas.Stage3i
