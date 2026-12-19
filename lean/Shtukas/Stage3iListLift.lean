module

public import Shtukas.Stage3iArchBounds

@[expose] public section

/-!
# Lifting a finite labelled list to the Galois overfield (Section 4.1)

* quadratic scaling and monotonicity of the prime-power correlation on nonnegative
  window-supported profiles;
* the fibres of `Gal(E/ℚ) → Gal(L/ℚ)` have `s = |ker|` elements, so `e = s N`;
* the base profile `f = ∑ w_i 1_{τ_i, [t_i, t_i + β_i)}` on `Gal(L/ℚ)`, its lift
  `q = ∑_{res g = τ_i} w_i 1_{g, [t_i, t_i + β_i)}`, `b(q) = s b(f)`, `r(q) = s r(f)`, and the
  Frobenius lower bound `s P(e^{-t/2} f) ≤ C_E(q)`;
* `expMassPlus` and `expMassMinus` of a list profile are `b(f)` and `r(f)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter
open Shtukas.Tier1

noncomputable section

section Corr

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem primePowerCorr_smul (sh : G → ℕ → ℝ) (K : ℕ) (κ : ℝ) (F : G → ℝ → ℝ) :
    primePowerCorr (fun p c => sh c p) K (fun σ t => κ * F σ t) = κ ^ 2 * primePowerCorr (fun p c => sh c p) K F := by
  unfold primePowerCorr
  rw [← tsum_mul_left]
  congr 1; funext p
  split_ifs with hp
  · rw [← tsum_mul_left]
    congr 1; funext j
    split_ifs with hj
    · have e : ∀ (r : ℝ) (c : G), r * ∑ τ : G,
          ∫ t, κ * F τ t * (κ * F (c * τ) (t + (j : ℝ) * Real.log p)) =
          κ ^ 2 * (r * ∑ τ : G, ∫ t, F τ t * F (c * τ) (t + (j : ℝ) * Real.log p)) := by
        intro r c
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        congr 1; funext t; ring
      simp only [e, ← Finset.mul_sum]
      ring
    · simp
  · simp

theorem primeCoeff_nonneg {p : ℕ} (hp : p.Prime) (j : ℕ) : 0 ≤ primeCoeff p j := by
  unfold primeCoeff
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact div_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (by linarith) _)

omit [Group G] [Fintype G] [DecidableEq G] in
theorem integrable_shift_prod {F : G → ℝ → ℝ} {M lo hi : ℝ} (hm : ∀ σ, Measurable (F σ))
    (hb : ∀ σ t, |F σ t| ≤ M) (hs : ∀ σ t, t ∉ Icc lo hi → F σ t = 0) (σ σ' : G) (d : ℝ) :
    Integrable fun t => F σ t * F σ' (t + d) := by
  refine integrable_of_bounded_support ((hm σ).mul ((hm σ').comp (measurable_add_const d)))
    (M := M * M) (lo := lo) (hi := hi) (fun t => ?_) (fun t ht => by rw [hs σ t ht, zero_mul])
  rw [abs_mul]
  exact mul_le_mul (hb σ t) (hb σ' _) (abs_nonneg _) ((abs_nonneg _).trans (hb σ t))

/-- Monotonicity of the prime-power correlation on nonnegative window-supported profiles with
nonnegative weights. -/
theorem primePowerCorr_mono (sh : G → ℕ → ℝ) (hsh : ∀ d p, 0 ≤ sh d p) (K : ℕ)
    {F F' : G → ℝ → ℝ} {M lo hi : ℝ} (hF0 : ∀ σ t, 0 ≤ F σ t) (hFF : ∀ σ t, F σ t ≤ F' σ t)
    (hM : ∀ σ t, F' σ t ≤ M) (hm : ∀ σ, Measurable (F σ)) (hm' : ∀ σ, Measurable (F' σ))
    (hs : ∀ σ t, t ∉ Icc lo hi → F' σ t = 0) :
    primePowerCorr (fun p c => sh c p) K F ≤ primePowerCorr (fun p c => sh c p) K F' := by
  have hs0 : ∀ σ t, t ∉ Icc lo hi → F σ t = 0 := fun σ t ht =>
    le_antisymm ((hFF σ t).trans_eq (hs σ t ht)) (hF0 σ t)
  have hb' : ∀ σ t, |F' σ t| ≤ M := fun σ t => by
    rw [abs_of_nonneg ((hF0 σ t).trans (hFF σ t))]; exact hM σ t
  have hb : ∀ σ t, |F σ t| ≤ M := fun σ t => by
    rw [abs_of_nonneg (hF0 σ t)]; exact (hFF σ t).trans (hM σ t)
  obtain ⟨B, hB, hB'⟩ := exists_delay_bound (hi - lo)
  rw [primePowerCorr_eq_sum sh K hs0 hB hB', primePowerCorr_eq_sum sh K hs hB hB']
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with hp
  · refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · refine mul_le_mul_of_nonneg_left ?_ (primeCoeff_nonneg hp.1 j)
      unfold corrTerm
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun τ _ => integral_mono
          (integrable_shift_prod hm hb hs0 τ (c * τ) _)
          (integrable_shift_prod hm' hb' hs τ (c * τ) _) fun t => ?_)
        (realPowerMass_nonneg (fun d => hsh d p) j c)
      exact mul_le_mul (hFF τ t) (hFF _ _) (hF0 _ _) ((hF0 τ t).trans (hFF τ t))
    · exact le_rfl
  · exact le_rfl

end Corr

section Fibres

variable (L E : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E]

theorem resHom_surjective : Function.Surjective (resHom L E) :=
  AlgEquiv.restrictNormalHom_surjective E

theorem card_fibre (σ : L ≃ₐ[ℚ] L) [Fintype {g : E ≃ₐ[ℚ] E // resHom L E g = σ}] :
    Fintype.card {g : E ≃ₐ[ℚ] E // resHom L E g = σ} = relDeg L E := by
  obtain ⟨g₀, rfl⟩ := resHom_surjective L E σ
  rw [← Nat.card_eq_fintype_card, relDeg]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun g => ?_).trans
    (MonoidHom.fiberEquivKer (resHom L E) g₀))
  simp

theorem sum_lift (φ : (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ g : E ≃ₐ[ℚ] E, φ (resHom L E g) = relDeg L E * ∑ σ, φ σ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (resHom L E) (fun g => φ (resHom L E g)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ σ) (fun g hg => by
      rw [(Finset.mem_filter.mp hg).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have := card_fibre L E σ
  rw [Fintype.card_subtype] at this
  exact_mod_cast this

theorem absDeg_eq : absDeg E = relDeg L E * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by
  have := sum_lift L E (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  rw [absDeg, this]

theorem relDeg_pos : (0 : ℝ) < relDeg L E := by
  have h := absDeg_eq L E
  have h1 := ScalarFilteredJetComparison.absDeg_pos (E := E)
  have h2 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  rcases (Nat.cast_nonneg (relDeg L E) : (0 : ℝ) ≤ relDeg L E).lt_or_eq with h3 | h3
  · exact h3
  · rw [← h3, zero_mul] at h; linarith

end Fibres

section Lists

open Classical

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E]
variable {ι : Type} [Fintype ι] (τ : ι → L ≃ₐ[ℚ] L) (t β : ι → ℝ)

/-- The base profile `∑ w_i 1_{τ_i, [t_i, t_i + β_i)}` on `Gal(L/ℚ)`. -/
def baseProf (w : ι → ℝ) : Adm (L ≃ₐ[ℚ] L) := ∑ i, w i • sProf (τ i) (t i) (β i)

omit [IsGalois ℚ L] in
theorem baseProf_step (w : ι → ℝ) : IsStep (baseProf τ t β w).1 := by
  simp only [baseProf, Submodule.coe_sum, Submodule.coe_smul]
  exact IsStep.sum _ fun i _ => (sProf_step (τ i) (t i) (β i)).smul _

omit [IsGalois ℚ L] in
theorem baseProf_apply (w : ι → ℝ) (σ : L ≃ₐ[ℚ] L) (x : ℝ) :
    (baseProf τ t β w).1 σ x = ∑ i, w i * intervalProf (τ i) (t i) (β i) σ x := by
  simp only [baseProf, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rfl

omit [IsGalois ℚ L] in
theorem listProfile_eq_base (w : ι → ℝ) :
    listProfile τ t β w = fun σ x => Real.exp (-(x / 2)) * (baseProf τ t β w).1 σ x := by
  classical
  funext σ x
  rw [baseProf_apply, listProfile]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold intervalProf
  by_cases h : τ i = σ
  · simp [h]
  · simp [h, Ne.symm h]

/-- The lifted index `{(i, g) : res g = τ_i}`. -/
abbrev LiftIdx (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Algebra L E]
    [IsScalarTower ℚ L E] : Type :=
  Σ i : ι, {g : E ≃ₐ[ℚ] E // resHom L E g = τ i}

/-- The lifted profile `q = ∑_{res g = τ_i} w_i 1_{g, [t_i, t_i + β_i)}`. -/
def liftedProf (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Algebra L E]
    [IsScalarTower ℚ L E] (w : ι → ℝ) : Adm (E ≃ₐ[ℚ] E) :=
  ∑ m : LiftIdx τ E, w m.1 • sProf m.2.1 (t m.1) (β m.1)

theorem liftedProf_eq (w : ι → ℝ) :
    (liftedProf τ t β E w).1 = liftProf (resHom L E) (baseProf τ t β w).1 := by
  classical
  funext g x
  simp only [liftedProf, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, liftProf, baseProf_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ g' : {g' : E ≃ₐ[ℚ] E // resHom L E g' = τ i}, w i * intervalProf g'.1 (t i) (β i) g x =
    w i * intervalProf (τ i) (t i) (β i) (resHom L E g) x
  by_cases hg : resHom L E g = τ i
  · rw [Fintype.sum_eq_single ⟨g, hg⟩]
    · simp [intervalProf, hg]
    · intro g' hg'
      have : g ≠ g'.1 := fun h => hg' (Subtype.ext h.symm)
      simp [intervalProf, this]
  · rw [Finset.sum_eq_zero]
    · simp [intervalProf, hg]
    · intro g' _
      have : g ≠ g'.1 := fun h => hg (h ▸ g'.2)
      simp [intervalProf, this]

theorem width_lift (f : Adm (L ≃ₐ[ℚ] L)) (hf : IsAdm (liftProf (resHom L E) f.1)) :
    width (⟨_, hf⟩ : Adm (E ≃ₐ[ℚ] E)) = relDeg L E * width f := by
  rw [width_apply, width_apply]
  exact sum_lift L E (fun σ => ∫ x, f.1 σ x)

theorem mass_lift (f : Adm (L ≃ₐ[ℚ] L)) (hf : IsAdm (liftProf (resHom L E) f.1)) :
    mass (⟨_, hf⟩ : Adm (E ≃ₐ[ℚ] E)) = relDeg L E * mass f := by
  rw [mass_apply, mass_apply]
  exact sum_lift L E (fun σ => ∫ x, f.1 σ x * Real.exp (-x))

theorem liftedProf_eq' (w : ι → ℝ) :
    liftedProf τ t β E w =
      ⟨liftProf (resHom L E) (baseProf τ t β w).1, (adm_isAdm _).lift _⟩ :=
  Subtype.ext (liftedProf_eq τ t β w)

theorem width_liftedProf (w : ι → ℝ) :
    width (liftedProf τ t β E w) = relDeg L E * width (baseProf τ t β w) := by
  rw [liftedProf_eq']; exact width_lift _ _

theorem mass_liftedProf (w : ι → ℝ) :
    mass (liftedProf τ t β E w) = relDeg L E * mass (baseProf τ t β w) := by
  rw [liftedProf_eq']; exact mass_lift _ _

omit [IsGalois ℚ L] in
theorem width_baseProf (w : ι → ℝ) (hβ : ∀ i, 0 ≤ β i) :
    width (baseProf τ t β w) = ∑ i, w i * β i := by
  simp only [baseProf, map_sum, map_smul, smul_eq_mul, width_sProf _ _ (hβ _)]

omit [IsGalois ℚ L] in
theorem mass_baseProf (w : ι → ℝ) :
    mass (baseProf τ t β w) = ∑ i, w i * mass (sProf (τ i) (t i) (β i)) := by
  simp only [baseProf, map_sum, map_smul, smul_eq_mul]

omit [IsGalois ℚ L] in
theorem expMassPlus_listProfile (w : ι → ℝ) :
    expMassPlus (listProfile τ t β w) = width (baseProf τ t β w) := by
  rw [listProfile_eq_base, expMassPlus, width_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1; funext x
  rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]

omit [IsGalois ℚ L] in
theorem expMassMinus_listProfile (w : ι → ℝ) :
    expMassMinus (listProfile τ t β w) = mass (baseProf τ t β w) := by
  rw [listProfile_eq_base, expMassMinus, mass_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1; funext x
  rw [← mul_assoc, ← Real.exp_add, mul_comm]; ring_nf

omit [IsGalois ℚ L] in
theorem baseProf_nonneg (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (σ : L ≃ₐ[ℚ] L) (x : ℝ) :
    0 ≤ (baseProf τ t β w).1 σ x := by
  rw [baseProf_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by
    rcases intervalProf_values (τ i) (t i) (β i) σ x with h | h <;> rw [h]; norm_num)

variable {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}

/-- Frobenius lower bound for the lifted list. -/
theorem contact_liftedProf_ge (C : ScalarFilteredJetComparison L E K archReal) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (relDeg L E : ℝ) * primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K (listProfile τ t β w) ≤
      C.contact (liftedProf τ t β E w) (liftedProf τ t β E w) := by
  rw [liftedProf_eq', listProfile_eq_base]
  exact C.contact_frobenius _ _ (adm_isAdm _) (baseProf_step τ t β w) (baseProf_nonneg τ t β w hw)

end Lists

end

end Shtukas.Stage3i
