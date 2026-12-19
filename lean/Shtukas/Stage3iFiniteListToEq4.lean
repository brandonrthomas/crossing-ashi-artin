module

public import Shtukas.Stage3iListEquationTwo
public import Shtukas.Stage3iBVRandomizationToShell

@[expose] public section

/-!
# Equation (4) from the scalar filtered-jet comparison, and the backward shell bound

Data on `G_E × ℝ` (log-frequency `t = log y`, `y ∈ (0, ∞)`), all from the earlier modules:
* step profiles `Adm (E ≃ₐ[ℚ] E)` (`ProfileSpace`), `b = width`, `r = mass`, `r(q²) = sqForm`;
* the comparison `ScalarFilteredJetComparison L E K archReal` with contact `C_E`, gamma form
  `A_Γ`, discriminant `δ_E`, the energy `W_E = A_Γ + (δ_E/2) r(q²) + b r/e - C_E` and its
  symmetric polarization (`ComparisonData`);
* the lifted carry `W_E(D̂_X) = e W_ℚ(D_X)` via `Stage3e.ramified_descent_exact`, and
  `W_ℚ(D_X) → 0` via `Stage3e.carry_self_energy_tendsto_zero` (`ComparisonData`);
* `C_E(q) ≥ s P_K(F)` and `b(q) r(q)/e = s R(F)` for the lifted list (`ListLift`, below).

`finite_list_interval_bound` proves Equation (4) by `Stage3f.equation_four`: `J → ∞`, then the
amplification `n → ∞` (`Stage3f.scalar_rate_limit`, `Stage3f.norm_bill_limit`), then the cutoff
`X → ∞`, applied to the replicated chain comparison (`ListEquationTwo`). The capstone
`backwardShellBound_of_comparison` combines it with the BV cell randomization
(`BVRandomizationToShell`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter Topology
open Shtukas.Tier1

noncomputable section

open Classical

section Scalars

theorem ceil_div_sq_le {x h H n : ℝ} (hn : 1 ≤ n) (hH : h ≤ H) (hx0 : 0 ≤ x)
    (hx : x ≤ h * n + 1) : (x / n) ^ 2 ≤ h ^ 2 + (2 * H + 1) / n := by
  have hn0 : 0 < n := by linarith
  have h1 : x / n ≤ h + 1 / n := by
    rw [div_le_iff₀ hn0, add_mul, one_div, inv_mul_cancel₀ hn0.ne']; linarith
  have h2 : 0 ≤ x / n := div_nonneg hx0 hn0.le
  have h3 : (x / n) ^ 2 ≤ (h + 1 / n) ^ 2 := pow_le_pow_left₀ h2 h1 2
  have h4 : 1 / n ^ 2 ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have h5 : 2 * h / n ≤ 2 * H / n := div_le_div_of_nonneg_right (by linarith) hn0.le
  calc (x / n) ^ 2 ≤ (h + 1 / n) ^ 2 := h3
    _ = h ^ 2 + 2 * h / n + 1 / n ^ 2 := by field_simp; ring
    _ ≤ h ^ 2 + 2 * H / n + 1 / n := by linarith
    _ = h ^ 2 + (2 * H + 1) / n := by ring

theorem dyadic_div_sq_le {Z H n : ℝ} (hn : 1 ≤ n) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 2 * (n * H + 2)) : (Z / n) ^ 2 ≤ 4 * H ^ 2 + (16 * H + 16) / n := by
  have hn0 : 0 < n := by linarith
  have h1 : Z / n ≤ 2 * H + 4 / n := by
    rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']; linarith
  have h3 : (Z / n) ^ 2 ≤ (2 * H + 4 / n) ^ 2 := pow_le_pow_left₀ (div_nonneg hZ0 hn0.le) h1 2
  have h4 : 16 / n ^ 2 ≤ 16 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  calc (Z / n) ^ 2 ≤ (2 * H + 4 / n) ^ 2 := h3
    _ = 4 * H ^ 2 + 16 * H / n + 16 / n ^ 2 := by field_simp; ring
    _ ≤ 4 * H ^ 2 + 16 * H / n + 16 / n := by linarith
    _ = 4 * H ^ 2 + (16 * H + 16) / n := by ring

theorem dispersion_coeff_le {J Z H n : ℝ} (hJ : 1 ≤ J) (hn : J ≤ n) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ 2 * (n * H + 2)) :
    2 * J * (1 + Z / J) ^ 2 / n ^ 2 ≤ 2 * (2 * H + 5) ^ 2 / J := by
  have hJ0 : 0 < J := by linarith
  have hn0 : 0 < n := by linarith
  have e1 : 2 * J * (1 + Z / J) ^ 2 / n ^ 2 = 2 * ((J + Z) / n) ^ 2 / J := by
    field_simp
  have h2 : (J + Z) / n ≤ 2 * H + 5 := by
    rw [div_le_iff₀ hn0]; nlinarith
  have h3 : ((J + Z) / n) ^ 2 ≤ (2 * H + 5) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (by linarith) hn0.le) h2 2
  rw [e1]
  exact div_le_div_of_nonneg_right (by linarith) hJ0.le

end Scalars

section Cutoff

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The prime-power correlation of a nonnegative window-supported profile decreases with the
cutoff. -/
theorem primePowerCorr_anti (sh : G → ℕ → ℝ) (hsh : ∀ d p, 0 ≤ sh d p) {K K' : ℕ}
    (hKK : K ≤ K') {F : G → ℝ → ℝ} {lo hi : ℝ} (hF0 : ∀ σ t, 0 ≤ F σ t)
    (hs : ∀ σ t, t ∉ Icc lo hi → F σ t = 0) :
    primePowerCorr (fun p c => sh c p) K' F ≤ primePowerCorr (fun p c => sh c p) K F := by
  obtain ⟨B, hB, hB'⟩ := exists_delay_bound (hi - lo)
  rw [primePowerCorr_eq_sum sh K' hs hB hB', primePowerCorr_eq_sum sh K hs hB hB']
  refine Finset.sum_le_sum fun p _ => ?_
  have hY : p.Prime → 0 ≤ ∑ j ∈ range B,
      if 1 ≤ j then primeCoeff p j * corrTerm sh p j F F else 0 := by
    intro hp
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · refine mul_nonneg (primeCoeff_nonneg hp j) ?_
      unfold corrTerm
      exact Finset.sum_nonneg fun c _ => mul_nonneg
        (realPowerMass_nonneg (fun d => hsh d p) j c)
        (Finset.sum_nonneg fun τ _ => integral_nonneg fun t => mul_nonneg (hF0 _ _) (hF0 _ _))
    · exact le_rfl
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, lt_of_le_of_lt hKK h1.2⟩ h2
  · exact hY h2.1
  · exact le_rfl

end Cutoff

section Comparison

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}

/-- Raising the prime cutoff preserves the comparison: on nonnegative admissible profiles the
correlation only decreases. -/
def ScalarFilteredJetComparison.raise (C : ScalarFilteredJetComparison L E K archReal)
    {K' : ℕ} (hKK : K ≤ K') : ScalarFilteredJetComparison L E K' archReal :=
  { C with
    contact_frobenius := fun f hf hfa hfs hf0 => by
      refine le_trans ?_ (C.contact_frobenius f hf hfa hfs hf0)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      obtain ⟨-, -, lo, hi, hs⟩ := hfa
      exact primePowerCorr_anti _ Stage3g.frobeniusWeight_nonneg hKK (lo := lo) (hi := hi)
        (fun σ t => mul_nonneg (Real.exp_pos _).le (hf0 σ t))
        (fun σ t ht => by rw [hs σ t ht, mul_zero]) }

variable (C : ScalarFilteredJetComparison L E K archReal)

/-- The constant of Equation (4). -/
def eq4Const : ℝ := |C.delta| / 4 + 2 + 48 * (Fintype.card (E ≃ₐ[ℚ] E) : ℝ)

omit [IsGalois ℚ E] in
theorem eq4Const_nonneg : 0 ≤ eq4Const C := by unfold eq4Const; positivity

/-- `b(q) r(q) / e = s R(F)` for the lifted list. -/
theorem baseline_identity {ι : Type} [Fintype ι] (τ : ι → L ≃ₐ[ℚ] L) (t β w : ι → ℝ) :
    width (liftedProf τ t β E w) * mass (liftedProf τ t β E w) / absDeg E =
      relDeg L E * uniformBaseline (listProfile τ t β w) := by
  have hs := relDeg_pos L E
  have hN : (0 : ℝ) < Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  rw [width_liftedProf, mass_liftedProf, absDeg_eq L E, uniformBaseline,
    expMassPlus_listProfile, expMassMinus_listProfile]
  field_simp

/-- `C_E(q) ≥ s n² P(F)` for the lifted list with heights `w_i ≥ n h_i`. -/
theorem contact_amplified {ι : Type} [Fintype ι] (τ : ι → L ≃ₐ[ℚ] L) (t β h : ι → ℝ)
    (hh : ∀ i, 0 ≤ h i) {n : ℝ} (hn : 0 ≤ n) (w : ι → ℝ) (hw : ∀ i, n * h i ≤ w i) :
    (relDeg L E : ℝ) * (n ^ 2 * primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K
        (listProfile τ t β h)) ≤
      C.contact (liftedProf τ t β E w) (liftedProf τ t β E w) := by
  refine le_trans ?_ (contact_liftedProf_ge τ t β C w fun i => (mul_nonneg hn (hh i)).trans (hw i))
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← primePowerCorr_smul, ← listProfile_smul]
  have hnh : ∀ i, 0 ≤ n * h i := fun i => mul_nonneg hn (hh i)
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hnh i).trans (hw i)
  exact primePowerCorr_mono _ (fun d p => Stage3g.frobeniusWeight_nonneg d p) K
    (listProfile_nonneg τ t β hnh) (listProfile_mono τ t β hnh hw)
    (listProfile_le τ t β hw0) (measurable_listProfile τ t β _)
    (measurable_listProfile τ t β _) (listProfile_window τ t β w)

end Comparison

section Limits

/-- The amplification `n = k + 1`. -/
def ampl (k : ℕ) : ℝ := (k : ℝ) + 1

theorem ampl_pos (k : ℕ) : 0 < ampl k := by unfold ampl; positivity

theorem one_le_ampl (k : ℕ) : 1 ≤ ampl k := by
  unfold ampl; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem tendsto_ampl : Tendsto ampl atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

variable {ι : Type} [Fintype ι]

/-- Rounded amplified heights `⌈n h_i⌉`. -/
def rheight (h : ι → ℝ) (k : ℕ) (i : ι) : ℕ := ⌈h i * ampl k⌉₊

/-- The dyadic order `Z = 2^κ ≥ max (n H) 1 + 1`, with `κ ≥ 1`. -/
def dyadicZ (H : ℝ) (k : ℕ) : ℕ := 2 ^ dyadicExp (max (ampl k * H) 1)

theorem dyadicExp_one : dyadicExp 1 = 1 := by
  unfold dyadicExp
  rw [Nat.ceil_one]
  simpa using Nat.clog_pow 2 1 one_lt_two

theorem one_le_dyadicExp_max (x : ℝ) : 1 ≤ dyadicExp (max x 1) := by
  unfold dyadicExp
  refine Nat.clog_pos one_lt_two ?_
  have : 1 ≤ ⌈max x 1⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h => by
    have := Nat.ceil_eq_zero.mp h
    linarith [le_max_right x 1]
  omega

omit [Fintype ι] in
theorem rheight_le (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) (k : ℕ) (i : ι) :
    (rheight h k i : ℝ) ≤ h i * ampl k + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (hh i) (ampl_pos k).le)).le

omit [Fintype ι] in
theorem rheight_ge (h : ι → ℝ) (k : ℕ) (i : ι) : ampl k * h i ≤ (rheight h k i : ℝ) := by
  rw [mul_comm]; exact Nat.le_ceil _

omit [Fintype ι] in
theorem rheight_le_dyadicZ (h : ι → ℝ) {H : ℝ} (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) (k : ℕ) (i : ι) :
    rheight h k i ≤ dyadicZ H k := by
  have h1 : (rheight h k i : ℝ) < ampl k * H + 1 := by
    have := rheight_le h (fun i => (hh i).1) k i
    have : h i * ampl k ≤ ampl k * H := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hh i).2 (ampl_pos k).le
    have hlt := Nat.ceil_lt_add_one (mul_nonneg (hh i).1 (ampl_pos k).le)
    unfold rheight at hlt ⊢
    linarith
  have h2 : ampl k * H + 1 ≤ (dyadicZ H k : ℝ) :=
    le_trans (by linarith [le_max_left (ampl k * H) 1]) (dyadic_ge (x := max (ampl k * H) 1))
  have : (rheight h k i : ℝ) < dyadicZ H k := lt_of_lt_of_le h1 h2
  exact_mod_cast this.le

theorem dyadicZ_le {H : ℝ} (hH : 0 ≤ H) (k : ℕ) :
    (dyadicZ H k : ℝ) ≤ 2 * (ampl k * H + 2) := by
  have h0 : 0 ≤ ampl k * H := mul_nonneg (ampl_pos k).le hH
  unfold dyadicZ
  rcases le_total 1 (ampl k * H) with h | h
  · rw [max_eq_left h]; exact dyadic_le h0
  · rw [max_eq_right h, dyadicExp_one]
    push_cast
    linarith

theorem dyadicZ_pos (H : ℝ) (k : ℕ) : 0 < dyadicZ H k := dyadic_pos _

theorem phiCost_nonneg {t β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8) : 0 ≤ phiCost t β := by
  have := two_le_log_two_div hβ hβ'
  unfold phiCost
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hβ.le) (by linarith)

theorem psiCost_nonneg {t β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8) : 0 ≤ psiCost t β := by
  have := two_le_log_two_div hβ hβ'
  unfold psiCost
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by linarith)

/-- The rounded rate converges, through `Stage3f.scalar_rate_limit`. -/
theorem rate_eventually {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (τ : ι → L ≃ₐ[ℚ] L) (t β h : ι → ℝ) (hβ : ∀ i, 0 ≤ β i) (hh : ∀ i, 0 ≤ h i)
    {s : ℝ} (hs : 0 < s) (copies : ℕ → ℕ) (hc : ∀ k, copies k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      width (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k *
        (mass (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k) /
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ uniformBaseline (listProfile τ t β h) + ε := by
  have hr : ∀ i, Tendsto (fun k => (rheight h k i : ℝ) / ampl k) atTop (𝓝 (h i)) := fun i =>
    (tendsto_nat_ceil_mul_div_atTop (hh i)).comp tendsto_ampl
  have h0 : Tendsto (fun k => width (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k)
      atTop (𝓝 (width (baseProf τ t β h))) := by
    simp only [width_baseProf τ t β _ hβ, Finset.sum_div]
    refine tendsto_finsetSum _ fun i _ => ?_
    simp only [mul_div_right_comm]
    exact (hr i).mul_const _
  have hm : Tendsto (fun k => mass (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k)
      atTop (𝓝 (mass (baseProf τ t β h))) := by
    simp only [mass_baseProf, Finset.sum_div]
    refine tendsto_finsetSum _ fun i _ => ?_
    simp only [mul_div_right_comm]
    exact (hr i).mul_const _
  have hlim := Stage3f.scalar_rate_limit (s := s) (N := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))
    (ampl := ampl) (copies := copies) hs.ne' (fun k => (ampl_pos k).ne') hc h0 hm
  have heq : ∀ k, (∑ _ : Fin (copies k), (ampl k * s *
      (width (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k)) *
      (ampl k * s * (mass (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k)) /
        (s * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ))) / (s * ampl k ^ 2 * copies k) =
      width (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k *
        (mass (baseProf τ t β (fun i => (rheight h k i : ℝ))) / ampl k) /
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := fun k =>
    Stage3f.scalar_rate hs.ne' (ampl_pos k).ne' (hc k) _ _
  simp only [heq] at hlim
  have hR : width (baseProf τ t β h) * mass (baseProf τ t β h) /
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = uniformBaseline (listProfile τ t β h) := by
    rw [uniformBaseline, expMassPlus_listProfile, expMassMinus_listProfile]
  rw [hR] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 _ (lt_add_of_pos_right _ hε)] with k hk
  exact hk.le

/-- The normalized self terms converge to at most `C_E` times the list cost. -/
theorem self_eventually (t β h : ι → ℝ) (hβ : ∀ i, 0 < β i ∧ β i ≤ 1 / 8) {H : ℝ}
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) (hH : 0 ≤ H) {c₁ eE : ℝ} (hc₁ : 0 ≤ c₁) (heE : 0 ≤ eE)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∑ i, (((rheight h k i : ℝ) / ampl k) ^ 2 * c₁ * phiCost (t i) (β i) +
        12 * eE * ((dyadicZ H k : ℝ) / ampl k) ^ 2 * psiCost (t i) (β i)) ≤
      (c₁ + 48 * eE) * Stage3f.listCost t β h H + ε := by
  set K₂ := ∑ i, ((2 * H + 1) * c₁ * phiCost (t i) (β i) +
    12 * eE * (16 * H + 16) * psiCost (t i) (β i)) with hK₂
  have hφ := fun i => phiCost_nonneg (t := t i) (hβ i).1 (hβ i).2
  have hψ := fun i => psiCost_nonneg (t := t i) (hβ i).1 (hβ i).2
  have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun i _ => by
    have := hφ i; have := hψ i; positivity
  filter_upwards [eventually_ge_atTop ⌈K₂ / ε⌉₊] with k hk
  have hn1 := one_le_ampl k
  have hn0 := ampl_pos k
  have hKn : K₂ / ampl k ≤ ε := by
    rw [div_le_iff₀ hn0]
    have h1 : K₂ / ε ≤ ⌈K₂ / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈K₂ / ε⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : K₂ / ε ≤ ampl k := by unfold ampl; linarith
    rw [div_le_iff₀ hε] at h3; linarith
  have hterm : ∀ i, (((rheight h k i : ℝ) / ampl k) ^ 2 * c₁ * phiCost (t i) (β i) +
      12 * eE * ((dyadicZ H k : ℝ) / ampl k) ^ 2 * psiCost (t i) (β i)) ≤
      (c₁ * (h i ^ 2 * phiCost (t i) (β i)) + 48 * eE * (H ^ 2 * psiCost (t i) (β i))) +
      ((2 * H + 1) * c₁ * phiCost (t i) (β i) +
        12 * eE * (16 * H + 16) * psiCost (t i) (β i)) / ampl k := by
    intro i
    have e1 := ceil_div_sq_le hn1 (hh i).2 (Nat.cast_nonneg _)
      (rheight_le h (fun i => (hh i).1) k i)
    have e2 := dyadic_div_sq_le hn1 (Nat.cast_nonneg _) (dyadicZ_le hH k)
    have f1 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hc₁ (hφ i))
    have f2 := mul_le_mul_of_nonneg_right e2 (mul_nonneg heE (hψ i))
    have : ((2 * H + 1) * c₁ * phiCost (t i) (β i) +
        12 * eE * (16 * H + 16) * psiCost (t i) (β i)) / ampl k =
        (2 * H + 1) / ampl k * (c₁ * phiCost (t i) (β i)) +
        12 * ((16 * H + 16) / ampl k * (eE * psiCost (t i) (β i))) := by ring
    rw [this]
    nlinarith
  have hcost : ∑ i, (c₁ * (h i ^ 2 * phiCost (t i) (β i)) + 48 * eE * (H ^ 2 * psiCost (t i) (β i)))
      ≤ (c₁ + 48 * eE) * Stage3f.listCost t β h H := by
    unfold Stage3f.listCost
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hx : 0 ≤ h i ^ 2 * phiCost (t i) (β i) := mul_nonneg (sq_nonneg _) (hφ i)
    have hy : 0 ≤ H ^ 2 * psiCost (t i) (β i) := mul_nonneg (sq_nonneg _) (hψ i)
    have : Real.exp (-t i) * (h i ^ 2 * β i + H ^ 2 * β i ^ 2) * Real.log (2 / β i) =
        h i ^ 2 * phiCost (t i) (β i) + H ^ 2 * psiCost (t i) (β i) := by
      unfold phiCost psiCost; ring
    rw [this]
    nlinarith
  calc _ ≤ ∑ i, ((c₁ * (h i ^ 2 * phiCost (t i) (β i)) +
          48 * eE * (H ^ 2 * psiCost (t i) (β i))) +
        ((2 * H + 1) * c₁ * phiCost (t i) (β i) +
          12 * eE * (16 * H + 16) * psiCost (t i) (β i)) / ampl k) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i, (c₁ * (h i ^ 2 * phiCost (t i) (β i)) +
          48 * eE * (H ^ 2 * psiCost (t i) (β i))) + K₂ / ampl k := by
        rw [Finset.sum_add_distrib, hK₂, Finset.sum_div]
    _ ≤ _ := add_le_add hcost hKn

/-- The normalized row-norm bill vanishes, through `Stage3f.norm_bill_limit`. -/
theorem bill_eventually {A H s : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hs : 0 < s) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, A * (dyadicZ H k : ℝ) / (s * ampl k ^ 2) ≤ ε := by
  set K₃ := A * (2 * H + 4) / s with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hlim := (Stage3f.norm_bill_limit K₃).comp tendsto_ampl
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with k hk
  simp only [Function.comp] at hk
  have hn1 := one_le_ampl k
  have hn0 := ampl_pos k
  have hlog : 0 ≤ Real.log (ampl k) := Real.log_nonneg hn1
  have hZ := dyadicZ_le hH k
  have h1 : A * (dyadicZ H k : ℝ) / (s * ampl k ^ 2) ≤ K₃ / ampl k := by
    rw [hK₃, div_le_div_iff₀ (by positivity) hn0, div_mul_eq_mul_div, le_div_iff₀ hs]
    have : (dyadicZ H k : ℝ) * ampl k ≤ (2 * H + 4) * (ampl k) ^ 2 := by nlinarith
    calc A * (dyadicZ H k : ℝ) * ampl k * s = A * ((dyadicZ H k : ℝ) * ampl k) * s := by ring
      _ ≤ A * ((2 * H + 4) * (ampl k) ^ 2) * s := by gcongr
      _ = _ := by ring
  have h2 : K₃ / ampl k ≤ K₃ * ((1 + Real.log (ampl k)) / ampl k) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hn0.le
  linarith

end Limits

section Main

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}
variable (C : ScalarFilteredJetComparison L E K archReal)

omit [IsGalois ℚ E] in
/-- The carry dispersions vanish as `X → ∞`. -/
theorem energy_eventually (hcar : CarryZeroInput archReal) {ι : Type} [Fintype ι]
    (t β : ι → ℝ) (hβ : ∀ i, 0 < β i ∧ β i ≤ 1 / 8) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∑ i, c * |C.energy (dProf (t i) (β i) X (hβ i).1)
      (dProf (t i) (β i) X (hβ i).1)| ≤ ε := by
  have h : Tendsto (fun X => ∑ i, c * |C.energy (dProf (t i) (β i) X (hβ i).1)
      (dProf (t i) (β i) X (hβ i).1)|) atTop (𝓝 (∑ _i : ι, c * |(0 : ℝ)|)) :=
    tendsto_finsetSum _ fun i _ =>
      ((C.energy_carry_tendsto hcar (Real.exp_pos (t i)) (hβ i).1 (hβ i).2).abs).const_mul c
  simp only [abs_zero, mul_zero, Finset.sum_const_zero] at h
  filter_upwards [(tendsto_order.1 h).2 ε hε] with X hX using hX.le

theorem norm_div_QS {Q s n A : ℝ} (hQ : 0 < Q) (hs : 0 < s) (hn : 0 < n) :
    Q * (s * A) / (s * n ^ 2 * Q) = A / n ^ 2 := by
  field_simp

theorem norm_div_Q {Q s n A : ℝ} (hQ : 0 < Q) (hs : 0 < s) (hn : 0 < n) :
    Q * A / (s * n ^ 2 * Q) = A / (s * n ^ 2) := by
  field_simp

/-- **Equation (4)** (`FiniteListBound`) from the scalar filtered-jet comparison and the
unshifted rational carry input. -/
theorem finite_list_interval_bound (hcar : CarryZeroInput archReal) :
    FiniteListBound L K (eq4Const C) := by
  intro ι _ τ t β h H hβ hh hdisj
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [listProfile_empty τ t β h]
    have hP : primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K
        (fun (_ : L ≃ₐ[ℚ] L) (_ : ℝ) => (0 : ℝ)) = 0 := by
      have := primePowerCorr_smul (Stage3g.frobeniusWeight L) K 0
        (fun (_ : L ≃ₐ[ℚ] L) (_ : ℝ) => (0 : ℝ))
      simpa using this
    have hR : uniformBaseline (fun (_ : L ≃ₐ[ℚ] L) (_ : ℝ) => (0 : ℝ)) = 0 := by
      simp [uniformBaseline, expMassPlus, expMassMinus]
    have hL : Stage3f.listCost t β h H = 0 := by simp [Stage3f.listCost]
    rw [hP, hR, hL]; simp
  have hH : 0 ≤ H := (hh (Classical.arbitrary ι)).1.trans (hh _).2
  have hs0 : (0 : ℝ) < relDeg L E := relDeg_pos L E
  have he : absDeg E = (relDeg L E : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := absDeg_eq L E
  refine Stage3f.equation_four t β h H (eq4Const C) _ _ (relDeg L E : ℝ)
    (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) hs0 ?_
  intro ε hε
  set s : ℝ := (relDeg L E : ℝ) with hsdef
  set eE : ℝ := (Fintype.card (E ≃ₐ[ℚ] E) : ℝ) with heEdef
  have heE0 : 0 ≤ eE := Nat.cast_nonneg _
  set Ws : ℝ := ∑ x : LiftIdx τ E,
    |C.energy (sProf x.2.1 (t x.1) (β x.1)) (sProf x.2.1 (t x.1) (β x.1))| with hWsdef
  have hWs0 : 0 ≤ Ws := Finset.sum_nonneg fun x _ => abs_nonneg _
  set M := Fintype.card (LiftIdx τ E) with hMdef
  set B : ℝ := eE * ∑ i, Real.exp (-t i) with hBdef
  have hB0 : 0 ≤ B := mul_nonneg heE0 (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  -- the number of steps
  set J : ℕ := ⌈4 * (2 * H + 5) ^ 2 * Ws / (s * ε)⌉₊ + 1 with hJdef
  have hJ0 : 0 < J := Nat.succ_pos _
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ0
  have hJε : 2 * (2 * H + 5) ^ 2 / J * (Ws / s) ≤ ε / 2 := by
    have h1 : 4 * (2 * H + 5) ^ 2 * Ws / (s * ε) ≤ J := by
      rw [hJdef]; push_cast; linarith [Nat.le_ceil (4 * (2 * H + 5) ^ 2 * Ws / (s * ε))]
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  set Λ := billLog M J with hΛdef
  have hΛ0 : 0 ≤ Λ := le_max_left _ _
  have hQpos : ∀ k, 0 < (linDescent J (dyadicZ H k) 0).highMixed := fun k =>
    highMixed_pos _ _ (linDescent_zero hJ0 (Nat.zero_le _)) (linDescent_zero hJ0 (Nat.zero_le _))
      (linDescent_last J _ 0) (dyadicZ_pos H k)
  -- the amplification
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((rate_eventually τ t β h (fun i => (hβ i).1.le)
    (fun i => (hh i).1) hs0 (fun k => (linDescent J (dyadicZ H k) 0).highMixed)
    (fun k => (hQpos k).ne') hε).and ((self_eventually t β h hβ hh hH
      (c₁ := |C.delta| / 4 + 2) (eE := eE) (by positivity) heE0 hε).and
    ((bill_eventually (A := 2 * M * (J + 1) * B * Λ) (by positivity) hH hs0 hε).and
      (eventually_ge_atTop J)))).exists
  have hn0 := ampl_pos k
  have hn1 := one_le_ampl k
  have hnJ : (J : ℝ) ≤ ampl k := by
    have : (J : ℝ) ≤ k := by exact_mod_cast hk4
    unfold ampl; linarith
  -- the cutoff
  obtain ⟨X, hX1, hX2⟩ := ((Filter.eventually_all.mpr fun i =>
    eventually_ge_atTop (Real.exp (t i) * Real.exp (β i))).and
    (energy_eventually C hcar t β hβ (4 * J * (dyadicZ H k : ℝ) ^ 2 / ampl k ^ 2)
      (half_pos hε))).exists
  have key := list_equation_two C τ t β hβ hdisj hJ0 (κ := dyadicExp (max (ampl k * H) 1)) rfl
    (one_le_dyadicExp_max _) (rheight h k) (rheight_le_dyadicZ h hh k) X hX1
  set Z := dyadicZ H k with hZdef
  set n := ampl k with hndef
  set Q := (linDescent J Z 0).highMixed with hQdef
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos k
  set w := rheight h k with hwdef
  set q := liftedProf τ t β E (fun i => (w i : ℝ)) with hqdef
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hZle : (Z : ℝ) ≤ 2 * (n * H + 2) := dyadicZ_le hH k
  refine ⟨n, Q, C.contact q q, width (baseProf τ t β (fun i => (w i : ℝ))) / n,
    mass (baseProf τ t β (fun i => (w i : ℝ))) / n,
    (Q : ℝ) * (s * ∑ i, ((w i : ℝ) ^ 2 * (|C.delta| / 4 + 2) * phiCost (t i) (β i) +
      12 * eE * (Z : ℝ) ^ 2 * psiCost (t i) (β i))),
    (Q : ℝ) * (s * ∑ i, 4 * J * (Z : ℝ) ^ 2 * |C.energy (dProf (t i) (β i) X (hβ i).1)
      (dProf (t i) (β i) X (hβ i).1)| + 2 * J * (1 + (Z : ℝ) / J) ^ 2 * Ws),
    2 * (Q : ℝ) * M * (J + 1) * Z * B * Λ, hn0, hQpos k, ?_, ?_, hk1, ?_, ?_, ?_⟩
  · -- Equation (2)
    have hb : width q * mass q / absDeg E =
        n * s * (width (baseProf τ t β (fun i => (w i : ℝ))) / n) *
          (n * s * (mass (baseProf τ t β (fun i => (w i : ℝ))) / n)) /
            (s * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by
      rw [hqdef, width_liftedProf, mass_liftedProf, he]
      field_simp
      rw [hsdef]; ring
    rw [← hb]
    exact key
  · -- the contact dominates the correlation
    have hamp := contact_amplified C τ t β h (fun i => (hh i).1) hn0.le (fun i => (w i : ℝ))
      (fun i => rheight_ge h k i)
    rw [norm_div_Q hQ0 hs0 hn0]
    have : primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K (listProfile τ t β h) ≤
        C.contact q q / (s * n ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K (listProfile τ t β h) * (s * n ^ 2)
          = s * (n ^ 2 * primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K
              (listProfile τ t β h)) := by ring
        _ ≤ C.contact q q := hamp
    linarith
  · -- the self terms
    rw [norm_div_QS hQ0 hs0 hn0, Finset.sum_div]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hk2
    rw [div_pow, div_pow]
    field_simp
  · -- the dispersion
    rw [norm_div_Q hQ0 hs0 hn0, add_div]
    have h1 : (s * ∑ i, 4 * J * (Z : ℝ) ^ 2 * |C.energy (dProf (t i) (β i) X (hβ i).1)
        (dProf (t i) (β i) X (hβ i).1)|) / (s * n ^ 2) ≤ ε / 2 := by
      rw [mul_div_mul_left _ _ hs0.ne', Finset.sum_div]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hX2
      ring
    have h2 : 2 * J * (1 + (Z : ℝ) / J) ^ 2 * Ws / (s * n ^ 2) ≤ ε / 2 := by
      have hc := dispersion_coeff_le hJ1 hnJ hZ0 hZle
      have : 2 * J * (1 + (Z : ℝ) / J) ^ 2 * Ws / (s * n ^ 2) =
          2 * J * (1 + (Z : ℝ) / J) ^ 2 / n ^ 2 * (Ws / s) := by
        field_simp
      rw [this]
      exact (mul_le_mul_of_nonneg_right hc (div_nonneg hWs0 hs0.le)).trans hJε
    linarith
  · -- the row-norm bill
    refine le_trans (le_of_eq ?_) hk3
    field_simp

end Main

/-- **The backward shell bound** from the scalar filtered-jet comparison over a totally
imaginary Galois overfield `E` of `L` and the unshifted rational carry input. The prime cutoff
is raised to a mass-one cutoff (`Stage3g.exists_cutoff_sum_frobeniusWeight_eq_one`), Equation (4)
holds there (`finite_list_interval_bound`), and the BV cell randomization of Sections 4.6–4.7
(`backwardShellBound_of_finiteListBound`) concludes. -/
theorem backwardShellBound_of_comparison {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Field E] [NumberField E] [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ}
    {archReal : (ℝ → ℝ) → ℝ} (C : ScalarFilteredJetComparison L E K archReal)
    (hcar : CarryZeroInput archReal) : BackwardShellBound L := by
  obtain ⟨K₀, hK₀⟩ := Stage3g.exists_cutoff_sum_frobeniusWeight_eq_one (L := L)
  have hK : ∀ p : ℕ, p.Prime → max K K₀ < p →
      ∑ c : (L ≃ₐ[ℚ] L), Stage3g.frobeniusWeight L c p = 1 := fun p hp hlt =>
    hK₀ p hp (lt_of_le_of_lt (le_max_right K K₀) hlt)
  exact backwardShellBound_of_finiteListBound L hK (eq4Const_nonneg _)
    (finite_list_interval_bound (C.raise (le_max_left K K₀)) hcar)

end

end Shtukas.Stage3i
