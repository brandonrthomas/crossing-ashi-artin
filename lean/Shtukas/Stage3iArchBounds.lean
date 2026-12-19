module

public import Shtukas.Stage3iChainReplication

@[expose] public section

/-!
# Archimedean self and cross terms of a marked interval (Section 4.5)

For the marked interval `S = 1_{[t₀, t₀+β)}` on one label and its carry `D = D_X(e^t)` with
`A = e^{t₀}`:

* `|arch(S,S)| ≤ 2 e^{-t₀} β log(2/β)` from the gamma self term;
* `|arch(S, D - S)| ≤ 6 |G| e^{-t₀} β² log(2/β)` uniformly in `X`, from the negative pair kernels
  and the band tail `Stage3e.carry_band_tail` (`∫_{2A}^∞ D_∞(y) y^{-2} dy`), after the change of
  variables `y = e^t`;
* `0 ≤ sq(S,S) ≤ e^{-t₀} β`, `sq(S, D - S) = 0`, `0 ≤ mass(v) ≤ |G| e^{-t₀}` for `0 ≤ v ≤ D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter
open Shtukas.Tier1

noncomputable section

section Scalars

theorem one_sub_exp_neg_le {β : ℝ} : 1 - Real.exp (-β) ≤ β := by
  linarith [Real.add_one_le_exp (-β)]

theorem half_le_one_sub_exp_neg {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    β / 2 ≤ 1 - Real.exp (-β) := by
  have h1 : 1 + β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
  have h2 : Real.exp (-β) ≤ 1 / (1 + β) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : 1 / (1 + β) ≤ 1 - β / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem two_le_log_two_div {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8) : 2 ≤ Real.log (2 / β) := by
  have h16 : (16 : ℝ) ≤ 2 / β := by rw [le_div_iff₀ hβ]; linarith
  have hl : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have := Real.log_le_log (by norm_num) h16
  linarith [Real.log_two_gt_d9]

theorem exp_le_three_halves {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 8) : Real.exp β ≤ 3 / 2 := by
  refine (Real.exp_bound_div_one_sub_of_interval hβ (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

theorem harmonic_tail_le (N : ℕ) : ∑ m ∈ Finset.Icc 2 N, 1 / (m : ℝ) ≤ Real.log N := by
  rcases Nat.lt_or_ge N 1 with h | h
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    have : N = 0 := by omega
    simp [this]
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  rw [← Finset.sum_erase_add (Finset.Icc 1 N) _ (Finset.left_mem_Icc.mpr h)] at hh
  have he : (Finset.Icc 1 N).erase 1 = Finset.Icc 2 N := by
    ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [he] at hh
  simp only [Nat.cast_one, inv_one] at hh
  simp only [one_div]
  linarith

theorem euler_log_bound :
    0 < Real.eulerMascheroniConstant + Real.log (2 * Real.pi) ∧
      Real.eulerMascheroniConstant + Real.log (2 * Real.pi) ≤ 3 := by
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.eulerMascheroniConstant_lt_two_thirds
  have hp : 0 < Real.log (2 * Real.pi) :=
    Real.log_pos (by linarith [Real.pi_gt_three])
  have h8 : Real.log (2 * Real.pi) ≤ Real.log 8 :=
    Real.log_le_log (by positivity) (by linarith [Real.pi_lt_four])
  have hl : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  constructor <;> linarith

end Scalars

section CarryIntegral

open Stage3e in
/-- The carry vanishes on the gap `[A e^β, 2A)`. -/
theorem carry_gap {A β y : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβ' : β ≤ 1 / 8)
    (h1 : A * Real.exp β ≤ y) (h2 : y < 2 * A) :
    D_inf (slopeU A β) (slopeV A β) y = 0 := by
  have hy : 0 ≤ y := by nlinarith [Real.exp_pos β]
  have ht : y < 1 / slopeV A β := by
    have hv := slopeV_pos hA hβ
    rw [lt_div_iff₀ hv, slopeV]
    have := one_sub_exp_neg_le (β := β)
    rw [mul_div_assoc']
    rw [div_lt_one hA]
    nlinarith
  rcases carry_mem_zero_one (slopeU A β) (slopeV A β) y with h | h
  · exact h
  · exfalso
    obtain ⟨m, hm, hm1, hm2⟩ := (support_bands hA hβ hy ht).mp h
    rcases Nat.lt_or_ge m 2 with hm' | hm'
    · have : m = 1 := by omega
      subst this
      simp only [Nat.cast_one, one_mul] at hm2
      linarith
    · have : (2 : ℝ) ≤ m := by exact_mod_cast hm'
      nlinarith

open Stage3e in
theorem integrableOn_band_tail {A β : ℝ} (hA : 0 < A) :
    IntegrableOn (fun y => (D_inf (slopeU A β) (slopeV A β) y : ℝ) / y ^ 2) (Ioi (2 * A)) := by
  have hi := (invSq_tail (show 0 < 2 * A by linarith)).1
  refine hi.mono' ?_ ?_
  · exact ((measurable_from_top.comp (carry_meas _ _)).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := by simp only [Set.mem_Ioi] at hy; linarith
    rw [Real.norm_eq_abs, invSq, abs_div, abs_of_pos (by positivity : 0 < y ^ 2)]
    rcases carry_mem_zero_one (slopeU A β) (slopeV A β) y with h | h <;> simp [h];
      positivity

open Stage3e in
/-- The band tail in log-frequency: `∫_{e^t ≥ 2A} e^{-t} D_∞(e^t) dt ≤ slopeV (1 + log (2/β))`,
via `carry_band_tail`. -/
theorem lintegral_band_tail {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβ' : β ≤ 1 / 8) :
    ∫⁻ t in Ici (Real.log (2 * A)),
        ENNReal.ofReal (Real.exp (-t) * (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ)) ≤
      ENNReal.ofReal (slopeV A β * (1 + Real.log (2 / β))) := by
  have h2A : (0 : ℝ) < 2 * A := by linarith
  have himg : Real.exp '' Ici (Real.log (2 * A)) = Ici (2 * A) := by
    rw [Real.image_exp_Ici, Real.exp_log h2A]
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.exp) (f' := Real.exp)
    (s := Ici (Real.log (2 * A))) measurableSet_Ici
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y => ENNReal.ofReal ((D_inf (slopeU A β) (slopeV A β) y : ℝ) / y ^ 2))
  rw [himg] at hcv
  have hfun : ∀ t, ENNReal.ofReal |Real.exp t| *
      ENNReal.ofReal ((D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ) / Real.exp t ^ 2) =
      ENNReal.ofReal (Real.exp (-t) * (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ)) := by
    intro t
    rw [abs_of_pos (Real.exp_pos t), ← ENNReal.ofReal_mul (Real.exp_pos t).le]
    congr 1
    rw [Real.exp_neg]
    field_simp
  simp only [hfun] at hcv
  rw [← hcv]
  have hint := integrableOn_band_tail (β := β) hA
  have hint' : IntegrableOn (fun y => (D_inf (slopeU A β) (slopeV A β) y : ℝ) / y ^ 2)
      (Ici (2 * A)) := by
    rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]; exact hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint']
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_Ici_eq_integral_Ioi]
    refine (carry_band_tail hA hβ hβ').trans ?_
    apply mul_le_mul_of_nonneg_left _ (slopeV_pos hA hβ).le
    have hN : ((⌊1 / (1 - Real.exp (-β))⌋₊ : ℕ) : ℝ) ≤ 2 / β := by
      have h1 := half_le_one_sub_exp_neg hβ.le (by linarith)
      have h0 : 0 < 1 - Real.exp (-β) := by linarith
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [div_le_div_iff₀ h0 hβ]
      linarith
    have := harmonic_tail_le ⌊1 / (1 - Real.exp (-β))⌋₊
    have hlog : Real.log (⌊1 / (1 - Real.exp (-β))⌋₊ : ℝ) ≤ Real.log (2 / β) := by
      rcases Nat.eq_zero_or_pos ⌊1 / (1 - Real.exp (-β))⌋₊ with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
      · exact Real.log_le_log (by exact_mod_cast h0) hN
    linarith
  · refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := by simp only [Set.mem_Ici] at hy; linarith
    rcases carry_mem_zero_one (slopeU A β) (slopeV A β) y with h | h <;> simp [h];
      positivity

open Stage3e in
/-- `∫ 3 e^{-t} D_∞(e^t) dt ≤ 3 e^{-t₀} β + 3 slopeV (1 + log (2/β))`, `A = e^{t₀}`. -/
theorem lintegral_carry_le {t₀ β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8) :
    ∫⁻ t, ENNReal.ofReal (3 * (Real.exp (-t) *
        (D_inf (slopeU (Real.exp t₀) β) (slopeV (Real.exp t₀) β) (Real.exp t) : ℝ))) ≤
      ENNReal.ofReal (3 * (Real.exp (-t₀) * β) +
        3 * (slopeV (Real.exp t₀) β * (1 + Real.log (2 / β)))) := by
  set A := Real.exp t₀ with hAdef
  have hA : 0 < A := Real.exp_pos t₀
  have hpt : ∀ t, ENNReal.ofReal (3 * (Real.exp (-t) *
      (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ))) ≤
      (Ico t₀ (t₀ + β)).indicator (fun _ => ENNReal.ofReal (3 * Real.exp (-t₀))) t +
      (Ici (Real.log (2 * A))).indicator (fun t => ENNReal.ofReal (3 * (Real.exp (-t) *
        (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ)))) t := by
    intro t
    rcases carry_mem_zero_one (slopeU A β) (slopeV A β) (Real.exp t) with h | h
    · simp [h]
    have hge : A ≤ Real.exp t := by
      by_contra hlt
      rw [carry_before hA hβ ⟨(Real.exp_pos t).le, not_le.mp hlt⟩] at h
      exact absurd h (by norm_num)
    have ht₀ : t₀ ≤ t := by rw [hAdef, Real.exp_le_exp] at hge; exact hge
    by_cases h1 : Real.exp t < A * Real.exp β
    · have hmem : t ∈ Ico t₀ (t₀ + β) := by
        refine ⟨ht₀, ?_⟩
        rw [hAdef, ← Real.exp_add, Real.exp_lt_exp] at h1; exact h1
      rw [indicator_of_mem hmem]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      rw [h, Int.cast_one, mul_one]
      have : Real.exp (-t) ≤ Real.exp (-t₀) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · by_cases h2 : Real.exp t < 2 * A
      · rw [carry_gap hA hβ hβ' (not_lt.mp h1) h2] at h
        exact absurd h (by norm_num)
      · have hmem : t ∈ Ici (Real.log (2 * A)) := by
          show Real.log (2 * A) ≤ t
          rw [Real.log_le_iff_le_exp (by linarith)]; exact not_lt.mp h2
        rw [indicator_of_mem hmem]
        exact le_add_left le_rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ico),
    lintegral_indicator measurableSet_Ico, lintegral_indicator measurableSet_Ici,
    setLIntegral_const, Real.volume_Ico]
  have h3 : ∀ t, ENNReal.ofReal (3 * (Real.exp (-t) *
      (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ))) = ENNReal.ofReal 3 *
      ENNReal.ofReal (Real.exp (-t) * (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ)) :=
    fun t => ENNReal.ofReal_mul (by norm_num)
  simp only [h3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hv := slopeV_pos hA hβ
  have hl : 0 ≤ Real.log (2 / β) := by linarith [two_le_log_two_div hβ hβ']
  calc ENNReal.ofReal (3 * Real.exp (-t₀)) * ENNReal.ofReal (t₀ + β - t₀) +
        ENNReal.ofReal 3 * ∫⁻ t in Ici (Real.log (2 * A)), ENNReal.ofReal (Real.exp (-t) *
          (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ))
      ≤ ENNReal.ofReal (3 * Real.exp (-t₀)) * ENNReal.ofReal (t₀ + β - t₀) +
        ENNReal.ofReal 3 * ENNReal.ofReal (slopeV A β * (1 + Real.log (2 / β))) := by
        gcongr
        exact lintegral_band_tail hA hβ hβ'
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith))
            (mul_nonneg (by norm_num) (mul_nonneg hv.le (by linarith)))]
        congr 1; ring

end CarryIntegral

section Interval

/-- The marked interval `[t₀, t₀ + β)` on the label `g₀`. -/
def sProf {G : Type} (g₀ : G) (t₀ β : ℝ) : Adm G :=
  ⟨intervalProf g₀ t₀ β, intervalProf_mem g₀ t₀ β⟩

/-- The rational carry of `[e^{t₀}, e^{t₀ + β})` cut at `X`, on every label. -/
def dProf {G : Type} (t₀ β X : ℝ) (hβ : 0 < β) : Adm G :=
  ⟨carryProf (Real.exp t₀) β X, carryProf_mem (Real.exp_pos t₀) hβ⟩

theorem sProf_step {G : Type} (g₀ : G) (t₀ β : ℝ) : IsStep (sProf g₀ t₀ β).1 :=
  intervalProf_step g₀ t₀ β

theorem dProf_step {G : Type} (t₀ β X : ℝ) (hβ : 0 < β) : IsStep (dProf (G := G) t₀ β X hβ).1 :=
  carryProf_step (Real.exp_pos t₀) hβ X

variable {G : Type} [Fintype G]

theorem integral_Ico_indicator_one (a β : ℝ) (hβ : 0 ≤ β) :
    ∫ t, (Ico a (a + β)).indicator (fun _ => (1 : ℝ)) t = β := by
  have : (fun t => (Ico a (a + β)).indicator (fun _ => (1 : ℝ)) t) =
      (Ico a (a + β)).indicator 1 := rfl
  rw [this, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith)]
  ring

theorem width_sProf (g₀ : G) (t₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : width (sProf g₀ t₀ β) = β := by
  classical
  rw [width_apply, Finset.sum_eq_single g₀]
  · show ∫ t, intervalProf g₀ t₀ β g₀ t = β
    simp only [intervalProf, ↓reduceIte]
    convert integral_Ico_indicator_one t₀ β hβ
  · intro g _ hg
    show ∫ t, intervalProf g₀ t₀ β g t = 0
    simp [intervalProf, hg]
  · simp

omit [Fintype G] in
theorem sProf_values (g₀ : G) (t₀ β : ℝ) (g : G) (t : ℝ) :
    (sProf g₀ t₀ β).1 g t = 0 ∨ (sProf g₀ t₀ β).1 g t = 1 :=
  intervalProf_values g₀ t₀ β g t

omit [Fintype G] in
theorem dProf_values (t₀ β X : ℝ) (hβ : 0 < β) (g : G) (t : ℝ) :
    (dProf (G := G) t₀ β X hβ).1 g t = 0 ∨ (dProf (G := G) t₀ β X hβ).1 g t = 1 :=
  carryQ_values _ _ _ t

omit [Fintype G] in
theorem sProf_le_dProf (g₀ : G) {t₀ β X : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8)
    (hX : Real.exp t₀ * Real.exp β ≤ X) (g : G) (t : ℝ) :
    (sProf g₀ t₀ β).1 g t ≤ (dProf (G := G) t₀ β X hβ).1 g t :=
  intervalProf_le_carry hβ hβ' hX g t

omit [Fintype G] in
theorem dProf_of_lt {t₀ β X : ℝ} (hβ : 0 < β) {g : G} {t : ℝ} (ht : t < t₀) :
    (dProf (G := G) t₀ β X hβ).1 g t = 0 :=
  carryQ_of_lt (Real.exp_pos t₀) hβ (by rwa [Real.log_exp])

/-- `0 ≤ mass v ≤ |G| e^{-t₀}` for every `0 ≤ v ≤ D`. -/
theorem mass_le_of_le_dProf {t₀ β X : ℝ} (hβ : 0 < β) (v : Adm G) (h0 : ∀ g t, 0 ≤ v.1 g t)
    (hv : ∀ g t, v.1 g t ≤ (dProf (G := G) t₀ β X hβ).1 g t) :
    0 ≤ mass v ∧ mass v ≤ Fintype.card G * Real.exp (-t₀) := by
  have hD1 : ∀ g t, (dProf (G := G) t₀ β X hβ).1 g t ≤ 1 := fun g t => by
    rcases dProf_values t₀ β X hβ g t with h | h <;> rw [h]; norm_num
  have hint : Integrable (fun t => (Ici t₀).indicator (fun t => Real.exp (-t)) t) := by
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      ← restrict_Ioi_eq_restrict_Ici]
    exact integrableOn_exp_neg_Ioi t₀
  have hval : ∫ t, (Ici t₀).indicator (fun t => Real.exp (-t)) t = Real.exp (-t₀) := by
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi]
  rw [mass_apply]
  constructor
  · exact Finset.sum_nonneg fun g _ =>
      integral_nonneg fun t => mul_nonneg (h0 g t) (Real.exp_pos _).le
  · have : ∀ g, ∫ t, v.1 g t * Real.exp (-t) ≤ Real.exp (-t₀) := fun g => by
      rw [← hval]
      refine integral_mono ((adm_isAdm v).integrable_exp g) hint fun t => ?_
      by_cases ht : t₀ ≤ t
      · rw [indicator_of_mem (show t ∈ Ici t₀ from ht)]
        have := (hv g t).trans (hD1 g t)
        nlinarith [Real.exp_pos (-t)]
      · rw [indicator_of_notMem (show t ∉ Ici t₀ from ht)]
        have h1 := hv g t
        rw [dProf_of_lt hβ (not_le.mp ht)] at h1
        have : v.1 g t = 0 := le_antisymm h1 (h0 g t)
        rw [this, zero_mul]
    calc ∑ g, ∫ t, v.1 g t * Real.exp (-t) ≤ ∑ _g : G, Real.exp (-t₀) :=
          Finset.sum_le_sum fun g _ => this g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sqForm_sProf (g₀ : G) (t₀ β : ℝ) :
    sqForm (sProf g₀ t₀ β) (sProf g₀ t₀ β) = mass (sProf g₀ t₀ β) := by
  rw [sqForm_apply, mass_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1; funext t
  rcases sProf_values g₀ t₀ β g t with h | h <;> rw [h] <;> ring

theorem mass_sProf_bounds (g₀ : G) (t₀ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ mass (sProf g₀ t₀ β) ∧ mass (sProf g₀ t₀ β) ≤ Real.exp (-t₀) * β := by
  have h01 := sProf_values g₀ t₀ β
  rw [mass_apply]
  constructor
  · exact Finset.sum_nonneg fun g _ => integral_nonneg fun t => by
      rcases h01 g t with h | h <;> rw [h] <;> positivity
  · have hw : ∑ g, ∫ t, (sProf g₀ t₀ β).1 g t * Real.exp (-t) ≤
        Real.exp (-t₀) * width (sProf g₀ t₀ β) := by
      rw [width_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      rw [← integral_const_mul]
      refine integral_mono ((adm_isAdm (sProf g₀ t₀ β)).integrable_exp g)
        (((adm_isAdm (sProf g₀ t₀ β)).integrable g).const_mul _) fun t => ?_
      rcases h01 g t with h | h
      · rw [h]; simp
      · rw [h]
        have ht : t₀ ≤ t := (intervalProf_eq_one.mp h).2.1
        simp only [one_mul, mul_one]
        exact Real.exp_le_exp.mpr (by linarith)
    rwa [width_sProf g₀ t₀ hβ] at hw

theorem sqForm_cross (g₀ : G) {t₀ β X : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8)
    (hX : Real.exp t₀ * Real.exp β ≤ X) :
    sqForm (sProf g₀ t₀ β) (dProf t₀ β X hβ - sProf g₀ t₀ β) = 0 := by
  rw [sqForm_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [← integral_zero ℝ ℝ]
  congr 1; funext t
  show (sProf g₀ t₀ β).1 g t * ((dProf t₀ β X hβ).1 g t - (sProf g₀ t₀ β).1 g t) *
    Real.exp (-t) = 0
  rcases sProf_values g₀ t₀ β g t with h | h
  · rw [h]; ring
  · have hle := sProf_le_dProf g₀ hβ hβ' hX g t
    rw [h] at hle
    have hD : (dProf (G := G) t₀ β X hβ).1 g t = 1 := by
      rcases dProf_values t₀ β X hβ g t with h' | h' <;> [linarith; exact h']
    rw [h, hD]; ring

end Interval

section ArchTerms

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}
  (C : ScalarFilteredJetComparison L E K archReal)

omit [IsGalois ℚ E] in
/-- Gamma self term: `|arch(S,S)| ≤ 2 e^{-t₀} β log(2/β)`. -/
theorem arch_self_bound (g₀ : E ≃ₐ[ℚ] E) (t₀ : ℝ) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8) :
    |C.arch (sProf g₀ t₀ β) (sProf g₀ t₀ β)| ≤
      2 * Real.exp (-t₀) * β * Real.log (2 / β) := by
  have h := C.arch_interval g₀ t₀ β hβ hβ'
  change 2 * C.arch (sProf g₀ t₀ β) (sProf g₀ t₀ β) = _ at h
  set x := 1 - Real.exp (-β) with hx
  set c := Real.eulerMascheroniConstant + Real.log (2 * Real.pi)
  obtain ⟨hc0, hc3⟩ := euler_log_bound
  have hx1 : x ≤ β := one_sub_exp_neg_le
  have hx2 : β / 2 ≤ x := half_le_one_sub_exp_neg hβ.le (by linarith)
  have he0 : 0 < Real.exp (-β) := Real.exp_pos _
  have he1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL := two_le_log_two_div hβ hβ'
  have hxpos : 0 < x := by linarith
  have hlogx : Real.log x ≤ 0 := Real.log_nonpos hxpos.le (by linarith)
  have hlogx' : -Real.log (2 / β) ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx2
    rwa [show β / 2 = (2 / β)⁻¹ by rw [inv_div], Real.log_inv] at this
  have hxl1 : -(β * Real.log (2 / β)) ≤ x * Real.log x := by
    have h1 : x * (-Real.log (2 / β)) ≤ x * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx' hxpos.le
    have h2 : β * Real.log (2 / β) ≥ x * Real.log (2 / β) :=
      mul_le_mul_of_nonneg_right hx1 (by linarith)
    linarith
  have hxl2 : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxpos.le hlogx
  have hbe : β * Real.exp (-β) ≤ β := by nlinarith
  have hbe0 : 0 ≤ β * Real.exp (-β) := by positivity
  have hcx : c * x ≤ 3 * β := by nlinarith
  have hcx0 : 0 ≤ c * x := by positivity
  have hΦ : |-c * x + β * Real.exp (-β) - x * Real.log x| ≤ 3 * β * Real.log (2 / β) := by
    rw [abs_le]; constructor <;> nlinarith
  have het := Real.exp_pos (-t₀)
  have : |C.arch (sProf g₀ t₀ β) (sProf g₀ t₀ β)| =
      Real.exp (-t₀) * |-c * x + β * Real.exp (-β) - x * Real.log x| / 2 := by
    rw [← abs_of_pos het, ← abs_mul, ← h, abs_mul]; norm_num
  rw [this]
  have := mul_le_mul_of_nonneg_left hΦ het.le
  nlinarith [Real.exp_pos (-t₀)]

open Stage3e in
omit [IsGalois ℚ E] in
/-- **Archimedean cross kernel**: `|arch(S, D_X - S)| ≤ 6 |G| e^{-t₀} β² log(2/β)`, uniformly in
the cutoff `X`. -/
theorem arch_cross_bound (g₀ : E ≃ₐ[ℚ] E) {t₀ β X : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8)
    (hX : Real.exp t₀ * Real.exp β ≤ X) :
    |C.arch (sProf g₀ t₀ β) (dProf t₀ β X hβ - sProf g₀ t₀ β)| ≤
      6 * Fintype.card (E ≃ₐ[ℚ] E) * Real.exp (-t₀) * β ^ 2 * Real.log (2 / β) := by
  classical
  set S : Adm (E ≃ₐ[ℚ] E) := sProf g₀ t₀ β with hSdef
  set D : Adm (E ≃ₐ[ℚ] E) := dProf t₀ β X hβ with hDdef
  set A := Real.exp t₀ with hAdef
  have hA : 0 < A := Real.exp_pos t₀
  have hle : ∀ g t, S.1 g t ≤ D.1 g t := sProf_le_dProf g₀ hβ hβ' hX
  have hS01 : ∀ g t, S.1 g t = 0 ∨ S.1 g t = 1 := sProf_values g₀ t₀ β
  have hD01 : ∀ g t, D.1 g t = 0 ∨ D.1 g t = 1 := dProf_values (G := E ≃ₐ[ℚ] E) t₀ β X hβ
  have hDS : ∀ g t, S.1 g t = 1 → D.1 g t = 1 := fun g t h => by
    have := hle g t; rw [h] at this
    rcases hD01 g t with h' | h' <;> [linarith; exact h']
  have hu : ∀ g t, 0 ≤ S.1 g t := fun g t => by
    rcases hS01 g t with h | h <;> rw [h]; norm_num
  have hv : ∀ g t, 0 ≤ (D - S).1 g t := fun g t => sub_nonneg.mpr (hle g t)
  have hv01 : ∀ g t, (D - S).1 g t = 0 ∨ (D - S).1 g t = 1 := fun g t => by
    show D.1 g t - S.1 g t = 0 ∨ D.1 g t - S.1 g t = 1
    rcases hS01 g t with h | h
    · rcases hD01 g t with h' | h' <;> simp [h, h']
    · simp [h, hDS g t h]
  have huv : ∀ g t, S.1 g t * (D - S).1 g t = 0 := fun g t => by
    show S.1 g t * (D.1 g t - S.1 g t) = 0
    rcases hS01 g t with h | h
    · rw [h]; ring
    · rw [h, hDS g t h]; ring
  have hcross := C.arch_cross S (D - S) (sProf_step g₀ t₀ β)
    ((dProf_step t₀ β X hβ).sub (sProf_step g₀ t₀ β)) hu hv huv
  set Kf : ℝ → ℝ := fun t => 3 * (Real.exp (-t) *
    (D_inf (slopeU A β) (slopeV A β) (Real.exp t) : ℝ)) with hKf
  have hK0 : ∀ t, 0 ≤ Kf t := fun t => by
    simp only [hKf]
    rcases carry_mem_zero_one (slopeU A β) (slopeV A β) (Real.exp t) with h | h <;>
      rw [h] <;> positivity
  have hpt : ∀ g g' s t, ENNReal.ofReal (S.1 g s * (D - S).1 g' t * archKernel (g = g') s t) ≤
      ENNReal.ofReal (S.1 g s) * ENNReal.ofReal (Kf t) := by
    intro g g' s t
    rw [← ENNReal.ofReal_mul (hu g s)]
    apply ENNReal.ofReal_le_ofReal
    rcases hS01 g s with h | h
    · rw [h]; simp
    obtain ⟨hg, hs⟩ := intervalProf_eq_one.mp h
    rw [h, one_mul, one_mul]
    rcases hv01 g' t with hv0 | hv1
    · rw [hv0, zero_mul]; exact hK0 t
    rw [hv1, one_mul]
    have hS0 : S.1 g' t = 0 := by
      rcases hS01 g' t with h' | h'
      · exact h'
      · exfalso; change D.1 g' t - S.1 g' t = 1 at hv1; rw [h', hDS g' t h'] at hv1; norm_num at hv1
    have hD1 : D.1 g' t = 1 := by
      change D.1 g' t - S.1 g' t = 1 at hv1; rw [hS0] at hv1; linarith
    have hinf : D_inf (slopeU A β) (slopeV A β) (Real.exp t) = 1 := by
      change ((D_X (slopeU A β) (slopeV A β) X (Real.exp t) : ℤ) : ℝ) = 1 at hD1
      unfold D_X at hD1
      split_ifs at hD1
      · exact_mod_cast hD1
      · norm_num at hD1
    simp only [hKf, hinf, Int.cast_one, mul_one]
    have hes := Real.exp_pos s
    have het := Real.exp_pos t
    have hk2 : 1 / (2 * (Real.exp s + Real.exp t)) ≤ Real.exp (-t) / 2 := by
      rw [Real.exp_neg, div_le_div_iff₀ (by positivity) (by norm_num)]
      field_simp
      nlinarith
    unfold archKernel
    split_ifs with hgg
    · -- the same label: the carry lies beyond `2A`
      have hnot : t ∉ Ico t₀ (t₀ + β) := fun ht => by
        have : S.1 g' t = 1 := intervalProf_eq_one.mpr ⟨hgg ▸ hg, ht⟩
        rw [hS0] at this; norm_num at this
      have hge : A ≤ Real.exp t := by
        by_contra hlt
        rw [carry_before hA hβ ⟨het.le, not_le.mp hlt⟩] at hinf
        exact absurd hinf (by norm_num)
      have h2A : 2 * A ≤ Real.exp t := by
        by_contra h2
        by_cases h1 : Real.exp t < A * Real.exp β
        · apply hnot
          refine ⟨?_, ?_⟩
          · rw [hAdef, Real.exp_le_exp] at hge; exact hge
          · rw [hAdef, ← Real.exp_add, Real.exp_lt_exp] at h1; exact h1
        · rw [carry_gap hA hβ hβ' (not_lt.mp h1) (not_le.mp h2)] at hinf
          exact absurd hinf (by norm_num)
      have hsA : Real.exp s < A * Real.exp β := by
        rw [hAdef, ← Real.exp_add]; exact Real.exp_lt_exp.mpr hs.2
      have h32 := exp_le_three_halves hβ.le hβ'
      have hgap : Real.exp t / 4 ≤ |Real.exp s - Real.exp t| := by
        rw [abs_sub_comm, abs_of_pos (by nlinarith)]
        nlinarith
      have hk1 : 1 / (2 * |Real.exp s - Real.exp t|) ≤ 2 * Real.exp (-t) := by
        rw [Real.exp_neg, div_le_iff₀ (mul_pos two_pos (lt_of_lt_of_le (by positivity) hgap))]
        have : 1 ≤ 2 * (Real.exp t)⁻¹ * (2 * (Real.exp t / 4)) := by
          field_simp; norm_num
        nlinarith [inv_pos.mpr het]
      nlinarith [Real.exp_pos (-t)]
    · have := Real.exp_pos (-t)
      linarith
  have hS_int : ∑ g, ∫⁻ s, ENNReal.ofReal (S.1 g s) = ENNReal.ofReal β := by
    rw [Finset.sum_eq_single g₀]
    · have : (fun s => ENNReal.ofReal (S.1 g₀ s)) =
          (Ico t₀ (t₀ + β)).indicator 1 := by
        funext s
        show ENNReal.ofReal (intervalProf g₀ t₀ β g₀ s) = _
        simp only [intervalProf, ↓reduceIte]
        by_cases hs : s ∈ Ico t₀ (t₀ + β) <;> simp [hs]
      rw [this, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
      congr 1; ring
    · intro g _ hg
      have : (fun s => ENNReal.ofReal (S.1 g s)) = fun _ => 0 := by
        funext s
        show ENNReal.ofReal (intervalProf g₀ t₀ β g s) = 0
        simp [intervalProf, hg]
      rw [this, lintegral_zero]
    · simp
  have hsum : ∑ g, ∑ g', ∫⁻ s, ∫⁻ t,
      ENNReal.ofReal (S.1 g s * (D - S).1 g' t * archKernel (g = g') s t) ≤
      (Fintype.card (E ≃ₐ[ℚ] E) : ENNReal) * (ENNReal.ofReal β * ∫⁻ t, ENNReal.ofReal (Kf t)) := by
    calc ∑ g, ∑ g', ∫⁻ s, ∫⁻ t,
          ENNReal.ofReal (S.1 g s * (D - S).1 g' t * archKernel (g = g') s t)
        ≤ ∑ g, ∑ _g' : E ≃ₐ[ℚ] E,
            (∫⁻ s, ENNReal.ofReal (S.1 g s)) * ∫⁻ t, ENNReal.ofReal (Kf t) := by
          refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun g' _ => ?_
          calc ∫⁻ s, ∫⁻ t, ENNReal.ofReal (S.1 g s * (D - S).1 g' t * archKernel (g = g') s t)
              ≤ ∫⁻ s, ∫⁻ t, ENNReal.ofReal (S.1 g s) * ENNReal.ofReal (Kf t) :=
                lintegral_mono fun s => lintegral_mono fun t => hpt g g' s t
            _ = ∫⁻ s, ENNReal.ofReal (S.1 g s) * ∫⁻ t, ENNReal.ofReal (Kf t) := by
                congr 1; funext s; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = _ := lintegral_mul_const _
                (ENNReal.measurable_ofReal.comp ((adm_isAdm S).1 g))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul, hS_int]
  have hKint := lintegral_carry_le (t₀ := t₀) hβ hβ'
  have hv0 := slopeV_pos hA hβ
  have hL := two_le_log_two_div hβ hβ'
  set B := 3 * (Real.exp (-t₀) * β) + 3 * (slopeV A β * (1 + Real.log (2 / β))) with hB
  have hB0 : 0 ≤ B := by positivity
  have htot : ENNReal.ofReal |C.arch S (D - S)| ≤
      ENNReal.ofReal (Fintype.card (E ≃ₐ[ℚ] E) * (β * B)) := by
    refine hcross.trans (hsum.trans ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_natCast]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at htot
  refine htot.trans ?_
  have hsv : slopeV A β ≤ β * Real.exp (-t₀) := by
    rw [slopeV, hAdef, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_right one_sub_exp_neg_le (Real.exp_pos _).le
  have hcard : (0 : ℝ) ≤ Fintype.card (E ≃ₐ[ℚ] E) := Nat.cast_nonneg _
  have het := Real.exp_pos (-t₀)
  have hB' : B ≤ 6 * Real.exp (-t₀) * β * Real.log (2 / β) := by
    rw [hB]
    have h1 : slopeV A β * (1 + Real.log (2 / β)) ≤
        β * Real.exp (-t₀) * (1 + Real.log (2 / β)) :=
      mul_le_mul_of_nonneg_right hsv (by linarith)
    nlinarith
  calc (Fintype.card (E ≃ₐ[ℚ] E) : ℝ) * (β * B)
      ≤ Fintype.card (E ≃ₐ[ℚ] E) * (β * (6 * Real.exp (-t₀) * β * Real.log (2 / β))) := by
        gcongr
    _ = _ := by ring

end ArchTerms

end

end Shtukas.Stage3i
