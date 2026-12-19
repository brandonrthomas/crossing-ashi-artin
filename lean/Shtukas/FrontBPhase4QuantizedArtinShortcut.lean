module

public import Shtukas.FrontBPhase4ResiduePairing
public import Shtukas.FrontBPhase4CellAveraging
public import Shtukas.FrontBQuantizedThreshold
public import Shtukas.FrontBExplicitFormula

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace Shtukas.FrontB.Phase4

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

/-! ### Prime powers at least three -/

/-- The undamped correlation, restricted to an arbitrary set of exponents. -/
noncomputable def correlationPowers (sh : G → ℕ → ℝ) (K₀ : ℕ) (T : ℝ)
    (J : ℕ → Prop) (f : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊Real.exp T⌋₊ with p.Prime ∧ K₀ < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊ with J j,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * f (c ^ j * τ) u * Real.exp (-u)

theorem primeCorrelation_split (K₀ : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    primeCorrelation sh K₀ T f = correlationPowers sh K₀ T (· ≤ 2) f +
      correlationPowers sh K₀ T (3 ≤ ·) f := by
  unfold primeCorrelation dampedCorrelation correlationPowers
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Finset.Icc 1 ⌊T / Real.log ↑p⌋₊).filter (3 ≤ ·) =
    (Finset.Icc 1 ⌊T / Real.log ↑p⌋₊).filter (fun j => ¬ j ≤ 2) from Finset.filter_congr (fun j _ => by omega),
    Finset.sum_filter_add_sum_filter_not]

noncomputable def ratio (p : ℕ) : ℝ := Real.exp (-Real.log p / 2)

/-- `log p * p^(-3/2)/(1-p^(-1/2))` on primes and zero elsewhere. -/
noncomputable def cubeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log p * ratio p ^ 3 / (1 - ratio p) else 0

noncomputable def C₃ : ℝ := ∑' p, cubeWeight p

private theorem ratio_eq_rpow {p : ℕ} (hp : p.Prime) : ratio p = (p : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p), ratio]
  congr 1
  ring

theorem cubeWeight_eq_rpow {p : ℕ} (hp : p.Prime) : cubeWeight p =
    Real.log p * (p : ℝ) ^ (-(3 / 2) : ℝ) / (1 - (p : ℝ) ^ (-(1 / 2) : ℝ)) := by
  rw [cubeWeight, ite_eq_left hp, ratio_eq_rpow hp, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

private theorem ratio_le {p : ℕ} (hp : p.Prime) : ratio p ≤ 3 / 4 := by
  have h : ratio p ^ 2 = (p : ℝ)⁻¹ := by
    rw [ratio_eq_rpow hp, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h' : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp'
  have hr : 0 ≤ ratio p := (Real.exp_pos _).le
  nlinarith [sq_nonneg (ratio p - 3 / 4)]

/-- An elementary `p^(-5/4)` majorant suffices for the summability. -/
theorem cubeWeight_summable : Summable cubeWeight := by
  apply Summable.of_nonneg_of_le (g := cubeWeight) (f := fun n : ℕ => 16 * (n : ℝ) ^ (-(5 / 4) : ℝ))
  · intro p
    unfold cubeWeight
    split_ifs with hp
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      exact div_nonneg (mul_nonneg (Real.log_nonneg hp') (by unfold ratio; positivity))
        (by linarith [ratio_le hp])
    · exact le_rfl
  · intro p
    unfold cubeWeight
    split_ifs with hp
    · have h2 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hlog := Real.log_le_rpow_div h2.le (ε := 1 / 4) (by norm_num)
      have hr : 0 ≤ ratio p ^ 3 := by unfold ratio; positivity
      apply (div_le_iff₀ (show 0 < 1 - ratio p by linarith [ratio_le hp])).mpr
      calc Real.log p * ratio p ^ 3 ≤ ((p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) * ratio p ^ 3 :=
            mul_le_mul_of_nonneg_right hlog hr
        _ = 4 * (p : ℝ) ^ (-(5 / 4) : ℝ) := by
          rw [ratio_eq_rpow hp, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
          rw [show ((p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) * (p : ℝ) ^ (-(1 / 2) * (↑(3 : ℕ) : ℝ)) =
              4 * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(1 / 2) * (↑(3 : ℕ) : ℝ))) by ring,
            ← Real.rpow_add h2]
          norm_num
        _ ≤ _ := by
          calc 4 * (p : ℝ) ^ (-(5 / 4) : ℝ) = 16 * (p : ℝ) ^ (-(5 / 4) : ℝ) * (1 / 4) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ratio_le hp]) (by positivity)
    · positivity
  · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 16

theorem cubeWeight_nonneg (p : ℕ) : 0 ≤ cubeWeight p := by
  unfold cubeWeight
  split_ifs with hp
  · exact div_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
      (by unfold ratio; positivity)) (by linarith [ratio_le hp])
  · exact le_rfl

private theorem sum_powers_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 3 ≤ j) : ∑ j ∈ S, r ^ j ≤ r ^ 3 / (1 - r) := by
  have hg := summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr] : ‖r‖ < 1)
  let f := fun k : ℕ => r ^ (k + 3)
  have hf : f = fun k => r ^ k * r ^ 3 := funext fun k => pow_add _ _ _
  have hsum := (show Summable f by rw [hf]; exact hg.mul_right _).sum_le_tsum (f := f)
    (S.image (· - 3)) (fun j _ => pow_nonneg hr _)
  rw [Finset.sum_image (fun x hx y hy he => by
    have hx' := hS x hx
    have hy' := hS y hy
    change x - 3 = y - 3 at he
    omega), show (∑' i, f i) = ∑' i : ℕ, r ^ i * r ^ 3 by rw [hf],
    tsum_mul_right, tsum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr]),
    ← div_eq_inv_mul] at hsum
  change ∑ j ∈ S, r ^ (j - 3 + 3) ≤ _ at hsum
  refine le_trans (le_of_eq ?_) hsum
  exact Finset.sum_congr rfl fun j hj => by rw [Nat.sub_add_cancel (hS j hj)]

/-- Measurability, a globally integrable square, and zero extension of `[0,T]`. -/
def SupportedL2 (T : ℝ) (F : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (F τ) ∧ Integrable (fun u => F τ u ^ 2) ∧
    ∀ u, u ∉ Set.Icc 0 T → F τ u = 0

omit [Group G] [Fintype G] in
private theorem boundedMeas_of_supportedBV {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ}
    (hF : SupportedBV T F) (τ : G) : BoundedMeas (F τ) := by
  obtain ⟨hm, hb, hs⟩ := hF τ
  refine ⟨hm, ‖F τ 0‖ + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc 0 T
  · have h := hb.dist_le hu (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩)
    rw [dist_eq_norm] at h
    calc ‖F τ u‖ = ‖F τ u - F τ 0 + F τ 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · rw [hs u hu, norm_zero]
    positivity

omit [Group G] [Fintype G] in
theorem supportedBV_to_L2 {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ}
    (hF : SupportedBV T F) : SupportedL2 T F := by
  intro τ
  obtain ⟨hm, _, hs⟩ := hF τ
  have hb' := boundedMeas_of_supportedBV hT hF τ
  have hi : IntegrableOn (fun u => F τ u ^ 2) (Set.Icc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (by simpa only [sq] using (hb'.mul hb').intervalIntegrable hT)
  refine ⟨hm, ?_, hs⟩
  have he : (Set.Icc (0 : ℝ) T).indicator (fun u => F τ u ^ 2) = fun u => F τ u ^ 2 := by
    ext u
    by_cases hu : u ∈ Set.Icc 0 T <;> simp [Set.indicator, hu, hs]
  exact he ▸ (integrable_indicator_iff measurableSet_Icc).mpr hi

omit [Group G] [Fintype G] in
private theorem energy_eq_global {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : SupportedL2 T F) (τ : G) :
    (∫ u in (0 : ℝ)..T, F τ u ^ 2) = ∫ u : ℝ, F τ u ^ 2 := by
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  congr 1
  funext u
  by_cases hu : u ∈ Set.Icc 0 T <;> simp [Set.indicator, hu, (hF τ).2.2]

omit [Group G] [Fintype G] in
private theorem shifted_interval_le {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : SupportedL2 T F)
    (τ σ : G) (d : ℝ) :
    |∫ u in (0 : ℝ)..T, F τ (u - d) * F σ u| ≤
      ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + (∫ u in (0 : ℝ)..T, F σ u ^ 2)) / 2 := by
  let H : ℝ → ℝ := fun u => (F τ (u - d) ^ 2 + F σ u ^ 2) / 2
  have hH : Integrable H := ((hF τ).2.1.comp_sub_right d |>.add (hF σ).2.1).div_const _
  have hb (u : ℝ) : |F τ (u - d) * F σ u| ≤ H u := by
    rw [abs_mul]
    dsimp [H]
    nlinarith [sq_nonneg (|F τ (u - d)| - |F σ u|), sq_abs (F τ (u - d)), sq_abs (F σ u)]
  have hi : Integrable (fun u => F τ (u - d) * F σ u) := hH.mono'
    (((hF τ).1.comp (measurable_id.sub measurable_const)).mul (hF σ).1).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)
  calc
    _ ≤ ∫ u in (0 : ℝ)..T, |F τ (u - d) * F σ u| := intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ u in (0 : ℝ)..T, H u :=
      intervalIntegral.integral_mono_on hT hi.abs.intervalIntegrable hH.intervalIntegrable (fun u _ => hb u)
    _ ≤ ∫ u : ℝ, H u := by
      rw [intervalIntegral.integral_of_le hT]
      exact integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => by
        dsimp [H]; positivity) hH
    _ = _ := by
      unfold H
      rw [integral_div, integral_add ((hF τ).2.1.comp_sub_right d) (hF σ).2.1,
        integral_sub_right_eq_self (fun u => F τ u ^ 2) d, ← energy_eq_global hT hF, ← energy_eq_global hT hF]

private theorem abs_shifted_sum_le {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : SupportedL2 T F)
    (g : G) (d : ℝ) :
    |∑ τ, ∫ u in (0 : ℝ)..T, F τ (u - d) * F (g * τ) u| ≤ profileEnergy T F := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun τ _ => shifted_interval_le hT hF τ (g * τ) d).trans ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib, profileEnergy,
    Fintype.sum_equiv (Equiv.mulLeft g) (fun τ => ∫ u in (0 : ℝ)..T, F (g * τ) u ^ 2)
      (fun τ => ∫ u in (0 : ℝ)..T, F τ u ^ 2) (fun _ => rfl)]
  linarith

/-- Absolute tail bound for signed as well as positive profiles. The constant is
independent of `G`, `T`, the Frobenius cutoff, and the BV norm. -/
theorem prime_power_tail_L2 (hsh : FrobeniusWeights sh) (K₀ : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {F : G → ℝ → ℝ} (hF : SupportedL2 T F) {E : ℝ} (hE : profileEnergy T F ≤ E) :
    |correlationPowers sh K₀ T (3 ≤ ·) (primeProfile F)| ≤ C₃ * E := by
  have hEn : 0 ≤ E := (Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)).trans hE
  unfold correlationPowers
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun p => cubeWeight p * E)
    fun p hp => ?_).trans ?_)
  · have hpp := (Finset.mem_filter.mp hp).2.1
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun j : ℕ => (Real.log p * E) * ratio p ^ j) (fun j _ => ?_)).trans ?_)
    · let d := (j : ℝ) * Real.log p
      have he c τ : (∫ u in (0 : ℝ)..T, primeProfile F τ (u - d) * primeProfile F (c ^ j * τ) u * Real.exp (-u)) =
          ratio p ^ j * ∫ u in (0 : ℝ)..T, F τ (u - d) * F (c ^ j * τ) u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h : ratio p ^ j = Real.exp (-(d / 2)) := by
          rw [ratio, ← Real.exp_natCast_mul]
          congr 1
          dsimp [d]
          ring
        simp only [primeProfile, h]
        have hex : Real.exp ((u - d) / 2) * Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(d / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        linear_combination F τ (u - d) * F (c ^ j * τ) u * hex
      simp_rw [show (j : ℝ) * Real.log p = d by rfl, he]
      -- Isolate the damping factor and take absolute values in the Frobenius sum.
      have hrj : 0 ≤ ratio p ^ j := by unfold ratio; positivity
      have hc c : |∑ τ, ∫ u in (0 : ℝ)..T, F τ (u - d) * F (c ^ j * τ) u| ≤ E :=
        (abs_shifted_sum_le hT hF (c ^ j) d).trans hE
      have hsum : |∑ c, sh c p * ∑ τ, ∫ u in (0 : ℝ)..T, F τ (u - d) * F (c ^ j * τ) u| ≤ E := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp_rw [abs_mul, abs_of_nonneg (hsh.1 _ _)]
        exact (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc c) (hsh.1 c p)).trans
          (by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hEn (hsh.2.1 p))
      calc
        _ = (Real.log p * ratio p ^ j) * |∑ c, sh c p * ∑ τ, ∫ u in (0 : ℝ)..T,
            F τ (u - d) * F (c ^ j * τ) u| := by
          have hx : Real.log p * (∑ c, sh c p * ∑ τ, ratio p ^ j * ∫ u in (0 : ℝ)..T,
              F τ (u - d) * F (c ^ j * τ) u) =
              (Real.log p * ratio p ^ j) * ∑ c, sh c p * ∑ τ, ∫ u in (0 : ℝ)..T,
                F τ (u - d) * F (c ^ j * τ) u := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun τ _ => by ring
          rw [hx, abs_mul, abs_of_nonneg (mul_nonneg hlog hrj)]
        _ ≤ (Real.log p * ratio p ^ j) * E := mul_le_mul_of_nonneg_left hsum (mul_nonneg hlog hrj)
        _ = _ := by ring
    · rw [← Finset.mul_sum, cubeWeight, ite_eq_left hpp]
      rw [show (Real.log p * ratio p ^ 3 / (1 - ratio p)) * E =
        (Real.log p * E) * (ratio p ^ 3 / (1 - ratio p)) by ring]
      refine mul_le_mul_of_nonneg_left (sum_powers_le (show 0 ≤ ratio p by unfold ratio; positivity)
        ((ratio_le hpp).trans_lt (by norm_num)) _ (fun j hj =>
          (@Finset.mem_filter ℕ (3 ≤ ·) (fun a => Classical.propDecidable (3 ≤ a)) _ j).mp hj |>.2))
        (mul_nonneg hlog hEn)
  · rw [← Finset.sum_mul, C₃]
    exact mul_le_mul_of_nonneg_right (cubeWeight_summable.sum_le_tsum _ (fun p _ => cubeWeight_nonneg p)) hEn

/-- BV version in the promoted packet interface. -/
theorem prime_power_tail_BV (hsh : FrobeniusWeights sh) (K₀ : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {F : G → ℝ → ℝ} (hF : SupportedBV T F) {E : ℝ} (hE : profileEnergy T F ≤ E) :
    |correlationPowers sh K₀ T (3 ≤ ·) (primeProfile F)| ≤ C₃ * E :=
  prime_power_tail_L2 hsh K₀ hT (supportedBV_to_L2 hT hF) hE

/-! ### Targeted packets, with their actual leading coefficient -/

/-- `γ=0` uses a real witness; `γ≠0` conjugates the witness to match the Fourier sign. -/
noncomputable def sideband (γ : ℝ) (φ : G → ℂ) : G → ℂ :=
  if γ = 0 then φ else fun τ => starRingEnd ℂ (φ τ)

noncomputable def packetSignal (θ : G → ℂ) (γ : ℝ) (φ : G → ℂ) : ℝ :=
  if γ = 0 then -(groupForm θ φ).re else -(groupForm θ φ).re / 2

private theorem groupForm_re_perturb (θ φ e : G → ℂ) {a b : ℝ}
    (ha : ∀ τ, ‖φ τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (groupForm θ (fun τ => φ τ + e τ)).re ≤ (groupForm θ φ).re +
      (∑ σ, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm
    (groupForm θ (fun τ => φ τ + e τ) - groupForm θ φ))
  rw [Complex.sub_re] at h
  linarith [groupForm_perturb θ φ e ha hb]

private theorem groupForm_re_bound (θ φ : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖φ τ‖ ≤ b) :
    (groupForm θ φ).re ≤ (∑ σ, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  simpa [groupForm] using groupForm_re_perturb θ (fun _ => 0) φ (a := 0) (by simp) hb

/-- Targeted version of `packet_negative`: does not replace the prescribed witness
by a new normalized one. Constants and half-sideband factors match `P/M70045`. -/
theorem targeted_packet (θ : ℝ → G → ℂ) (hzero : ∑ σ, θ 0 σ = 0)
    (hsym : ∀ γ σ, θ (-γ) σ = starRingEnd ℂ (θ γ σ)) (γ : ℝ) (φ : G → ℂ)
    (hφ : ∀ τ, ‖φ τ‖ ≤ 1) (hreal : γ = 0 → ∀ τ, (φ τ).im = 0) :
    ∃ C ≥ 0, ∀ u₀ T, 0 < u₀ → 0 ≤ T →
      packetContribution θ γ T (packetProfile γ (sideband γ φ) u₀ T) ≤
        -(packetSignal (θ γ) γ φ * packetMass u₀ T ^ 2) + C * (packetMass u₀ T + 1) := by
  by_cases hγ0 : γ = 0
  · subst γ
    refine ⟨0, le_rfl, fun u₀ T hu hT => ?_⟩
    unfold sideband packetSignal packetContribution
    rw [ite_eq_left (rfl : (0 : ℝ) = 0), ite_eq_left (rfl : (0 : ℝ) = 0),
      show ({0, 0, -(0 : ℝ)} : Finset ℝ) = {0} by simp, Finset.sum_singleton, zero_mul, add_zero]
    let B := packetMass u₀ T
    have heq : (fun τ => FourierOn T (packetProfile 0 φ u₀ T τ) 0) =
        fun τ => (B : ℂ) + (B : ℂ) * φ τ := by
      funext τ
      rw [FourierOn_packetProfile _ _ hu hT]
      have hc : starRingEnd ℂ (φ τ) = φ τ := Complex.ext (by simp) (by simp [hreal rfl τ])
      simp only [add_zero, sub_zero, envelopeFourier_zero hu hT, hc]
      dsimp [B]
      ring
    rw [heq, groupForm_add_const _ _ hzero, groupForm_real_scale, Complex.re_ofReal_mul]
    dsimp [B]
    ring_nf
    rfl
  ·
    let N : ℝ := Fintype.card G
    let S (t : ℝ) := ∑ σ, ‖θ t σ‖
    let b := 3 / |γ|
    let d := 2 / |γ|
    have hS t : 0 ≤ S t := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hN : 0 ≤ N := by dsimp [N]; positivity
    refine ⟨S 0 * (N * d ^ 2) + (S γ + S (-γ)) * (N * (b + b ^ 2)), by positivity, ?_⟩
    intro u₀ T hu hT
    let B := packetMass u₀ T
    let K := envelopeFourier u₀ T
    let X (t : ℝ) (τ : G) := FourierOn T (packetProfile γ (fun τ => starRingEnd ℂ (φ τ)) u₀ T τ) t
    have hB : 0 ≤ B := by
      dsimp [B, packetMass]
      have h : 0 ≤ T / u₀ := div_nonneg hT hu.le
      exact mul_nonneg hu.le (Real.log_nonneg (by linarith))
    have shift (τ : G) {ξ : ℝ} (hξ : ξ ≠ 0) :
        ‖starRingEnd ℂ (φ τ) / 2 * K ξ‖ ≤ 1 / |ξ| ∧ ‖φ τ / 2 * K ξ‖ ≤ 1 / |ξ| := by
      have hn := envelopeFourier_decay hu hT hξ
      have he : ‖φ τ‖ / 2 * ‖K ξ‖ ≤ 1 / |ξ| := by
        calc
          _ ≤ (1 / 2) * (2 / |ξ|) := mul_le_mul (by linarith [hφ τ]) hn (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      constructor <;> simpa [norm_mul, norm_div, Complex.norm_conj] using he
    have expand (t : ℝ) (τ : G) : X t τ = K t + starRingEnd ℂ (φ τ) / 2 * K (t + γ) +
        φ τ / 2 * K (t - γ) := by
      simpa only [X, K, Complex.conj_conj] using FourierOn_packetProfile γ (fun τ => starRingEnd ℂ (φ τ)) hu hT τ t
    have hK0 : K 0 = (B : ℂ) := envelopeFourier_zero hu hT
    have hγ2 : γ + γ ≠ 0 := by intro h; apply hγ0; linarith
    have hγ2' : -γ - γ ≠ 0 := by intro h; apply hγ0; linarith
    have habs2 : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have habs2' : |-γ - γ| = 2 * |γ| := by rw [show -γ - γ = -(γ + γ) by ring, abs_neg, habs2]
    have hoff : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      simp only [b]
      have h := abs_pos.mpr hγ0
      field_simp
      linarith
    have atZero : (groupForm (θ 0) (X 0)).re ≤ S 0 * (N * d ^ 2) := by
      have e : X 0 = fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * K γ + φ τ / 2 * K (-γ)) := by
        funext τ
        rw [expand, hK0, zero_add, zero_sub]
        ring
      rw [e, groupForm_add_const _ _ hzero]
      refine groupForm_re_bound _ _ fun τ => (norm_add_le _ _).trans ?_
      have h1 := (shift τ hγ0).1
      have h2 := (shift τ (neg_ne_zero.mpr hγ0)).2
      rw [abs_neg] at h2
      dsimp [d]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have oscillation_le (t : ℝ) (v e : G → ℂ) (hv : ∀ τ, ‖v τ‖ ≤ 1) (he : ∀ τ, ‖e τ‖ ≤ b)
        (hx : X t = fun τ => ((B / 2 : ℝ) : ℂ) * v τ + e τ) :
        (groupForm (θ t) (X t)).re ≤ (B / 2) ^ 2 * (groupForm (θ t) v).re +
          S t * (N * (B * b + b ^ 2)) := by
      rw [hx]
      refine (groupForm_re_perturb _ _ _ (a := B / 2) (fun τ => ?_) he).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hv τ)
      · rw [groupForm_real_scale, Complex.re_ofReal_mul]
        dsimp [N, S]
        ring_nf
        rfl
    have atPlus : (groupForm (θ γ) (X γ)).re ≤ (B / 2) ^ 2 * (groupForm (θ γ) φ).re +
        S γ * (N * (B * b + b ^ 2)) := by
      refine oscillation_le γ φ (fun τ => K γ + starRingEnd ℂ (φ τ) / 2 * K (γ + γ)) hφ ?_ ?_
      · intro τ
        refine (norm_add_le _ _).trans ((add_le_add (envelopeFourier_decay hu hT hγ0) ?_).trans hoff)
        simpa only [habs2] using (shift τ hγ2).1
      · funext τ
        rw [expand, sub_self, hK0]
        push_cast
        ring
    have atMinus : (groupForm (θ (-γ)) (X (-γ))).re ≤ (B / 2) ^ 2 * (groupForm (θ γ) φ).re +
        S (-γ) * (N * (B * b + b ^ 2)) := by
      have h : (groupForm (θ (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re = (groupForm (θ γ) φ).re := by
        rw [show θ (-γ) = fun σ => starRingEnd ℂ (θ γ σ) from funext (hsym γ), groupForm_conj, Complex.conj_re]
      rw [← h]
      refine oscillation_le (-γ) (fun τ => starRingEnd ℂ (φ τ)) (fun τ => K (-γ) + φ τ / 2 * K (-γ - γ))
        (fun τ => by simpa using hφ τ) ?_ ?_
      · intro τ
        refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans hoff)
        · simpa only [abs_neg] using envelopeFourier_decay hu hT (neg_ne_zero.mpr hγ0)
        · simpa only [habs2'] using (shift τ hγ2').2
      · funext τ
        rw [expand, neg_add_cancel, hK0]
        push_cast
        ring
    simp only [sideband, packetSignal, ite_eq_right hγ0]
    unfold packetContribution
    have distinct₀ : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by simp [hγ0, Ne.symm hγ0]
    have distinct₁ : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact hγ0 (by linarith)
    rw [Finset.sum_insert distinct₀, Finset.sum_insert distinct₁, Finset.sum_singleton]
    change (groupForm _ (X 0)).re + ((groupForm _ (X γ)).re + (groupForm _ (X (-γ))).re) ≤
      -(-(groupForm (θ γ) φ).re / 2 * B ^ 2) +
        (S 0 * (N * d ^ 2) + (S γ + S (-γ)) * (N * (b + b ^ 2))) * (B + 1)
    nlinarith [show 0 ≤ S 0 * (N * d ^ 2) * B by positivity,
      show 0 ≤ (S γ + S (-γ)) * (N * (b + b ^ 2 * B)) by positivity]

/-! ### Matrix coefficients and detection of negative spectrum -/

open Matrix Quantized
open scoped ComplexOrder

/-- Finite-group Fourier data: a complete system need only span the regular space;
no orthogonality constants or choice of ordering of the irreducibles is required.
The `schur` field is the usual complex commutant criterion for irreducibility. -/
structure UnitaryFourierData (G ι : Type*) [Group G] where
  d : ι → ℕ
  dim_pos : ∀ i, 0 < d i
  rep : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) ℂ
  unitary : ∀ i g, rep i g ∈ Matrix.unitaryGroup (Fin (d i)) ℂ
  schur : ∀ i (M : Matrix (Fin (d i)) (Fin (d i)) ℂ),
    (∀ g, M * rep i g = rep i g * M) → ∃ c : ℂ, M = c • 1
  spans : Submodule.span ℂ {φ : G → ℂ | ∃ i a b, φ = fun g => rep i g a b} = ⊤

namespace UnitaryFourierData

variable {ι : Type*} (U : UnitaryFourierData G ι)

noncomputable def pairing (θ : G → ℂ) (i : ι) : ℂ := ∑ g, θ g * (U.rep i g).trace

private noncomputable def convMatrix (θ : G → ℂ) : Matrix G G ℂ := fun t u => θ (u * t⁻¹)

private theorem conv_mulVec (θ φ : G → ℂ) (t : G) :
    (convMatrix θ *ᵥ φ) t = ∑ σ, θ σ * φ (σ * t) := by
  unfold convMatrix Matrix.mulVec dotProduct
  refine Fintype.sum_equiv (Equiv.mulRight t⁻¹) _ _ fun u => ?_
  simp [mul_assoc]

omit [Fintype G] in
private theorem conv_herm (θ : G → ℂ) (hinv : ∀ σ, θ σ⁻¹ = starRingEnd ℂ (θ σ)) :
    (convMatrix θ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro t u
  change starRingEnd ℂ (θ (t * u⁻¹)) = θ (u * t⁻¹)
  rw [← hinv, _root_.mul_inv_rev, inv_inv]

/-- The Fourier block criterion, derived from spanning and the spectral theorem. -/
theorem posDef_of_nonneg_pairings (θ : G → ℂ) (hcent : ∀ g σ, θ (g * σ * g⁻¹) = θ σ)
    (hinv : ∀ σ, θ σ⁻¹ = starRingEnd ℂ (θ σ)) (h : ∀ i, 0 ≤ (U.pairing θ i).re) : IsPosDef θ := by
  have hh := conv_herm θ hinv
  have hPSD : (convMatrix θ).PosSemidef := by
    apply hh.posSemidef_iff_eigenvalues_nonneg.mpr
    intro j
    change (0 : ℝ) ≤ hh.eigenvalues j
    by_contra! hj
    let L := (convMatrix θ - (hh.eigenvalues j : ℂ) • 1).mulVecLin
    have hker : L.ker = ⊥ := by
      -- Each coefficient is in the image of `L`, so `L` is surjective and then injective.
      have hrange : L.range = ⊤ := by
        apply top_unique
        rw [← U.spans]
        refine Submodule.span_le.mpr ?_
        rintro φ ⟨i, a, b, rfl⟩
        obtain ⟨c, hc⟩ := scalar_of_central (U.rep i) θ hcent (U.schur i)
        have pair : (U.pairing θ i).re = c.re * (U.d i : ℝ) := by
          simpa only [pairing, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] using congrArg Complex.re
            (scalar_eq_pairing_div (U.rep i) θ c hc)
        have hcn : 0 ≤ c.re := nonneg_of_mul_nonneg_left (pair ▸ h i) (by exact_mod_cast U.dim_pos i)
        have hdiff : c - (hh.eigenvalues j : ℂ) ≠ 0 := by
          intro he
          have e := congrArg Complex.re (sub_eq_zero.mp he)
          simp only [Complex.ofReal_re] at e
          linarith
        let v : G → ℂ := fun g => U.rep i g a b
        have hv : convMatrix θ *ᵥ v = c • v := funext fun t => by
          rw [conv_mulVec]
          exact matrixCoeff_eigen (U.rep i) θ c hc a b t
        have hLv : L v = (c - (hh.eigenvalues j : ℂ)) • v := by
          change (convMatrix θ - (hh.eigenvalues j : ℂ) • 1) *ᵥ v = _
          rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
        refine ⟨(c - (hh.eigenvalues j : ℂ))⁻¹ • v, ?_⟩
        rw [L.map_smul, hLv, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
      exact LinearMap.ker_eq_bot.mpr ((LinearMap.injective_iff_surjective (f := L)).mpr
        (LinearMap.range_eq_top.mp hrange))
    let v := (hh.eigenvectorBasis j).ofLp
    have hz : L v = 0 := by
      change (convMatrix θ - (hh.eigenvalues j : ℂ) • 1) *ᵥ v = _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hh.mulVec_eigenvectorBasis]
      -- the Hermitian API states the eigenvalue in the real scalar action
      exact sub_self _
    have hv : v = 0 := by
      have := LinearMap.mem_ker.mpr hz
      rwa [hker, Submodule.mem_bot] at this
    have hn : hh.eigenvectorBasis j ≠ 0 := hh.eigenvectorBasis.toBasis.ne_zero j
    exact hn (by simpa [v] using congrArg (WithLp.toLp 2) hv)
  intro φ
  have hq : groupForm θ φ = star φ ⬝ᵥ (convMatrix θ *ᵥ φ) := by
    simp only [dotProduct, groupForm, conv_mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      change _ = starRingEnd ℂ _ * (_ * _)
      ring
  have hq' := hPSD.dotProduct_mulVec_nonneg φ
  rw [← hq] at hq'
  exact (Complex.nonneg_iff.mp hq').1

/-- The witness predicate includes the argmin real alternative at height zero.
`m` is the guaranteed mass divided by the degree in group-form units. -/
def IsTarget (θ : G → ℂ) (γ m : ℝ) (φ : G → ℂ) : Prop :=
  (∀ τ, ‖φ τ‖ ≤ 1) ∧ (γ = 0 → ∀ τ, (φ τ).im = 0) ∧ m / 2 ≤ packetSignal θ γ φ

theorem target_of_groupForm (D : ClassLogDerivatives sh) (γ m : ℝ)
    (φ : G → ℂ) (hφ : ∀ τ, ‖φ τ‖ ≤ 1) (hneg : (groupForm (D.theta γ) φ).re ≤ -m) :
    ∃ ψ : G → ℂ, IsTarget (D.theta γ) γ m ψ := by
  by_cases hγ : γ = 0
  · subst γ
    have he := funext (theta_zero_real D)
    obtain ⟨x, hx, hq⟩ := exists_real_half_witness (fun σ => (D.theta 0 σ).re) φ
    rw [← he] at hq
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa using (hx τ).trans (hφ τ), by simp, ?_⟩
    rw [packetSignal, ite_eq_left (rfl : (0 : ℝ) = 0)]
    linarith
  · refine ⟨φ, hφ, fun he => False.elim (hγ he), ?_⟩
    rw [packetSignal, ite_eq_right hγ]
    linarith

/-- Universal matrix-coefficient witness. -/
theorem matrix_target (D : ClassLogDerivatives sh) (γ : ℝ) (i : ι)
    (hcent : ∀ g σ, D.theta γ (g * σ * g⁻¹) = D.theta γ σ)
    (hs : (U.pairing (D.theta γ) i).re ≤ -1) :
    ∃ φ : G → ℂ, IsTarget (D.theta γ) γ (Fintype.card G / (U.d i : ℝ) ^ 2) φ := by
  obtain ⟨c, hc⟩ := scalar_of_central (U.rep i) (D.theta γ) hcent (U.schur i)
  obtain ⟨φ, hφ, hneg⟩ := matrixCoeff_witness_re_le (U.rep i) (D.theta γ) c
    (U.dim_pos i) (U.unitary i) hc hs
  exact target_of_groupForm D γ _ φ hφ hneg

/-- A bounded pure eigen-witness of mass `M` certifies the group-specific scale
`M/d`. A large projection of a *mixed* witness would not suffice here. -/
theorem isotypic_target (D : ClassLogDerivatives sh) (γ : ℝ) (i : ι) (M : ℝ) (φ : G → ℂ)
    (hφ : ∀ τ, ‖φ τ‖ ≤ 1) (hM : M ≤ ∑ τ, ‖φ τ‖ ^ 2)
    (he : ∀ τ, ∑ σ, D.theta γ σ * φ (σ * τ) =
      (U.pairing (D.theta γ) i / (U.d i : ℂ)) * φ τ) (hs : (U.pairing (D.theta γ) i).re ≤ -1) :
    ∃ ψ : G → ℂ, IsTarget (D.theta γ) γ (M / (U.d i : ℝ)) ψ := by
  apply target_of_groupForm D γ _ φ hφ
  have hd : (0 : ℝ) < U.d i := by exact_mod_cast U.dim_pos i
  rw [groupForm_of_eigen _ _ _ he, ← Complex.ofReal_sum, Complex.re_mul_ofReal]
  rw [show (U.d i : ℂ) = ((U.d i : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
  calc _ ≤ (-1 / (U.d i : ℝ)) * ∑ τ, ‖φ τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hd.le)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonpos_left hM (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hd.le)
      exact h.trans_eq (by ring)

end UnitaryFourierData

/-! ### Cofinal analytic tests and contradiction -/

/-- One-sided cofinal, Fourier-accurate tests; `tol` may be made arbitrarily small
before the mass is chosen. Error energy is required uniformly for small positive
contour shifts. The exact packet fits with zero error; so does a sufficiently
accurate mollification. This is a hypothesis about the prime side, not a GRH estimate. -/
def CofinalTests (D : ClassLogDerivatives sh) (γ : ℝ) (ψ : G → ℂ) (exc : ℝ) : Prop :=
  ∃ (K₀ : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol R : ℝ, 0 < tol →
    ∃ (T u₀ : ℝ) (F : G → ℝ → ℝ), 1 ≤ u₀ ∧ u₀ ≤ T ∧ R ≤ packetMass u₀ T ∧
      SupportedBV T F ∧ (∀ τ u, 0 ≤ F τ u) ∧ profileEnergy T F ≤ A * u₀ ∧
      (∀ shift, 0 < shift → shift ≤ 1 / 4 → D.spectralEnergy T shift (F - packetProfile γ ψ u₀ T) ≤
        ENNReal.ofReal (tol * packetMass u₀ T ^ 2)) ∧
      correlationPowers sh K₀ T (· ≤ 2) (primeProfile F) - trivialMassTerm T (primeProfile F) ≤
        (exc + tol) * packetMass u₀ T ^ 2

omit [Group G] [Fintype G] in
/-- Smooth profiles may be used directly. The packet is smooth on the test
interval, with bounded variation there; extension by zero need not be smooth. -/
theorem packet_supportedBV (γ : ℝ) (ψ : G → ℂ) {u T : ℝ} (hu : 0 < u) (hT : 0 < T) :
    SupportedBV T (packetProfile γ ψ u T) := by
  intro τ
  let f : ℝ → ℝ := fun t => u / (u + t) * (1 + (ψ τ * Complex.exp (γ * t * I)).re)
  have hEq (t : ℝ) (ht : t ∈ Set.Icc 0 T) : packetProfile γ ψ u T τ t = f t := by
    rw [packetProfile, ite_eq_left (show 0 ≤ t ∧ t ≤ T from ht)]
  have hDiff : ContDiffOn ℝ 1 f (Set.Icc 0 T) := by
    dsimp only [f]
    have hden : ∀ t ∈ Set.Icc 0 T, u + t ≠ 0 := fun t ht => (add_pos_of_pos_of_nonneg hu ht.1).ne'
    have h1 : ContDiffOn ℝ 1 (fun t : ℝ => u / (u + t)) (Set.Icc 0 T) := by
      exact (contDiffOn_const (c := u)).div (by fun_prop) hden
    have he (t : ℝ) : (ψ τ * Complex.exp (γ * t * I)).re =
        (ψ τ).re * Real.cos (γ * t) - (ψ τ).im * Real.sin (γ * t) := by
      rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, sub_zero, add_zero]
    simp_rw [he]
    exact h1.mul (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hDiff.continuousOn_derivWithin (uniqueDiffOn_Icc hT) (by norm_num))
  have hLip : LipschitzOnWith C.toNNReal f (Set.Icc 0 T) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_derivWithin_le (hDiff.differentiableOn (by norm_num))
      (fun t ht => by exact_mod_cast (hC t ht).trans (Real.le_coe_toNNReal C))
  have hId : BoundedVariationOn (id : ℝ → ℝ) (Set.Icc 0 T) :=
    (show MonotoneOn (id : ℝ → ℝ) (Set.Icc 0 T) from fun _ _ _ _ h => h).boundedVariationOn
      (fun t ht => by simpa [abs_of_nonneg ht.1] using ht.2)
  refine ⟨?_, ?_, fun t ht => ite_eq_right ht⟩
  · have hm : Measurable f := by dsimp only [f]; fun_prop
    exact Measurable.ite (p := fun t : ℝ => 0 ≤ t ∧ t ≤ T) measurableSet_Icc hm measurable_const
  · have hbf := hLip.comp_boundedVariationOn (Set.mapsTo_id _) hId
    unfold BoundedVariationOn at hbf ⊢
    rw [eVariationOn.eq_of_eqOn hEq]
    exact hbf

omit [Group G] [Fintype G] in
private theorem modulator_bounds (γ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (t : ℝ) :
    0 ≤ 1 + (z * Complex.exp (γ * t * I)).re ∧ 1 + (z * Complex.exp (γ * t * I)).re ≤ 2 := by
  have hn : ‖Complex.exp (γ * t * I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have h := Complex.abs_re_le_norm (z * Complex.exp (γ * t * I))
  rw [norm_mul, hn, mul_one] at h
  constructor <;> linarith [(abs_le.mp (h.trans hz)).1, (abs_le.mp (h.trans hz)).2]

omit [Group G] [Fintype G] in
private theorem packet_nonneg (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1)
    {u T : ℝ} (hu : 0 < u) (τ : G) (t : ℝ) : 0 ≤ packetProfile γ ψ u T τ t := by
  unfold packetProfile
  split_ifs with ht
  · exact mul_nonneg (div_nonneg hu.le (by linarith [ht.1])) (modulator_bounds γ _ (hψ τ) _).1
  · exact le_rfl

omit [Group G] in
/-- The direct packet has the uniform energy budget `4|G| u₀`. -/
theorem packet_energy (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1)
    {u T : ℝ} (hu : 0 < u) (hT : 0 < T) : profileEnergy T (packetProfile γ ψ u T) ≤
      4 * (Fintype.card G : ℝ) * u := by
  let f : ℝ → ℝ := fun t => (u / (u + t)) ^ 2
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 < u + t := add_pos_of_pos_of_nonneg hu ht.1
  have hfc : ContinuousOn f (Set.Icc 0 T) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun t ht => (hd t ht).ne')).pow 2
  have hf : IntervalIntegrable f volume 0 T := ContinuousOn.intervalIntegrable
    (by rwa [Set.uIcc_of_le hT.le])
  have he : (∫ t in (0 : ℝ)..T, f t) = u - u ^ 2 / (u + T) := by
    have h (t : ℝ) (ht : t ∈ Set.uIcc 0 T) : HasDerivAt (fun x : ℝ => -(u ^ 2 / (u + x))) (f t) t := by
      have hn := (hd t (by rwa [Set.uIcc_of_le hT.le] at ht)).ne'
      have hd' := (((hasDerivAt_const t (u ^ 2)).div ((hasDerivAt_id t).const_add u) hn)).neg
      convert hd' using 1
      · rfl
      · simp [f, div_pow, neg_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hf]
    simp only [add_zero]
    field_simp [hu.ne']
    ring
  have hbound τ : (∫ t in (0 : ℝ)..T, packetProfile γ ψ u T τ t ^ 2) ≤ 4 * u := by
    have hb : BoundedMeas (packetProfile γ ψ u T τ) := by
      refine ⟨?_, 2, fun t => ?_⟩
      · unfold packetProfile
        exact Measurable.ite (p := fun t : ℝ => t ∈ Set.Icc 0 T) measurableSet_Icc (by fun_prop) measurable_const
      · rw [Real.norm_of_nonneg (packet_nonneg γ ψ hψ hu τ t)]
        unfold packetProfile
        split_ifs with ht
        · exact (mul_le_mul_of_nonneg_left (modulator_bounds γ _ (hψ τ) _).2
            (div_nonneg hu.le (hd _ ht).le)).trans (by
              have hq : u / (u + t) ≤ 1 := (div_le_one (hd _ ht)).mpr (by linarith [ht.1])
              linarith)
        · norm_num
    calc
      _ ≤ ∫ t in (0 : ℝ)..T, 4 * f t := by
        apply intervalIntegral.integral_mono_on hT.le (by simpa only [sq] using (hb.mul hb).intervalIntegrable hT.le)
          (hf.const_mul 4)
        intro t ht
        rw [packetProfile, ite_eq_left (show 0 ≤ t ∧ t ≤ T from ht), mul_pow]
        have hbds := modulator_bounds γ _ (hψ τ) t
        have hb' : (1 + (ψ τ * Complex.exp (γ * t * I)).re) ^ 2 ≤ 4 := by
          nlinarith [hbds.2, mul_nonneg hbds.1 (sub_nonneg.mpr hbds.2)]
        dsimp [f]
        rw [mul_comm (4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul, he]; nlinarith [show 0 ≤ u ^ 2 / (u + T) by positivity]
  calc profileEnergy T (packetProfile γ ψ u T) ≤ ∑ _τ : G, 4 * u := Finset.sum_le_sum fun τ _ => hbound τ
    _ = _ := by simp [mul_assoc, mul_left_comm]

/-- Arithmetic hypothesis on the exact packet alone. No step discretization or
shape approximation is hidden in this predicate. -/
def DirectTests (sh : G → ℕ → ℝ) (γ : ℝ) (ψ : G → ℂ) (exc : ℝ) : Prop :=
  ∃ K₀ : ℕ, ∀ tol R : ℝ, 0 < tol → ∃ T u : ℝ, 1 ≤ u ∧ u ≤ T ∧ R ≤ packetMass u T ∧
    correlationPowers sh K₀ T (· ≤ 2) (primeProfile (packetProfile γ ψ u T)) -
      trivialMassTerm T (primeProfile (packetProfile γ ψ u T)) ≤ (exc + tol) * packetMass u T ^ 2

/-- A smooth test fits the cofinal interface with exactly zero spectral error. -/
theorem DirectTests.toCofinal {D : ClassLogDerivatives sh} {γ exc : ℝ} {ψ : G → ℂ}
    (h : DirectTests sh γ ψ exc) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) : CofinalTests D γ ψ exc := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀, 4 * Fintype.card G, by positivity, fun tol R htol => ?_⟩
  obtain ⟨T, u, hu, huT, hR, hp⟩ := h tol R htol
  have hu' : 0 < u := by linarith
  have hT' : 0 < T := by linarith
  refine ⟨T, u, packetProfile γ ψ u T, hu, huT, hR, packet_supportedBV γ ψ hu' hT',
    packet_nonneg γ ψ hψ hu', packet_energy γ ψ hψ hu' hT', fun shift _ _ => ?_, hp⟩
  simp [ClassLogDerivatives.spectralEnergy, FourierOn]

/-- The Fourier-smallness field of `SpectralInput` sends ordinary bounded/decaying
Fourier errors into the cofinal interface, without assuming a spectral estimate
on a discretization by fiat. -/
theorem cofinal_of_Fourier (D : ClassLogDerivatives sh) (hS : SpectralInput D) (γ : ℝ)
    (ψ : G → ℂ) (exc : ℝ) (K₀ : ℕ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 < M)
    (h : ∀ e tol R : ℝ, 0 < e → 0 < tol → ∃ (T u : ℝ) (F : G → ℝ → ℝ),
      1 ≤ u ∧ u ≤ T ∧ R ≤ packetMass u T ∧ SupportedBV T F ∧ (∀ τ t, 0 ≤ F τ t) ∧
      profileEnergy T F ≤ A * u ∧
      (∀ τ t, ‖FourierOn T ((F - packetProfile γ ψ u T) τ) t‖ ≤ M * packetMass u T * e ∧
        (t ≠ 0 → ‖FourierOn T ((F - packetProfile γ ψ u T) τ) t‖ ≤ M * packetMass u T / |t|)) ∧
      correlationPowers sh K₀ T (· ≤ 2) (primeProfile F) - trivialMassTerm T (primeProfile F) ≤
        (exc + tol) * packetMass u T ^ 2) : CofinalTests D γ ψ exc := by
  refine ⟨K₀, A, hA, fun tol R htol => ?_⟩
  obtain ⟨e, he, hse⟩ := hS.small_fourier_error (tol / M ^ 2) (by positivity)
  obtain ⟨T, u, F, hu, huT, hR, hBV, hn, hE, hFour, hcorr⟩ := h e tol R he htol
  refine ⟨T, u, F, hu, huT, hR, hBV, hn, hE, fun shift hs hs4 => ?_, hcorr⟩
  have hB : 0 ≤ packetMass u T := (Real.log_nonneg (by norm_num)).trans (packetMass_lower hu huT)
  convert hse e (M * packetMass u T) T shift _ he le_rfl (mul_nonneg hM.le hB) hs
    (hs4.trans (by norm_num)) hFour using 2
  field_simp

/-- Cofinal tests with one fixed, already certified spectral loss (in prime-side
units). Only the prime-side tolerance must tend to zero. This is enough for steps. -/
def BudgetedTests (D : ClassLogDerivatives sh) (γ : ℝ) (ψ : G → ℂ) (exc loss : ℝ) : Prop :=
  ∃ (K₀ : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol R : ℝ, 0 < tol →
    ∃ (T u : ℝ) (F : G → ℝ → ℝ), 1 ≤ u ∧ u ≤ T ∧ R ≤ packetMass u T ∧
      SupportedBV T F ∧ (∀ τ t, 0 ≤ F τ t) ∧ profileEnergy T F ≤ A * u ∧
      (∀ shift, 0 < shift → shift ≤ 1 / 4 → D.spectralFunctional T shift F -
        D.spectralFunctional T shift (packetProfile γ ψ u T) ≤ (2 * Real.pi * loss) * packetMass u T ^ 2) ∧
      correlationPowers sh K₀ T (· ≤ 2) (primeProfile F) - trivialMassTerm T (primeProfile F) ≤
        (exc + tol) * packetMass u T ^ 2

/-- Arbitrarily small error energy buys any positive fixed loss, chosen before
selecting a cofinal sequence of windows. -/
theorem CofinalTests.toBudget {D : ClassLogDerivatives sh} (hS : SpectralInput D)
    {γ exc loss : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1)
    (hloss : 0 < loss) (htest : CofinalTests D γ ψ exc) : BudgetedTests D γ ψ exc loss := by
  obtain ⟨C₁, hC₁, hpoisson⟩ := hS.poisson_packets γ ψ hψ
  obtain ⟨K₀, A, hA, hw⟩ := htest
  have hdc : 0 ≤ D.coefficientMass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨r, hr, hbudget⟩ := spectral_perturbation_budget
    (show 0 < 4 * (2 * Real.pi * loss) by positivity) hdc hC₁
  refine ⟨K₀, A, hA, fun tol R htol => ?_⟩
  obtain ⟨T, u, F, hu, huT, hR, hBV, hF, hE, hZ, hprime⟩ := hw (min r tol) R (lt_min hr htol)
  have hp := hprime.trans (mul_le_mul_of_nonneg_right
    (show exc + min r tol ≤ exc + tol by linarith [min_le_right r tol]) (sq_nonneg _))
  refine ⟨T, u, F, hu, huT, hR, hBV, hF, hE, fun shift hs hs4 => ?_, hp⟩
  let B := packetMass u T
  let P := packetProfile γ ψ u T
  have hT : 0 < T := by linarith
  have hu' : 0 < u := by linarith
  have hEtarget := (hpoisson T u hu huT).2
  have hs1 : shift ≤ 1 := hs4.trans (by norm_num)
  have hPint := fun τ => packetProfile_integrable γ ψ hu' hT.le τ
  have hFint (τ : G) : IntervalIntegrable (F τ) volume 0 T := (boundedMeas_of_supportedBV hT.le hBV τ).intervalIntegrable hT.le
  have hZd : D.spectralEnergy T shift (F - P) ≤ ENNReal.ofReal (r * B ^ 2) :=
    (hZ shift hs hs4).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left r tol) (sq_nonneg _)))
  have hZd' : D.spectralEnergy T shift (F - P) ≤
      2 * ENNReal.ofReal (r / 4 * B ^ 2) + 2 * ENNReal.ofReal (r / 4 * B ^ 2) := by
    convert hZd using 1
    rw [show r * B ^ 2 = 4 * (r / 4 * B ^ 2) by ring,
      ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
    ring
  have hEpacket := hEtarget shift hs hs1
  have hPert := (hS.perturb (F := P) (P := F - P) hs hPint
    (fun τ => (hFint τ).sub (hPint τ)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEpacket)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZd)).trans (hbudget B _ _ hEpacket hZd')
  rw [show P + (F - P) = F by abel] at hPert
  exact (abs_le.mp hPert).2.trans (le_of_eq (by ring))

private theorem tilt_loss {x R : ℝ} (hR : 0 ≤ R) (h : x * R ≤ 1) :
    R - 1 ≤ Real.exp (-x) * R := by
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) hR]

/-- For a prescribed witness the *full smooth* signal is `packetSignal/2`.
The step specialization uses a quarter of this signal as the fixed loss
and the smooth specialization chooses the loss using the strict gap. -/
theorem targeted_contradiction_budget (D : ClassLogDerivatives sh) (hsh : FrobeniusWeights sh)
    (hS : SpectralInput D) (hP : PrimeContourInput D) (hzero : ∑ σ, D.theta 0 σ = 0)
    (γ : ℝ) (φ : G → ℂ) (hφ : ∀ τ, ‖φ τ‖ ≤ 1) (hreal : γ = 0 → ∀ τ, (φ τ).im = 0)
    {exc loss : ℝ} (hstrict : exc < packetSignal (D.theta γ) γ φ / 2 - loss)
    (htest : BudgetedTests D γ (sideband γ φ) exc loss) : False := by
  let ψ := sideband γ φ
  have hψ τ : ‖ψ τ‖ ≤ 1 := by
    by_cases h : γ = 0 <;> simp [ψ, sideband, h, hφ τ]
  obtain ⟨C₀, hC₀, htgt⟩ := targeted_packet D.theta hzero (theta_conjugate D) γ φ hφ hreal
  obtain ⟨C₁, hC₁, hpoisson⟩ := hS.poisson_packets γ ψ hψ
  obtain ⟨K₀, A, hA, hw⟩ := htest
  obtain ⟨K, hcut⟩ := hP.small_primes K₀
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let k := packetSignal (D.theta γ) γ φ / 2 - loss - exc
  have hk : 0 < k := sub_pos.mpr hstrict
  let tol := k / 2
  have htol : 0 < tol := by positivity
  let J := c * (Real.pi * C₀ + C₁)
  let H := (|K| + 4 + |C₃|) * A / Real.log 2
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine quadratic_gap_with_linear_error (C := 1 + J) (K := H) (κ := k / 2) (by positivity)
    (fun B => H * B) ?_ (fun _ _ => le_rfl)
  intro R₀
  obtain ⟨T, u, F, hu, huT, hR, hBV, hF, hE, hZ, hprime⟩ := hw tol (max 1 R₀) htol
  let B := packetMass u T
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hR
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hT : 0 < T := by linarith
  have hu' : 0 < u := by linarith
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have huB : u ≤ B / Real.log 2 := by
    apply (le_div_iff₀ hlog).mpr
    apply mul_le_mul_of_nonneg_left _ hu'.le
    apply Real.log_le_log (by norm_num)
    have hg := (le_div_iff₀ hu').mpr (show 1 * u ≤ T by simpa using huT)
    linarith
  let R := trivialMassTerm T (primeProfile F)
  have hRn : 0 ≤ R := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg <;> apply Finset.sum_nonneg <;> intro τ _ <;> apply intervalIntegral.integral_nonneg hT.le <;>
      intro w _ <;> unfold primeProfile <;> exact (by have := hF τ w; positivity)
  obtain ⟨δ₀, hδ₀, hAt⟩ := (hpoisson T u hu huT).1
  let shift := min (min δ₀ (1 / 4)) (1 / (T * (R + 1)))
  have hs : 0 < shift := lt_min (lt_min hδ₀ (by norm_num)) (by positivity)
  have hsδ : shift ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hs4 : shift ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have htiltLoss : (shift * T) * R ≤ 1 := by
    have e := (le_div_iff₀ (show 0 < T * (R + 1) by positivity)).mp
      (show shift ≤ 1 / (T * (R + 1)) from min_le_right _ _)
    nlinarith [mul_nonneg hs.le hT.le]
  have htilt := (tilt_loss hRn htiltLoss).trans
    (hP.tilt_comparison hT.le hs.le hBV hF)
  let P := packetProfile γ ψ u T
  have hsig := mul_le_mul_of_nonneg_left (htgt u T hu' hT.le) Real.pi_pos.le
  have hSpec : D.spectralFunctional T shift F ≤ -(Real.pi * packetSignal (D.theta γ) γ φ * B ^ 2) +
      (Real.pi * C₀ + C₁) * (B + 1) + loss / c * B ^ 2 := by
    have e := hZ shift hs hs4
    have h' := hAt shift hs hsδ
    change _ ≤ Real.pi * packetContribution D.theta γ T P + C₁ * (B + 1) at h'
    change _ ≤ Real.pi * (-(packetSignal (D.theta γ) γ φ * B ^ 2) + C₀ * (B + 1)) at hsig
    linarith [show loss / c * B ^ 2 = (2 * Real.pi * loss) * B ^ 2 by dsimp only [c]; field_simp]
  have hct := hP.trivial_contour_lower hT hs hs4 hBV
  have hform := hP.explicit_formula hT hs hs4 hBV
  have hsmall := hcut T shift F hT hs.le hBV hF
  rw [primeCorrelation_split] at hsmall
  have htail := (le_abs_self _).trans (prime_power_tail_BV hsh K₀ hT.le hBV (le_refl (profileEnergy T F)))
  have hEn : 0 ≤ profileEnergy T F := Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have hLin : (K + 4 + C₃) * profileEnergy T F ≤ H * B := by
    calc _ ≤ (|K| + 4 + |C₃|) * profileEnergy T F := by gcongr <;> exact le_abs_self _
      _ ≤ (|K| + 4 + |C₃|) * (A * (B / Real.log 2)) := by
        gcongr
        exact hE.trans (mul_le_mul_of_nonneg_left huB hA)
      _ = _ := by dsimp [H]; ring
  have hcπ : c * Real.pi = 1 / 2 := by dsimp [c]; field_simp
  have hc4 : c * (8 * Real.pi) = 4 := by linarith
  have hcl : c * (loss / c) = loss := by field_simp
  have hcoeff : (k / 2) * B ^ 2 ≤ (k - tol) * B ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [tol]; ring_nf; exact le_rfl) (sq_nonneg _)
  refine ⟨B, (le_max_right _ _).trans hR, ?_⟩
  change _ - R ≤ (exc + tol) * B ^ 2 at hprime
  change R - 1 ≤ _ at htilt
  have hct' : -(4 * profileEnergy T F) ≤ c * trivialContourTerm T shift F := by
    convert mul_le_mul_of_nonneg_left hct hc.le using 1
    rw [mul_neg, ← mul_assoc, hc4]
  have hSpec' : c * D.spectralFunctional T shift F ≤
      -(packetSignal (D.theta γ) γ φ / 2) * B ^ 2 + J * (B + 1) + loss * B ^ 2 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hSpec hc.le
      _ = -(c * Real.pi) * packetSignal (D.theta γ) γ φ * B ^ 2 +
          J * (B + 1) + (c * (loss / c)) * B ^ 2 := by dsimp only [J]; ring
      _ = _ := by rw [hcπ, hcl]; ring
  have hf' : dampedCorrelation sh 0 T shift (primeProfile F) =
      tiltedMassTerm T shift F + c * trivialContourTerm T shift F - c * D.spectralFunctional T shift F := hform
  refine hcoeff.trans ?_
  dsimp only [k]
  have hJ' : 0 ≤ J * (1 + B) := by positivity
  linarith only [hf', hct', hSpec', htail, hLin, htilt, hsmall, hprime, hB, hJ']

/-- For a prescribed witness the *full smooth* signal is `packetSignal/2`.
The loss allowance `loss > 0` is arbitrary; the step specialization uses a quarter
of the guaranteed signal and the smooth specialization uses the strict gap. -/
theorem targeted_contradiction (D : ClassLogDerivatives sh) (hsh : FrobeniusWeights sh)
    (hS : SpectralInput D) (hP : PrimeContourInput D) (hzero : ∑ σ, D.theta 0 σ = 0)
    (γ : ℝ) (φ : G → ℂ) (hφ : ∀ τ, ‖φ τ‖ ≤ 1) (hreal : γ = 0 → ∀ τ, (φ τ).im = 0)
    {exc loss : ℝ} (hloss : 0 < loss) (hstrict : exc < packetSignal (D.theta γ) γ φ / 2 - loss)
    (htest : CofinalTests D γ (sideband γ φ) exc) : False := by
  exact targeted_contradiction_budget D hsh hS hP hzero γ φ hφ hreal hstrict
    (htest.toBudget hS (fun τ => by by_cases h : γ = 0 <;> simp [sideband, h, hφ τ]) hloss)

/-- The input from Brauer induction and Hecke continuation. `BrauerOrderData` includes
the completed-factor GRH (`Xi_nonzero`); here we add the unramified log-derivative
matching, using the nonvanishing finite Euler-factor correction. -/
structure BrauerResidueInput {β : Type*} (D : ClassLogDerivatives sh) (P : BrauerOrderData G β) where
  E : β → ℂ → ℂ
  entire : ∀ i, Differentiable ℂ (E i)
  nonzero : ∀ i s, 0 < s.re → E i s ≠ 0
  log_eq : ∀ i s, 1 < s.re → logDeriv (P.F i * E i) s =
    ∑ k, (∑ σ, inducedCharacter (P.H i) (P.ψ i) σ * D.coef σ k) * logDeriv (D.fn k) s

namespace BrauerResidueInput

noncomputable def ofEuler {β : Type*} (D : ClassLogDerivatives sh) (P : BrauerOrderData G β)
    (E : β → ℂ → ℂ) (hE : ∀ i, Differentiable ℂ (E i))
    (hn : ∀ i s, 0 < s.re → E i s ≠ 0)
    (hEuler : ∀ i s, 1 < s.re → logDeriv (P.F i) s + logDeriv (E i) s =
      (trivialIndicator (P.ψ i) : ℂ) / (s - 1) -
        ∑ σ, inducedCharacter (P.H i) (P.ψ i) σ * ∑' pj, classSeriesTerm sh σ s pj) :
    BrauerResidueInput D P where
  E := E
  entire := hE
  nonzero := hn
  log_eq i s hs := induced_logDeriv_of_euler D (P.H i) (P.ψ i) _ _ (P.entire_F i) (hE i) hs
    (P.factors_nonzero_on_right i (by linarith) (by intro h; linarith))
    (hn i s (by linarith)) (hEuler i s hs)

variable {β : Type*} {D : ClassLogDerivatives sh} {P : BrauerOrderData G β} (h : BrauerResidueInput D P)
include h

/-- The residue identity for every factor with the very same `θ` as in the contour formula. -/
theorem order (γ : ℝ) (i : β) :
    (analyticOrderNatAt (P.F i) (1 / 2 + γ * I) : ℂ) =
      ∑ σ, D.theta γ σ * inducedCharacter (P.H i) (P.ψ i) σ :=
  residue_pairing D _ _ _ (P.entire_F i) (h.entire i)
    (fun s hs => mul_ne_zero (P.factors_nonzero_on_right i (by linarith) (by intro he; linarith))
      (h.nonzero i s (by linarith))) γ (h.nonzero i _ (by norm_num)) (h.log_eq i)

theorem signed [Fintype β] (γ : ℝ) :
    ∑ σ, D.theta γ σ * P.character σ = (P.signedOrder (1 / 2 + γ * I) : ℂ) :=
  (P.onLine_order_pairing γ (D.theta γ) (h.order γ)).symm

end BrauerResidueInput

variable {ι : Type*}

/-- Character-targeted tests need only supply a witness if the indicated pairing
is negative. The usual matrix-coefficient tests supply this by `matrix_target`.
Allowing arbitrary larger isotypic witnesses gives the group-specific theorem. -/
def TargetTests (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh) (m exc : ι → ℝ) : Prop :=
  ∀ γ i, (U.pairing (D.theta γ) i).re ≤ -1 →
    ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (D.theta γ) γ (m i) φ ∧ CofinalTests D γ (sideband γ φ) (exc i)

theorem targetTests_of_direct (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh) (m exc : ι → ℝ)
    (ht : ∀ γ i, (U.pairing (D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (D.theta γ) γ (m i) φ ∧
        DirectTests sh γ (sideband γ φ) (exc i)) : TargetTests U D m exc := by
  intro γ i hs
  obtain ⟨φ, hφ, htest⟩ := ht γ i hs
  exact ⟨φ, hφ, htest.toCofinal (fun τ => by by_cases h : γ = 0 <;> simp [sideband, h, hφ.1 τ])⟩

/-- Step-family criterion with a quarter of the guaranteed spectral main term
reserved for the error in the Fourier approximation. -/
theorem posDef_quantized_step (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh)
    (hsh : FrobeniusWeights sh) (hS : SpectralInput D) (hP : PrimeContourInput D)
    (hc : ∀ g σ p, sh (g * σ * g⁻¹) p = sh σ p) (hzero : ∑ σ, D.theta 0 σ = 0)
    (hint : ∀ γ i, ∃ s : ℤ, U.pairing (D.theta γ) i = (s : ℂ))
    (m exc : ι → ℝ) (hgap : ∀ i, exc i < 3 / 16 * m i)
    (hT : ∀ γ i, (U.pairing (D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (D.theta γ) γ (m i) φ ∧
        BudgetedTests D γ (sideband γ φ) (exc i) (packetSignal (D.theta γ) γ φ / 8)) (γ : ℝ) : IsPosDef (D.theta γ) := by
  apply U.posDef_of_nonneg_pairings _ (theta_central_of_weights D hc γ) (theta_inverse D γ)
  intro i
  by_contra! hneg
  obtain ⟨s, hs⟩ := hint γ i
  have hsn : s < 0 := by rw [hs, Complex.intCast_re] at hneg; exact_mod_cast hneg
  have hs' : (U.pairing (D.theta γ) i).re ≤ -1 := by
    rw [hs, Complex.intCast_re]
    exact_mod_cast (show s ≤ -1 by omega)
  obtain ⟨φ, ⟨hφ, hreal, hsig⟩, ht⟩ := hT γ i hs'
  exact targeted_contradiction_budget D hsh hS hP hzero γ φ hφ hreal (by linarith [hgap i]) ht

/-- Direct-packet or vanishing-perturbation criterion. There is no fixed Fourier
loss: take the auxiliary perturbation budget strictly inside the remaining gap. -/
theorem posDef_quantized_smooth (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh)
    (hsh : FrobeniusWeights sh) (hS : SpectralInput D) (hP : PrimeContourInput D)
    (hc : ∀ g σ p, sh (g * σ * g⁻¹) p = sh σ p) (hzero : ∑ σ, D.theta 0 σ = 0)
    (hint : ∀ γ i, ∃ s : ℤ, U.pairing (D.theta γ) i = (s : ℂ))
    (m exc : ι → ℝ) (hgap : ∀ i, exc i < 1 / 4 * m i)
    (hT : TargetTests U D m exc) (γ : ℝ) : IsPosDef (D.theta γ) := by
  apply U.posDef_of_nonneg_pairings _ (theta_central_of_weights D hc γ) (theta_inverse D γ)
  intro i
  by_contra! hneg
  obtain ⟨s, hs⟩ := hint γ i
  have hsn : s < 0 := by rw [hs, Complex.intCast_re] at hneg; exact_mod_cast hneg
  have hs' : (U.pairing (D.theta γ) i).re ≤ -1 := by
    rw [hs, Complex.intCast_re]
    exact_mod_cast (show s ≤ -1 by omega)
  obtain ⟨φ, ⟨hφ, hreal, hsig⟩, ht⟩ := hT γ i hs'
  exact targeted_contradiction D hsh hS hP hzero γ φ hφ hreal (loss := (m i / 4 - exc i) / 2)
    (by linarith [hgap i]) (by linarith [hgap i]) ht

/-- Produce the exact integers for the entire Fourier family from Brauer packets. -/
theorem integer_pairings_of_Brauer {β : Type*} [Fintype β] (U : UnitaryFourierData G ι)
    (D : ClassLogDerivatives sh) (P : ι → BrauerOrderData G β) (h : ∀ i, BrauerResidueInput D (P i))
    (hχ : ∀ i, (P i).character = fun g => (U.rep i g).trace) (γ : ℝ) (i : ι) :
    U.pairing (D.theta γ) i = ((P i).signedOrder (1 / 2 + γ * I) : ℂ) := by
  have hh := (h i).signed γ
  rwa [hχ i] at hh

/-- Matrix-coefficient tests, including the best of the real and imaginary parts
at zero. `exc` can depend on the block; the uniform capstones use a constant family. -/
theorem matrix_coefficient_tests (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh)
    (hc : ∀ g σ p, sh (g * σ * g⁻¹) p = sh σ p) (exc : ι → ℝ)
    (ht : ∀ γ i φ, UnitaryFourierData.IsTarget (D.theta γ) γ (Fintype.card G / (U.d i : ℝ) ^ 2) φ →
      CofinalTests D γ (sideband γ φ) (exc i)) :
    TargetTests U D (fun i => Fintype.card G / (U.d i : ℝ) ^ 2) exc := by
  intro γ i hs
  obtain ⟨φ, hφ⟩ := U.matrix_target D γ i (theta_central_of_weights D hc γ) hs
  exact ⟨φ, hφ, ht γ i φ hφ⟩

private theorem mass_lower_dmax (U : UnitaryFourierData G ι) {dmax : ℕ} (hd : ∀ i, U.d i ≤ dmax)
    (i : ι) : (Fintype.card G : ℝ) / (dmax : ℝ) ^ 2 ≤ Fintype.card G / (U.d i : ℝ) ^ 2 := by
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by exact_mod_cast U.dim_pos i))
  gcongr
  exact_mod_cast hd i

/-- The end-to-end step shortcut at `3|G|/(16 d_max²)`. The conclusion is the
holomorphic continuation of the Brauer-signed Artin product of any nontrivial
irreducible whose Brauer data are supplied. It also returns positivity at *all* heights. -/
theorem artin_entire_quantized_step {β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh)
    (hsh : FrobeniusWeights sh) (hS : SpectralInput D) (hP : PrimeContourInput D)
    (hc : ∀ g σ p, sh (g * σ * g⁻¹) p = sh σ p) (hzero : ∑ σ, D.theta 0 σ = 0)
    (P : ι → BrauerOrderData G β) (h : ∀ i, BrauerResidueInput D (P i))
    (hχ : ∀ i, (P i).character = fun g => (U.rep i g).trace)
    (dmax : ℕ) (hd : ∀ i, U.d i ≤ dmax) (exc : ℝ)
    (hgap : exc < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (ht : ∀ γ i, (U.pairing (D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (D.theta γ) γ (Fintype.card G / (U.d i : ℝ) ^ 2) φ ∧
        BudgetedTests D γ (sideband γ φ) exc (packetSignal (D.theta γ) γ φ / 8))
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    (∀ γ, IsPosDef (D.theta γ)) ∧ (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧ (∀ s, 1 < s.re → Q.signedProduct s = f s)) := by
  have hpos := posDef_quantized_step U D hsh hS hP hc hzero
    (fun γ i => ⟨_, integer_pairings_of_Brauer U D P h hχ γ i⟩)
    (fun i => Fintype.card G / (U.d i : ℝ) ^ 2) (fun _ => exc)
    (fun i => by
      have hh := mul_le_mul_of_nonneg_left (mass_lower_dmax U hd i) (show 0 ≤ (3 / 16 : ℝ) by norm_num)
      exact hgap.trans_le (by convert hh using 1; ring)) ht
  exact ⟨hpos, artinEntireCore Q ρ hρ hirr hnt D.theta hpos hq.order⟩

/-- The end-to-end smooth shortcut at `|G|/(4 d_max²)` with strict inequality. -/
theorem artin_entire_quantized_smooth {β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (U : UnitaryFourierData G ι) (D : ClassLogDerivatives sh)
    (hsh : FrobeniusWeights sh) (hS : SpectralInput D) (hP : PrimeContourInput D)
    (hc : ∀ g σ p, sh (g * σ * g⁻¹) p = sh σ p) (hzero : ∑ σ, D.theta 0 σ = 0)
    (P : ι → BrauerOrderData G β) (h : ∀ i, BrauerResidueInput D (P i))
    (hχ : ∀ i, (P i).character = fun g => (U.rep i g).trace)
    (dmax : ℕ) (hd : ∀ i, U.d i ≤ dmax) (exc : ℝ)
    (hgap : exc < (Fintype.card G : ℝ) / (4 * (dmax : ℝ) ^ 2))
    (ht : TargetTests U D (fun i => Fintype.card G / (U.d i : ℝ) ^ 2) (fun _ => exc))
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    (∀ γ, IsPosDef (D.theta γ)) ∧ (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧ (∀ s, 1 < s.re → Q.signedProduct s = f s)) := by
  have hpos := posDef_quantized_smooth U D hsh hS hP hc hzero
    (fun γ i => ⟨_, integer_pairings_of_Brauer U D P h hχ γ i⟩)
    (fun i => Fintype.card G / (U.d i : ℝ) ^ 2) (fun _ => exc)
    (fun i => by
      have hh := mul_le_mul_of_nonneg_left (mass_lower_dmax U hd i) (show 0 ≤ (1 / 4 : ℝ) by norm_num)
      exact hgap.trans_le (by convert hh using 1; ring)) ht
  exact ⟨hpos, artinEntireCore Q ρ hρ hirr hnt D.theta hpos hq.order⟩

end Shtukas.FrontB.Phase4
