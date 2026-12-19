module

public import Shtukas.FrontBGroupPosDef
public import Shtukas.FrontBPrimeCorrelation

@[expose] public section

/-!
# Front B — Resonant target packet

Provenance: `groupForm_add_const` ↔ raw `w924114` (`P/M63710.lean:29`), `normalized_negative_witness` ↔ raw `w579487` (`P/M63710.lean:73`), `groupForm_re_perturb` ↔ raw `w247923` (`P/M63710.lean:42`), `packet_negative` ↔ raw `w393973` (`P/M70045.lean:30`).
Several proofs are de-obfuscated transcriptions of the Alpöge archive proofs cited above.
-/

/-! Normalization, zero-mode centering, and the three Fourier packets `0, γ, -γ`. -/

open Complex MeasureTheory
open scoped BigOperators Classical

namespace Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G]

theorem groupForm_real_scale (θ φ : G → ℂ) (r : ℝ) :
    groupForm θ (fun τ => (r : ℂ) * φ τ) = ((r ^ 2 : ℝ) : ℂ) * groupForm θ φ := by
  simp only [groupForm, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  push_cast
  ring

theorem normalized_negative_witness {θ : G → ℂ} (h : ¬ IsPosDef θ) :
    ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧ (groupForm θ φ).re < 0 := by
  change ¬ ∀ φ, 0 ≤ (groupForm θ φ).re at h
  push Not at h
  obtain ⟨φ, hφ⟩ := h
  let r : ℝ := 1 + ∑ τ, ‖φ τ‖
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨fun τ => ((r⁻¹ : ℝ) : ℂ) * φ τ, fun τ => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    have hle : ‖φ τ‖ ≤ ∑ x, ‖φ x‖ := Finset.single_le_sum (fun x _ => norm_nonneg (φ x)) (Finset.mem_univ τ)
    dsimp [r]
    linarith
  · rw [groupForm_real_scale, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hφ

theorem groupForm_conj (θ φ : G → ℂ) :
    groupForm (fun σ => starRingEnd ℂ (θ σ)) (fun τ => starRingEnd ℂ (φ τ)) =
      starRingEnd ℂ (groupForm θ φ) := by
  simp only [groupForm, map_sum, map_mul, Complex.conj_conj]

/-- The DC offset that ensures nonnegativity costs nothing when the trivial order is zero. -/
theorem groupForm_add_const (θ e : G → ℂ) (h0 : ∑ σ, θ σ = 0) (c : ℂ) :
    groupForm θ (fun τ => c + e τ) = groupForm θ e := by
  have key (σ : G) : ∑ τ : G, (c + e (σ * τ)) * starRingEnd ℂ (c + e τ) =
      (∑ τ : G, (c * starRingEnd ℂ c + c * starRingEnd ℂ (e τ) + e τ * starRingEnd ℂ c)) +
        ∑ τ : G, e (σ * τ) * starRingEnd ℂ (e τ) := by
    have hs : ∑ τ, e (σ * τ) * starRingEnd ℂ c = ∑ τ, e τ * starRingEnd ℂ c :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
    simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hs]
    ring
  unfold groupForm
  simp_rw [key, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add]

private theorem real_witness_of_real_kernel {θ : G → ℂ} (hreal : ∀ σ, starRingEnd ℂ (θ σ) = θ σ)
    (h : ¬ IsPosDef θ) :
    ∃ x : G → ℝ, (∀ τ, |x τ| ≤ 1) ∧ (groupForm θ (fun τ => (x τ : ℂ))).re < 0 := by
  obtain ⟨φ, hφ, hneg⟩ := normalized_negative_witness h
  have him (σ : G) : (θ σ).im = 0 := by
    have hσ := congrArg Complex.im (hreal σ)
    simp only [Complex.conj_im] at hσ
    linarith
  have hd : (groupForm θ φ).re = (groupForm θ (fun τ => ((φ τ).re : ℂ))).re +
      (groupForm θ (fun τ => ((φ τ).im : ℂ))).re := by
    simp only [groupForm, Complex.re_sum, Complex.mul_re, him, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_add_distrib,
      ← mul_add]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hd] at hneg
  by_cases hre : (groupForm θ (fun τ => ((φ τ).re : ℂ))).re < 0
  · exact ⟨fun τ => (φ τ).re, fun τ => (Complex.abs_re_le_norm _).trans (hφ τ), hre⟩
  · exact ⟨fun τ => (φ τ).im, fun τ => (Complex.abs_im_le_norm _).trans (hφ τ), by linarith⟩

theorem groupForm_perturb (θ φ e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖φ τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖groupForm θ (fun τ => φ τ + e τ) - groupForm θ φ‖ ≤
      (∑ σ, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  unfold groupForm
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ τ : G, (2 * a * b + b ^ 2) := Finset.sum_le_sum fun τ _ => by
      have e1 : (φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
          φ (σ * τ) * starRingEnd ℂ (φ τ) = φ (σ * τ) * starRingEnd ℂ (e τ) +
            e (σ * τ) * starRingEnd ℂ (φ τ) + e (σ * τ) * starRingEnd ℂ (e τ) := by
        rw [map_add]
        ring
      rw [e1]
      refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
      simp only [norm_mul, Complex.norm_conj]
      have hA := (norm_nonneg _).trans (ha τ)
      have hB := (norm_nonneg _).trans (hb τ)
      nlinarith [mul_le_mul (ha (σ * τ)) (hb τ) (norm_nonneg _) hA,
        mul_le_mul (hb (σ * τ)) (ha τ) (norm_nonneg _) hB,
        mul_le_mul (hb (σ * τ)) (hb τ) (norm_nonneg _) hB]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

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

/-- Fourier transform of the hyperbolic envelope, with the positive Fourier sign. -/
noncomputable def envelopeFourier (u₀ T ξ : ℝ) : ℂ := FourierOn T (fun u => u₀ / (u₀ + u)) ξ

private theorem envelope_continuousOn {u₀ T : ℝ} (hu : 0 < u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun u : ℝ => u₀ / (u₀ + u)) (Set.uIcc 0 T) :=
  continuousOn_const.div (continuousOn_const.add continuousOn_id) fun u hx => by
    rw [Set.uIcc_of_le hT] at hx
    exact (show 0 < u₀ + u by linarith [hx.1]).ne'

private theorem integrable_envelope_transform {u₀ T : ℝ} (hu : 0 < u₀) (hT : 0 ≤ T) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => ((u₀ / (u₀ + u) : ℝ) : ℂ) * exp (t * u * I)) volume 0 T :=
  ((continuous_ofReal.comp_continuousOn (envelope_continuousOn hu hT)).mul
    (by fun_prop : Continuous fun u : ℝ => exp (t * u * I)).continuousOn).intervalIntegrable

omit [Group G] [Fintype G] in
theorem packetProfile_integrable (γ : ℝ) (ψ : G → ℂ) {u₀ T : ℝ} (hu : 0 < u₀) (hT : 0 ≤ T) (τ : G) :
    IntervalIntegrable (packetProfile γ ψ u₀ T τ) volume 0 T := by
  have hc : ContinuousOn (fun u : ℝ => u₀ / (u₀ + u) * (1 + (ψ τ * exp (γ * u * I)).re)) (Set.uIcc 0 T) :=
    (envelope_continuousOn hu hT).mul (Continuous.continuousOn (by fun_prop))
  refine (hc.congr fun u hu' => ?_).intervalIntegrable
  rw [Set.uIcc_of_le hT] at hu'
  simp [packetProfile, hu'.1, hu'.2]

theorem packetMass_lower {u₀ T : ℝ} (hu : 1 ≤ u₀) (hT : u₀ ≤ T) :
    Real.log 2 ≤ packetMass u₀ T := by
  have hu' : 0 < u₀ := by linarith
  have h : 1 ≤ T / u₀ := (le_div_iff₀ hu').mpr (by simpa using hT)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 1 + T / u₀ by linarith)
  unfold packetMass
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    mul_nonneg (sub_nonneg.mpr hu) (Real.log_nonneg (show 1 ≤ 1 + T / u₀ by linarith))]

theorem envelopeFourier_zero {u₀ T : ℝ} (hu : 0 < u₀) (hT : 0 ≤ T) :
    envelopeFourier u₀ T 0 = (packetMass u₀ T : ℂ) := by
  unfold envelopeFourier FourierOn
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  calc
    ∫ u in (0 : ℝ)..T, u₀ / (u₀ + u) = u₀ * ∫ u in (0 : ℝ)..T, (u₀ + u)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      exact intervalIntegral.integral_const_mul _ _
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u₀,
        integral_inv_of_pos (by linarith) (by linarith)]
      simp [packetMass, add_div, hu.ne']

private theorem norm_pure_phase (ξ u : ℝ) : ‖exp (ξ * u * I)‖ = 1 := by
  rw [← ofReal_mul]
  exact norm_exp_ofReal_mul_I _

private theorem envelope_deriv {u₀ u : ℝ} (h : u₀ + u ≠ 0) :
    HasDerivAt (fun x : ℝ => u₀ / (u₀ + x)) (-u₀ / (u₀ + u) ^ 2) u :=
  ((hasDerivAt_const u u₀).div ((hasDerivAt_id' u).const_add u₀) h).congr_deriv (by ring)

/-- Off-resonance bound from integration by parts. The two boundary terms plus the variation
of the monotone envelope have numerator exactly 2. -/
theorem envelopeFourier_decay {u₀ T ξ : ℝ} (hu : 0 < u₀) (hT : 0 ≤ T) (hξ : ξ ≠ 0) :
    ‖envelopeFourier u₀ T ξ‖ ≤ 2 / |ξ| := by
  have hξI : (ξ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hξ) I_ne_zero
  have hp (x : ℝ) (hx : x ∈ Set.uIcc 0 T) : 0 < u₀ + x := by
    rw [Set.uIcc_of_le hT] at hx
    linarith [hx.1]
  have hd (x : ℝ) (hx : x ∈ Set.uIcc 0 T) : HasDerivAt (fun y : ℝ => ((u₀ / (u₀ + y) : ℝ) : ℂ))
      ((-u₀ / (u₀ + x) ^ 2 : ℝ) : ℂ) x := (envelope_deriv (hp x hx).ne').ofReal_comp
  have hphase (x : ℝ) (_ : x ∈ Set.uIcc 0 T) : HasDerivAt (fun y : ℝ => exp (ξ * y * I) / (ξ * I))
      (exp (ξ * x * I)) x := by
    have h := ((((hasDerivAt_id' (x : ℂ)).const_mul (ξ : ℂ)).mul_const I).cexp.div_const ((ξ : ℂ) * I)).comp_ofReal
    exact h.congr_deriv (by rw [mul_one, mul_div_assoc, div_self hξI, mul_one])
  have hdInt : ContinuousOn (fun x : ℝ => -u₀ / (u₀ + x) ^ 2) (Set.uIcc 0 T) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun x hx => pow_ne_zero 2 (hp x hx).ne'
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd hphase
    (continuous_ofReal.comp_continuousOn hdInt).intervalIntegrable
    ((by fun_prop : Continuous fun x : ℝ => exp (ξ * x * I)).intervalIntegrable 0 T)
  have hnorm (x : ℝ) : ‖exp (ξ * x * I) / (ξ * I)‖ = 1 / |ξ| := by
    rw [norm_div, norm_pure_phase, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hv : ∫ x in (0 : ℝ)..T, u₀ / (u₀ + x) ^ 2 = 1 - u₀ / (u₀ + T) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -(u₀ / (u₀ + y)))
      (fun x hx => (envelope_deriv (hp x hx).ne').neg.congr_deriv (by ring))]
    · rw [add_zero, div_self hu.ne']
      ring
    · exact (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun x hx => pow_ne_zero 2 (hp x hx).ne').intervalIntegrable
  have hI : ‖∫ x in (0 : ℝ)..T, ((-u₀ / (u₀ + x) ^ 2 : ℝ) : ℂ) * (exp (ξ * x * I) / (ξ * I))‖ ≤
      (1 - u₀ / (u₀ + T)) * (1 / |ξ|) := by
    rw [← hv, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le hT
      (Filter.Eventually.of_forall fun x _ => ?_) ?_
    · rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos hu, abs_of_nonneg (sq_nonneg _)]
    · exact ((continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun x hx => pow_ne_zero 2 (hp x hx).ne').mul continuousOn_const).intervalIntegrable
  have h1 : ‖((u₀ / (u₀ + T) : ℝ) : ℂ)‖ = u₀ / (u₀ + T) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hu.le (by linarith))]
  have h0 : ‖((u₀ / (u₀ + 0) : ℝ) : ℂ)‖ = 1 := by rw [add_zero, div_self hu.ne', ofReal_one, norm_one]
  unfold envelopeFourier FourierOn
  rw [ibp]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hI).trans (le_of_eq ?_))
  rw [norm_mul, norm_mul, hnorm, hnorm, h1, h0]
  ring

omit [Group G] [Fintype G] in
theorem FourierOn_packetProfile (γ : ℝ) (ψ : G → ℂ) {u₀ T : ℝ} (hu : 0 < u₀) (hT : 0 ≤ T) (τ : G) (t : ℝ) :
    FourierOn T (packetProfile γ ψ u₀ T τ) t = envelopeFourier u₀ T t +
      ψ τ / 2 * envelopeFourier u₀ T (t + γ) + starRingEnd ℂ (ψ τ) / 2 * envelopeFourier u₀ T (t - γ) := by
  have hw := integrable_envelope_transform hu hT
  unfold envelopeFourier FourierOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hw t) ((hw (t + γ)).const_mul _),
    ← intervalIntegral.integral_add ((hw t).add ((hw (t + γ)).const_mul _)) ((hw (t - γ)).const_mul _)]
  refine intervalIntegral.integral_congr fun u hu' => ?_
  rw [Set.uIcc_of_le hT] at hu'
  have hc : starRingEnd ℂ (exp (γ * u * I)) = exp (-(γ * u * I)) := by
    rw [← exp_conj]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    ring
  have e1 : exp (((t + γ : ℝ) : ℂ) * u * I) = exp (t * u * I) * exp (γ * u * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : exp (((t - γ : ℝ) : ℂ) * u * I) = exp (t * u * I) * exp (-(γ * u * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [packetProfile, ite_eq_left (show 0 ≤ u ∧ u ≤ T from hu')]
  rw [e1, e2]
  push_cast
  rw [re_eq_add_conj, map_mul, hc]
  ring

noncomputable def packetContribution (θ : ℝ → G → ℂ) (γ : ℝ) (T : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∑ t ∈ ({0, γ, -γ} : Finset ℝ), (groupForm (θ t) (fun τ => FourierOn T (F τ) t)).re

/-- Exact quadratic signal at the three resonances. The zero-height case has only one
resonance, and uses a real witness. -/
theorem packet_negative (θ : ℝ → G → ℂ) (hzero : ∑ σ, θ 0 σ = 0)
    (hsym : ∀ γ σ, θ (-γ) σ = starRingEnd ℂ (θ γ σ)) {γ : ℝ} (hγ : ¬ IsPosDef (θ γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧
      ∀ u₀ T, 0 < u₀ → 0 ≤ T → packetContribution θ γ T (packetProfile γ ψ u₀ T) ≤
        -(κ * packetMass u₀ T ^ 2) + C * (packetMass u₀ T + 1) := by
  by_cases hγ0 : γ = 0
  · subst γ
    have hreal σ : starRingEnd ℂ (θ 0 σ) = θ 0 σ := by simpa using (hsym 0 σ).symm
    obtain ⟨x, hx, hneg⟩ := real_witness_of_real_kernel hreal hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa using hx τ,
      -(groupForm (θ 0) (fun τ => (x τ : ℂ))).re, 0, by linarith, le_rfl, ?_⟩
    intro u₀ T hu hT
    unfold packetContribution
    rw [show ({0, 0, -(0 : ℝ)} : Finset ℝ) = {0} by simp, Finset.sum_singleton]
    let B := packetMass u₀ T
    have heq : (fun τ => FourierOn T (packetProfile 0 (fun τ => (x τ : ℂ)) u₀ T τ) 0) =
        fun τ => (B : ℂ) + (B : ℂ) * x τ := by
      funext τ
      rw [FourierOn_packetProfile _ _ hu hT]
      simp only [add_zero, sub_zero, envelopeFourier_zero hu hT, conj_ofReal]
      dsimp [B]
      ring
    rw [heq, groupForm_add_const _ _ hzero, groupForm_real_scale, Complex.re_ofReal_mul]
    dsimp [B]
    ring_nf
    rfl
  · obtain ⟨φ, hφ, hneg⟩ := normalized_negative_witness hγ
    let N : ℝ := Fintype.card G
    let S (t : ℝ) := ∑ σ, ‖θ t σ‖
    let b := 3 / |γ|
    let d := 2 / |γ|
    have hS t : 0 ≤ S t := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hN : 0 ≤ N := by dsimp [N]; positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ τ,
      -(groupForm (θ γ) φ).re / 2, S 0 * (N * d ^ 2) + (S γ + S (-γ)) * (N * (b + b ^ 2)),
      by linarith, by positivity, ?_⟩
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

end Shtukas.FrontB
