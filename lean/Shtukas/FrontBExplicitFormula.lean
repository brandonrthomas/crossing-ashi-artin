module

public import Shtukas.FrontBTargetPacket

@[expose] public section

/-!
# Front B — Explicit-formula contradiction

Provenance: `tilted_loss_at_most_one` ↔ raw `w509761`, `spectral_perturbation_budget` ↔ raw `w893701`, `correlation_parameter_choice` ↔ raw `w783792` (`P/M45707.lean:9,20,66`), `posDef_from_profile_approximation` ↔ raw `w184098` (`P/M71019.lean`). `SpectralInput`/`PrimeContourInput` are field-for-field the raw statements of `w055356,w199773,w395792,w454395,w689551` resp. `w809984,w723341,w668633,w760272`.
Several proofs are de-obfuscated transcriptions of the Alpöge archive proofs cited above.
-/

/-! The Stage 4B analytic interface and the full parameter/contradiction argument.
The analytic interfaces are explicit hypotheses, not new declarations of unconditional facts. -/

open MeasureTheory Complex
open scoped BigOperators Classical

namespace Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

/-- Analytic estimates on log derivatives: local Poisson packets, Fourier error tightness,
and the quadratic energy comparisons. -/
structure SpectralInput (D : ClassLogDerivatives sh) : Prop where
  conjugate_theta : ∀ γ σ, D.theta (-γ) σ = starRingEnd ℂ (D.theta γ σ)
  poisson_packets : ∀ (γ : ℝ) (ψ : G → ℂ), (∀ τ, ‖ψ τ‖ ≤ 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u₀ : ℝ, 1 ≤ u₀ → u₀ ≤ T →
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ shift, 0 < shift → shift ≤ δ₀ →
        D.spectralFunctional T shift (packetProfile γ ψ u₀ T) ≤
          Real.pi * packetContribution D.theta γ T (packetProfile γ ψ u₀ T) +
            C * (packetMass u₀ T + 1)) ∧
      ∀ shift, 0 < shift → shift ≤ 1 →
        D.spectralEnergy T shift (packetProfile γ ψ u₀ T) ≤ ENNReal.ofReal (C * packetMass u₀ T ^ 2)
  small_fourier_error : ∀ η : ℝ, 0 < η → ∃ e₀ : ℝ, 0 < e₀ ∧
    ∀ (e M T shift : ℝ) (F : G → ℝ → ℝ), 0 < e → e ≤ e₀ → 0 ≤ M → 0 < shift → shift ≤ 1 →
      (∀ τ t, ‖FourierOn T (F τ) t‖ ≤ M * e ∧ (t ≠ 0 → ‖FourierOn T (F τ) t‖ ≤ M / |t|)) →
      D.spectralEnergy T shift F ≤ ENNReal.ofReal (η * M ^ 2)
  energy_add : ∀ {T shift : ℝ} {P Q : G → ℝ → ℝ},
    (∀ τ, IntervalIntegrable (P τ) volume 0 T) → (∀ τ, IntervalIntegrable (Q τ) volume 0 T) →
    D.spectralEnergy T shift (P + Q) ≤ 2 * D.spectralEnergy T shift P + 2 * D.spectralEnergy T shift Q
  perturb : ∀ {T shift : ℝ} {F P : G → ℝ → ℝ}, 0 < shift →
    (∀ τ, IntervalIntegrable (F τ) volume 0 T) → (∀ τ, IntervalIntegrable (P τ) volume 0 T) →
    D.spectralEnergy T shift F ≠ ⊤ → D.spectralEnergy T shift P ≠ ⊤ →
    |D.spectralFunctional T shift (F + P) - D.spectralFunctional T shift F| ≤
      D.coefficientMass * (2 * √((D.spectralEnergy T shift F).toReal * (D.spectralEnergy T shift P).toReal) +
        (D.spectralEnergy T shift P).toReal)

/-- Contour formula, comparison of residue masses, and lower-order contour/prime costs.
Relative to raw `w809984`/`w760272`, the `FrobeniusWeights` premise is not repeated in the fields
(it is a separate hypothesis of the consumers); `trivial_contour_lower` fixes the existential
constant of raw `w668633` to `8π`, the value chosen in its raw proof (`P/M35945.lean:21`). -/
structure PrimeContourInput (D : ClassLogDerivatives sh) : Prop where
  explicit_formula : ∀ {T shift : ℝ} {F : G → ℝ → ℝ}, 0 < T → 0 < shift → shift ≤ 1 / 4 →
    SupportedBV T F → dampedCorrelation sh 0 T shift (primeProfile F) =
      tiltedMassTerm T shift F + (1 / (2 * Real.pi)) * trivialContourTerm T shift F -
        (1 / (2 * Real.pi)) * D.spectralFunctional T shift F
  tilt_comparison : ∀ {T shift : ℝ} {F : G → ℝ → ℝ}, 0 ≤ T → 0 ≤ shift → SupportedBV T F →
    (∀ τ u, 0 ≤ F τ u) → Real.exp (-(shift * T)) * trivialMassTerm T (primeProfile F) ≤
      tiltedMassTerm T shift F
  trivial_contour_lower : ∀ {T shift : ℝ} {F : G → ℝ → ℝ}, 0 < T → 0 < shift → shift ≤ 1 / 4 →
    SupportedBV T F → -(8 * Real.pi * profileEnergy T F) ≤ trivialContourTerm T shift F
  small_primes : ∀ K₀ : ℕ, ∃ K : ℝ, ∀ (T shift : ℝ) (F : G → ℝ → ℝ), 0 < T → 0 ≤ shift →
    SupportedBV T F → (∀ τ u, 0 ≤ F τ u) → dampedCorrelation sh 0 T shift (primeProfile F) ≤
      primeCorrelation sh K₀ T (primeProfile F) + K * profileEnergy T F

/-- `M90937`: isolating the packet contribution and passing to small positive contour shifts. -/
theorem negative_spectral_profile (D : ClassLogDerivatives sh) (hS : SpectralInput D)
    (hzero : ∑ σ, D.theta 0 σ = 0) {γ : ℝ} (hneg : ¬ IsPosDef (D.theta γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧
    ∀ T u₀ : ℝ, 1 ≤ u₀ → u₀ ≤ T →
      (∀ τ, IntervalIntegrable (packetProfile γ ψ u₀ T τ) volume 0 T) ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ shift, 0 < shift → shift ≤ δ₀ →
        D.spectralFunctional T shift (packetProfile γ ψ u₀ T) ≤
          -(κ * packetMass u₀ T ^ 2) + C * (packetMass u₀ T + u₀)) ∧
      ∀ shift, 0 < shift → shift ≤ 1 →
        D.spectralEnergy T shift (packetProfile γ ψ u₀ T) ≤ ENNReal.ofReal (C * packetMass u₀ T ^ 2) := by
  obtain ⟨ψ, hψ, k, C₀, hk, hC₀, hp⟩ := packet_negative D.theta hzero hS.conjugate_theta hneg
  obtain ⟨C₁, hC₁, hspec⟩ := hS.poisson_packets γ ψ hψ
  refine ⟨ψ, hψ, Real.pi * k, Real.pi * C₀ + C₁, by positivity, by positivity, ?_⟩
  intro T u₀ hu hT
  have hu' : 0 < u₀ := by linarith
  have hT' : 0 ≤ T := by linarith
  obtain ⟨⟨δ₀, hδ₀, h⟩, hE⟩ := hspec T u₀ hu hT
  refine ⟨fun τ => packetProfile_integrable γ ψ hu' hT' τ, ⟨δ₀, hδ₀, ?_⟩, ?_⟩
  · intro shift hs hs'
    have hb := mul_le_mul_of_nonneg_left (hp u₀ T hu' hT') Real.pi_pos.le
    have hC : 0 ≤ Real.pi * C₀ + C₁ := by positivity
    nlinarith [h shift hs hs', mul_nonneg hC (sub_nonneg.mpr hu)]
  · intro shift hs hs'
    exact (hE shift hs hs').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg Real.pi_pos.le hC₀]) (sq_nonneg _)))

private theorem tilted_loss_at_most_one {x R : ℝ} (hx : 0 ≤ x) (h : x * |R| ≤ 1) :
    R - 1 ≤ Real.exp (-x) * R := by
  rcases le_or_gt 0 R with hr | hr
  · have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) hr
    rw [abs_of_nonneg hr] at h
    linarith
  · have h₁ : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith [mul_le_mul_of_nonpos_right h₁ hr.le]

/-- Allocate exactly one quarter of the negative main term to the two Fourier errors. -/
theorem spectral_perturbation_budget {κ A C : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ budget : ℝ, 0 < budget ∧ ∀ (B : ℝ) (Z Z' : ENNReal),
      Z ≤ ENNReal.ofReal (C * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (budget / 4 * B ^ 2) + 2 * ENNReal.ofReal (budget / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  let a := min 1 (κ / (4 * (A + 1) * (2 * √C + 1)))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha' : a ≤ 1 := min_le_left _ _
  have haK : a * (4 * (A + 1) * (2 * √C + 1)) ≤ κ := by
    apply (le_div_iff₀ (by positivity)).mp
    exact min_le_right _ _
  refine ⟨a ^ 2, by positivity, fun B Z Z' hZ hZ' => ?_⟩
  have h₁ : Z.toReal ≤ C * B ^ 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hZ
  have h₂ : Z'.toReal ≤ a ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (a ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (a ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (a ^ 2 * B ^ 2) := by
      have : a ^ 2 * B ^ 2 = 4 * (a ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have hs : √(Z.toReal * Z'.toReal) ≤ √C * a * B ^ 2 := by
    have hsq : (√C * a * B ^ 2) ^ 2 = (C * B ^ 2) * (a ^ 2 * B ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC]
      ring
    rw [← Real.sqrt_sq (show 0 ≤ √C * a * B ^ 2 by positivity), hsq]
    exact Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ ENNReal.toReal_nonneg (by positivity))
  have hcoef : A * (2 * (√C * a) + a ^ 2) ≤ κ / 4 := by
    nlinarith [mul_nonneg (mul_nonneg hA ha.le) (sub_nonneg.mpr ha'), mul_nonneg (Real.sqrt_nonneg C) ha.le]
  calc
    _ ≤ A * (2 * (√C * a * B ^ 2) + a ^ 2 * B ^ 2) := by gcongr
    _ = (A * (2 * (√C * a) + a ^ 2)) * B ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg B)

/-- Exact two-scale selection: first choose the logarithmic ratio, then take `T` large.
At fixed `ε, δ` the quadratic correlation error need not be little-o. -/
theorem correlation_parameter_choice {κ : ℝ} (hκ : 0 < κ) (C A C₁ S : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀,
      1 ≤ 2 * ε * T ∧
      1 + (1 / (2 * Real.pi)) * C * (packetMass (2 * ε * T) T + 2 * ε * T) +
        approximationError A C₁ ε δ T + S * (2 * ε * T) <
        (1 / (2 * Real.pi)) * (3 / 4 * κ) * packetMass (2 * ε * T) T ^ 2 := by
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let k := c * (3 / 4 * κ)
  have hk : 0 < k := by dsimp [k]; positivity
  let L := (|A| * |C₁| + 3) / k + 3
  have hL : 3 ≤ L := by
    dsimp [L]
    linarith [show 0 ≤ (|A| * |C₁| + 3) / k by positivity]
  have hb : |A| * |C₁| * L + 3 ≤ k * L ^ 2 := by
    have hb₁ : |A| * |C₁| + 3 ≤ k * L := by
      dsimp [L]
      rw [mul_add, mul_div_cancel₀ _ hk.ne']
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hb₁ (show 0 ≤ L by linarith)]
  have heL : 5 < Real.exp L := by nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ L by linarith)]
  let ε := 1 / (2 * (Real.exp L - 1))
  have hε : 0 < ε := by dsimp [ε]; exact one_div_pos.mpr (by linarith)
  have hε' : ε < 1 / 8 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hExp : 1 + 1 / (2 * ε) = Real.exp L := by dsimp [ε]; field_simp; ring
  have logL : Real.log (1 + 1 / (2 * ε)) = L := by rw [hExp, Real.log_exp]
  let δ := 1 / ((|A| + 1) * Real.exp L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let M := |c * C| * (L + 1) + |A| * (1 + |C₁|) + |S|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨ε, hε, hε', δ, hδ, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have hT' : 0 < T := zero_lt_one.trans_le ((le_max_left _ _).trans hT)
  let u := 2 * ε * T
  have hu : M + 1 ≤ u := by
    have hb' : (M + 1) / (2 * ε) ≤ T := (le_max_right _ _).trans hT
    have hb'' := (div_le_iff₀ (show 0 < 2 * ε by positivity)).mp hb'
    simpa [u, mul_comm T] using hb''
  have hu' : 1 ≤ u := by linarith
  refine ⟨hu', ?_⟩
  have hB : packetMass u T = u * L := by
    rw [packetMass, show T / u = 1 / (2 * ε) by dsimp [u]; field_simp, logL]
  have hδExp : δ * Real.exp L = 1 / (|A| + 1) := by dsimp [δ]; field_simp
  change 1 + c * C * (packetMass u T + u) + approximationError A C₁ ε δ T + S * u < k * packetMass u T ^ 2
  unfold approximationError
  change 1 + c * C * (packetMass u T + u) + A * (u ^ 2 *
    (|C₁| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) + (1 + |C₁|) * u) + S * u < _
  rw [hB, logL, hExp, hδExp]
  have hdelta : A * (u ^ 2 * (1 / (|A| + 1))) ≤ u ^ 2 := by
    rw [show A * (u ^ 2 * (1 / (|A| + 1))) = u ^ 2 * (A / (|A| + 1)) by ring]
    exact mul_le_of_le_one_right (sq_nonneg u) ((div_le_one (by positivity)).2 (by linarith [le_abs_self A]))
  have hlin : c * C * (u * L + u) + A * ((1 + |C₁|) * u) + S * u ≤ M * u := by
    have e : c * C * (u * L + u) = c * C * ((L + 1) * u) := by ring
    rw [e]
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (c * C)) (show 0 ≤ (L + 1) * u by positivity),
      mul_le_mul_of_nonneg_right (le_abs_self A) (show 0 ≤ (1 + |C₁|) * u by positivity),
      mul_le_mul_of_nonneg_right (le_abs_self S) (show 0 ≤ u by positivity)]
  have hquad : (|A| * |C₁| * L + 3) * u ^ 2 ≤ k * (u * L) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg u)]
  have hlin' : 1 + M * u < 2 * u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ u by positivity),
      one_le_mul_of_one_le_of_one_le hu' hu']
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) (show 0 ≤ u ^ 2 * (|C₁| * L) by positivity)]

/-- `M71019`: combine the exact approximation output, residue mass, two perturbations,
small-prime truncation, and explicit formula. All approximations are chosen before the final
contour shift; in particular the contour shift is not the raw hypothesis's `δ`. -/
theorem posDef_from_profile_approximation (D : ClassLogDerivatives sh)
    (hS : SpectralInput D) (hP : PrimeContourInput D) (hzero : ∑ σ, D.theta 0 σ = 0)
    (approx : ∀ γ (ψ : G → ℂ), (∀ τ, ‖ψ τ‖ ≤ 1) → PacketApproximation sh γ ψ) (γ : ℝ) :
    IsPosDef (D.theta γ) := by
  by_contra hneg
  obtain ⟨ψ, hψ, κ, C, hκ, hC, hmain⟩ := negative_spectral_profile D hS hzero hneg
  obtain ⟨C₀, hC₀, happ⟩ := approx γ ψ hψ
  have hcoef : 0 ≤ D.coefficientMass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨r, hr, hbudget⟩ := spectral_perturbation_budget hκ hcoef hC
  obtain ⟨e₂, he₂, herr₂⟩ := hS.small_fourier_error (r / (4 * (C₀ * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e₂))
  have hm₄ : 4 ≤ m := by exact_mod_cast ((le_max_left _ _).trans hm.le)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hme₂ : 1 / (m : ℝ) ≤ e₂ := by
    have hc := (div_lt_iff₀ he₂).mp ((le_max_right _ _).trans_lt hm)
    exact (div_le_iff₀ hm0).mpr (by linarith)
  obtain ⟨e₁, he₁, herr₁⟩ := hS.small_fourier_error (r / (4 * (C₀ * m) ^ 2)) (by positivity)
  let β : ℝ := min e₁ (1 / (4 * m))
  have hβ : 0 < β := lt_min he₁ (by positivity)
  obtain ⟨K₀, A, C₁, happrox⟩ := happ m β hm₄ hβ (min_le_right _ _)
  obtain ⟨K, hcut⟩ := hP.small_primes K₀
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  let S := (|K| + c * |8 * Real.pi|) * C₀
  obtain ⟨ε, hε, hε', δ, hδ, T₀, hT₀, hchoice⟩ := correlation_parameter_choice hκ C A C₁ S
  obtain ⟨T, hT, F, P, Q, hBV, hF, hFenergy, heq, hPQ, hP₁, hQ₁, hcorr⟩ :=
    happrox ε δ T₀ hε hε' hδ
  obtain ⟨hu, hstrict⟩ := hchoice T hT
  have hT' : 0 < T := zero_lt_one.trans_le (hT₀.trans hT)
  let u := 2 * ε * T
  let B := packetMass u T
  have huT : u ≤ T := by dsimp [u]; nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * ε by linarith) hT'.le]
  have hB : 0 ≤ B := (Real.log_nonneg (by norm_num)).trans (packetMass_lower hu huT)
  obtain ⟨hint, ⟨δ₀, hδ₀, htarget⟩, htarget_energy⟩ := hmain T u hu huT
  let R := trivialMassTerm T (primeProfile F)
  let shift := min (min δ₀ (1 / 4)) (1 / (T * (|R| + 1)))
  have hs : 0 < shift := lt_min (lt_min hδ₀ (by norm_num)) (by positivity)
  have hsδ₀ : shift ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hs4 : shift ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hs1 : shift ≤ 1 := hs4.trans (by norm_num)
  have hloss : (shift * T) * |R| ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < T * (|R| + 1) by positivity)).mp
      (show shift ≤ 1 / (T * (|R| + 1)) from min_le_right _ _)
    nlinarith [mul_nonneg hs.le hT'.le]
  have htilt : R - 1 ≤ tiltedMassTerm T shift F :=
    (tilted_loss_at_most_one (mul_nonneg hs.le hT'.le) hloss).trans (hP.tilt_comparison hT'.le hs.le hBV hF)
  have eP := herr₁ β (C₀ * m * B) T shift P hβ (min_le_left _ _) (by positivity) hs hs1 hP₁
  have eQ := herr₂ (1 / (m : ℝ)) (C₀ * (1 + |γ|) * B) T shift Q (by positivity) hme₂ (by positivity) hs hs1
    (fun τ t => ⟨by rw [mul_one_div]; exact (hQ₁ τ t).1, (hQ₁ τ t).2⟩)
  rw [show r / (4 * (C₀ * m) ^ 2) * (C₀ * m * B) ^ 2 = r / 4 * B ^ 2 by field_simp] at eP
  rw [show r / (4 * (C₀ * (1 + |γ|)) ^ 2) * (C₀ * (1 + |γ|) * B) ^ 2 = r / 4 * B ^ 2 by field_simp] at eQ
  have eAdd := (hS.energy_add (fun τ => (hPQ τ).1) (fun τ => (hPQ τ).2)).trans
    (show _ ≤ 2 * ENNReal.ofReal (r / 4 * B ^ 2) + 2 * ENNReal.ofReal (r / 4 * B ^ 2) by gcongr)
  have eTarget := htarget_energy shift hs hs1
  have eTargetFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top eTarget
  have hpart : (2 : ENNReal) * ENNReal.ofReal (r / 4 * B ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have eAddFin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hpart, hpart⟩) eAdd
  have hSpecErr := (hS.perturb (P := P + Q) hs hint
    (fun τ => (hPQ τ).1.add (hPQ τ).2) eTargetFin eAddFin).trans
    (hbudget B _ _ eTarget eAdd)
  have hFsum : F = packetProfile γ ψ u T + (P + Q) := by
    funext τ t
    simp only [Pi.add_apply]
    rw [heq τ t]
    ring
  rw [← hFsum] at hSpecErr
  have hsAt : D.spectralFunctional T shift F ≤ -(κ * B ^ 2) + C * (B + u) + κ / 4 * B ^ 2 := by
    linarith [(abs_le.mp hSpecErr).2, htarget shift hs hsδ₀]
  have hE : 0 ≤ profileEnergy T F :=
    Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg hT'.le (fun _ _ => sq_nonneg _)
  have hsmall := hcut T shift F hT' hs.le hBV hF
  have hcont := hP.trivial_contour_lower hT' hs hs4 hBV
  have hformula := hP.explicit_formula hT' hs hs4 hBV
  have hLin : K * profileEnergy T F + c * (8 * Real.pi * profileEnergy T F) ≤ S * u := by
    calc
      _ ≤ |K| * profileEnergy T F + c * (|8 * Real.pi| * profileEnergy T F) := by
        gcongr <;> exact le_abs_self _
      _ = (|K| + c * |8 * Real.pi|) * profileEnergy T F := by ring
      _ ≤ _ := by dsimp [S]; nlinarith [mul_le_mul_of_nonneg_left hFenergy (show 0 ≤ |K| + c * |8 * Real.pi| by positivity)]
  have hFinal : c * (3 / 4 * κ) * B ^ 2 ≤ 1 + c * C * (B + u) + approximationError A C₁ ε δ T + S * u := by
    nlinarith [mul_le_mul_of_nonneg_left hcont hc.le, mul_le_mul_of_nonneg_left hsAt hc.le]
  exact (not_lt_of_ge hFinal) hstrict

/-- Expose the exact Stage 4B arithmetic seam. `w789340` is supplied as a hypothesis;
no claim is made that the raw shifted correlation bound is known unconditionally.
The proof is the composition `posDef_from_profile_approximation … (hApprox hQ hGood)`: all use of
`hQ` passes through the seam `ApproximationFromCorrelation` (the statement of raw `w789340`). -/
theorem posDef_from_shifted_prime_powers (D : ClassLogDerivatives sh) (hS : SpectralInput D)
    (hP : PrimeContourInput D) (hzero : ∑ σ, D.theta 0 σ = 0) (hApprox : ApproximationFromCorrelation sh)
    (hQ : ShiftedPrimePowerBound sh) (hGood : FrobeniusWeights sh) (γ : ℝ) : IsPosDef (D.theta γ) :=
  posDef_from_profile_approximation D hS hP hzero (hApprox hQ hGood) γ

/-- One-sided little-o suffices even on a cofinal family of profile masses; no two-sided
control of the centered prime excess is needed. -/
theorem quadratic_gap_on_cofinal_masses {κ C : ℝ} (hκ : 0 < κ) (excess err : ℝ → ℝ)
    (hcofinal : ∀ R : ℝ, ∃ B ≥ R, κ * B ^ 2 ≤ C * (1 + B) + excess B)
    (hupper : ∀ B ≥ 1, excess B ≤ err B)
    (hsmall : ∀ η > 0, ∃ R : ℝ, ∀ B ≥ R, err B ≤ η * B ^ 2) : False := by
  obtain ⟨R, hR⟩ := hsmall (κ / 2) (by positivity)
  obtain ⟨B, hB, hgap⟩ := hcofinal (max (max R 1) (8 * (|C| + 1) / κ))
  have hR' := ((le_max_left R 1).trans (le_max_left _ _)).trans hB
  have hB1 := ((le_max_right R 1).trans (le_max_left _ _)).trans hB
  have hbig := (div_le_iff₀ hκ).mp (show 8 * (|C| + 1) / κ ≤ B from (le_max_right _ _).trans hB)
  have hmult := mul_le_mul_of_nonneg_right hbig (show 0 ≤ B by linarith)
  have hbound := mul_le_mul_of_nonneg_right (le_abs_self C) (show 0 ≤ 1 + B by linarith)
  have hlin := mul_le_mul_of_nonneg_left (show 1 + B ≤ 2 * B by linarith) (abs_nonneg C)
  nlinarith [hupper B hB1, hR B hR', hgap, hmult, hbound, hlin,
    mul_nonneg (abs_nonneg C) (show 0 ≤ B by linarith)]

/-- In particular a centered `O(B)` *upper* error cannot cover a positive quadratic signal. -/
theorem quadratic_gap_with_linear_error {κ C K : ℝ} (hκ : 0 < κ) (excess : ℝ → ℝ)
    (hcofinal : ∀ R : ℝ, ∃ B ≥ R, κ * B ^ 2 ≤ C * (1 + B) + excess B)
    (hupper : ∀ B ≥ 1, excess B ≤ K * B) : False := by
  refine quadratic_gap_on_cofinal_masses hκ excess (fun B => K * B) hcofinal hupper ?_
  intro η hη
  refine ⟨max 1 ((|K| + 1) / η), fun B hB => ?_⟩
  have hB' : 0 ≤ B := zero_le_one.trans ((le_max_left _ _).trans hB)
  have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hB)
  nlinarith [mul_le_mul_of_nonneg_right h hB', mul_le_mul_of_nonneg_right (le_abs_self K) hB']

end Shtukas.FrontB
