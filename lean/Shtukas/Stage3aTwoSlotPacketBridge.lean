module

public import Shtukas.FrontBArtinBridge
public import Shtukas.FrontBPhase4QuantizedArtinShortcut
public import Shtukas.Option4ScalarArtinGate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Common-time packets and the two quantized gates. Mathematical provenance:
Alpöge, `project-zeros/P/M45704`, `M32764`, `M71019`. The packet itself contains
no inequality about primes or spectral residues. -/

noncomputable section
open Filter MeasureTheory Complex
open scoped BigOperators Topology
open Shtukas.FrontB Shtukas.FrontB.Phase4
open Shtukas.Option4

namespace Shtukas.Stage3a

/-- A shape, independent of the prime side. `F` is the profile before the
multiplication by `exp(u/2)`. One function is used at both slots. -/
structure TwoSlotPacket (G : Type*) where
  T : ℝ
  u₀ : ℝ
  F : G → ℝ → ℝ
  one_le : 1 ≤ u₀
  scale_le : u₀ ≤ T
  regular : SupportedBV T F
  nonneg : ∀ τ u, 0 ≤ F τ u

/-- Iterating inverse arithmetic Frobenius: the conclusion is in the *same*
residue ring, not a congruence modulo a higher power of the prime. -/
theorem residue_frobenius_iterate {G R k : Type*} [Group G] [CommRing R] [CommRing k]
    [MulSemiringAction G R] (red : R →+* k) (c : G) (p : ℕ)
    (h : ∀ x, (red (c⁻¹ • x)) ^ p = red x) (j : ℕ) (x : R) :
    (red (c⁻¹ ^ j • x)) ^ (p ^ j) = red x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' c⁻¹, mul_smul, pow_succ' p j, pow_mul, h, ih]

/-- Coefficientwise local relation for a Kronecker pair. Both legs get the
same power; tensor multiplication does not add their valuation gains. -/
theorem residue_frobenius_tensor {G R k X Y : Type*} [Group G] [CommRing R] [CommRing k]
    [MulSemiringAction G R] (red : R →+* k) (c : G) (p : ℕ)
    (h : ∀ x, (red (c⁻¹ • x)) ^ p = red x) (j : ℕ)
    (a : X → R) (b : Y → R) (i : X) (l : Y) :
    (red ((c⁻¹ ^ j • a i) * (c⁻¹ ^ j • b l))) ^ (p ^ j) = red (a i * b l) := by
  rw [map_mul, mul_pow, residue_frobenius_iterate red c p h j (a i),
    residue_frobenius_iterate red c p h j (b l), map_mul]

theorem square_not_higher_congruence : (3 : ZMod (2 ^ 2)) ^ (2 ^ 2 : ℕ) ≠ 3 := by decide

/-- The exact triangle term for the unsigned square continuum. Taking one
copy per group label gives `|G| B²/4`. This is calculus, not Chebotarev. -/
theorem square_triangle (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) :
    (∫ u in (0 : ℝ)..T, f u * (∫ v in (0 : ℝ)..u, f v) / 2) = (∫ u in (0 : ℝ)..T, f u) ^ 2 / 4 := by
  let A (u : ℝ) := ∫ v in (0 : ℝ)..u, f v
  have hA (u : ℝ) : HasDerivAt A (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun u => (hA u).continuousAt
  have hd (u : ℝ) : HasDerivAt (fun v => A v ^ 2 / 4) (f u * A u / 2) u := by
    convert ((hA u).pow 2).div_const 4 using 1
    ring
  have hc := ((hf.mul hAc).div_const 2).intervalIntegrable (μ := volume) (0 : ℝ) T
  simpa only [A, intervalIntegral.integral_same, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hc)

section Synchronization

variable {G : Type*} [Group G] [Fintype G]

/-- The bilinear read, before the scalar factor `p^(-j/2)` is applied. -/
def delayedForm (T d : ℝ) (c : G) (X Y : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, X τ (u - d) * Y (c * τ) u

theorem delayedForm_add_left {T : ℝ} (hT : 0 ≤ T) (d : ℝ) (c : G) {X Y Z : G → ℝ → ℝ}
    (hX : ∀ g, BoundedMeas (X g)) (hY : ∀ g, BoundedMeas (Y g)) (hZ : ∀ g, BoundedMeas (Z g)) :
    delayedForm T d c (X + Y) Z = delayedForm T d c X Z + delayedForm T d c Y Z := by
  unfold delayedForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := intervalIntegral.integral_add ((((hX τ).shift d).mul (hZ (c * τ))).intervalIntegrable hT)
    ((((hY τ).shift d).mul (hZ (c * τ))).intervalIntegrable hT)
  simp only [Pi.add_apply, add_mul]
  exact h

theorem delayedForm_add_right {T : ℝ} (hT : 0 ≤ T) (d : ℝ) (c : G) {X Y Z : G → ℝ → ℝ}
    (hX : ∀ g, BoundedMeas (X g)) (hY : ∀ g, BoundedMeas (Y g)) (hZ : ∀ g, BoundedMeas (Z g)) :
    delayedForm T d c X (Y + Z) = delayedForm T d c X Y + delayedForm T d c X Z := by
  unfold delayedForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := intervalIntegral.integral_add ((((hX τ).shift d).mul (hY (c * τ))).intervalIntegrable hT)
    ((((hX τ).shift d).mul (hZ (c * τ))).intervalIntegrable hT)
  simp only [Pi.add_apply, mul_add]
  exact h

theorem delayedForm_smul_left (T d : ℝ) (c : G) (r : ℝ) (X Y : G → ℝ → ℝ) :
    delayedForm T d c (r • X) Y = r * delayedForm T d c X Y := by
  rw [delayedForm, delayedForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul]

theorem delayedForm_smul_right (T d : ℝ) (c : G) (r : ℝ) (X Y : G → ℝ → ℝ) :
    delayedForm T d c X (r • Y) = r * delayedForm T d c X Y := by
  rw [delayedForm, delayedForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, intervalIntegral.integral_const_mul]

/-- Simultaneous right-translation commutes with the left Frobenius shift. -/
theorem delayedForm_right_invariant (T d : ℝ) (c k : G) (X Y : G → ℝ → ℝ) :
    delayedForm T d c (fun τ => X (τ * k)) (fun τ => Y (τ * k)) = delayedForm T d c X Y := by
  exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun τ => by simp [mul_assoc]

open Classical in
/-- Squaring the Frobenius label pushes the original law forward. In particular
one must not draw a fresh uniform label after squaring. -/
theorem square_weight_pushforward (w test : G → ℝ) :
    (∑ c : G, w c * test (c ^ 2)) =
      ∑ g : G, (∑ c ∈ Finset.univ.filter (fun c : G => c ^ 2 = g), w c) * test g := by
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (c ^ 2)]
  · simp
  · intro g _ hg
    simp [Ne.symm hg]
  · simp

end Synchronization

namespace TwoSlotPacket

variable {G : Type*}

/-- The unmodulated envelope's mass, not either one of the two trivial masses. -/
def B (P : TwoSlotPacket G) : ℝ := packetMass P.u₀ P.T

theorem B_pos (P : TwoSlotPacket G) : 0 < P.B :=
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (packetMass_lower P.one_le P.scale_le)

/-- The exact smooth profile, with no error of approximation. -/
def smooth (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (T u : ℝ)
    (hu : 1 ≤ u) (huT : u ≤ T) : TwoSlotPacket G where
  T := T
  u₀ := u
  F := packetProfile γ ψ u T
  one_le := hu
  scale_le := huT
  regular := packet_supportedBV γ ψ (by linarith) (by linarith)
  nonneg := by
    intro τ t
    unfold packetProfile
    split
    · rename_i ht
      apply mul_nonneg (div_nonneg (by linarith) (by linarith [ht.1]))
      have he : ‖Complex.exp (γ * t * I)‖ = 1 := by rw [Complex.norm_exp]; simp
      have hc := Complex.abs_re_le_norm (ψ τ * Complex.exp (γ * t * I))
      rw [norm_mul, he, mul_one] at hc
      linarith [(neg_abs_le _ : -|(ψ τ * Complex.exp (γ * t * I)).re| ≤ _), hψ τ]
    · exact le_rfl

variable [Group G] [Fintype G]

/-- Both factors are evaluated on the same sample `(τ,u)`. The twist is on
    the left of the group label, including `c^2`, not another choice of `c`. -/
def overlap (P : TwoSlotPacket G) (c : G) (p j : ℕ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..P.T,
    primeProfile P.F τ (u - j * Real.log p) * primeProfile P.F (c ^ j * τ) u * Real.exp (-u)

theorem overlap_unweight (P : TwoSlotPacket G) (c : G) (p j : ℕ) :
    P.overlap c p j = ratio p ^ j * delayedForm P.T (j * Real.log p) (c ^ j) P.F P.F := by
  rw [overlap, delayedForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have he : Real.exp ((u - j * Real.log p) / 2) * Real.exp (u / 2) * Real.exp (-u) = ratio p ^ j := by
    rw [ratio, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [primeProfile]
  rw [← he]
  ring

open Classical in
/-- These are exactly the rational primes admitted in the promoted `correlationPowers`. -/
def primes (P : TwoSlotPacket G) (K : ℕ) : Finset ℕ :=
  (Finset.Iic ⌊Real.exp P.T⌋₊).filter fun p => p.Prime ∧ K < p

open Classical in
/-- One rational prime's contribution, retaining both `p` and `p²` where in range. -/
def localPair (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 ⌊P.T / Real.log p⌋₊).filter (· ≤ 2),
    Real.log p * ∑ c : G, sh c p * P.overlap c p j

theorem localPair_split (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (p : ℕ) :
    P.localPair sh p =
      (if 1 ≤ ⌊P.T / Real.log p⌋₊ then Real.log p * ∑ c : G, sh c p * P.overlap c p 1 else 0) +
      (if 2 ≤ ⌊P.T / Real.log p⌋₊ then Real.log p * ∑ c : G, sh c p * P.overlap c p 2 else 0) := by
  classical
  let J := ⌊P.T / Real.log p⌋₊
  have h : (Finset.Icc 1 J).filter (· ≤ 2) = ({1, 2} : Finset ℕ).filter (· ≤ J) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  unfold localPair
  change ∑ j ∈ (Finset.Icc 1 J).filter (· ≤ 2), _ = _
  rw [h, Finset.sum_filter, Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]

/-- The common-sample, two-slot arithmetic readout. No removal of squares. -/
def correlation (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ p ∈ P.primes K, P.localPair sh p

theorem correlation_eq (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) :
    P.correlation sh K = correlationPowers sh K P.T (· ≤ 2) (primeProfile P.F) := by
  classical
  unfold correlation primes localPair overlap correlationPowers
  refine Finset.sum_congr (by ext p; simp) fun p _ => ?_
  exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl

/-- The actual trivial term uses one weighted and one unweighted mass. -/
def R (P : TwoSlotPacket G) : ℝ := trivialMassTerm P.T (primeProfile P.F)

theorem R_eq_uniform (P : TwoSlotPacket G) : P.R = (∑ σ : G, ∑ τ : G,
    (∫ u in (0 : ℝ)..P.T, primeProfile P.F τ u * Real.exp (-u)) *
    (∫ u in (0 : ℝ)..P.T, primeProfile P.F (σ * τ) u)) / Fintype.card G :=
  trivialMassTerm_eq_uniform_shifts P.T (primeProfile P.F)

def centered (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) : ℝ := P.correlation sh K - P.R

def excess (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) : ℝ := P.centered sh K / P.B ^ 2

/-- The unsigned square continuum, not the full finite square sum and not `R`.
    The triangle contributes `B²/2` and `v = 2 log p` another factor `1/2`. -/
def squareContinuum (P : TwoSlotPacket G) : ℝ := (Fintype.card G : ℝ) * P.B ^ 2 / 4

omit [Group G] in
theorem squareContinuum_sixty (P : TwoSlotPacket G) (hG : Fintype.card G = 60) :
    P.squareContinuum = 15 * P.B ^ 2 := by rw [squareContinuum, hG]; push_cast; ring

/-- If the continuum is removed from the left, it must also be removed from the
budget. This identity gives no prime estimate for the square remainder. -/
theorem square_subtraction (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) (κ err : ℝ) :
    P.centered sh K ≤ κ * P.B ^ 2 + err ↔
      P.correlation sh K - P.squareContinuum - P.R ≤
        (κ - (Fintype.card G : ℝ) / 4) * P.B ^ 2 + err := by
  unfold centered squareContinuum
  constructor <;> intro h <;> linarith only [h,
    show (κ - (Fintype.card G : ℝ) / 4) * P.B ^ 2 = κ * P.B ^ 2 - (Fintype.card G : ℝ) * P.B ^ 2 / 4 by ring]

/-- The whole tail is linear in energy, without a square-tail claim. -/
theorem full_upper (P : TwoSlotPacket G) {sh : G → ℕ → ℝ} (hsh : FrobeniusWeights sh)
    (K : ℕ) : primeCorrelation sh K P.T (primeProfile P.F) - P.R ≤
      P.centered sh K + C₃ * profileEnergy P.T P.F := by
  have hT : 0 ≤ P.T := by linarith [P.one_le, P.scale_le]
  have ht := prime_power_tail_BV hsh K hT P.regular (le_refl (profileEnergy P.T P.F))
  rw [primeCorrelation_split, ← P.correlation_eq sh K, centered]
  linarith [(le_abs_self _).trans ht]

end TwoSlotPacket

section Gates

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

/-- Fourier shape and normalized upper budget must hold on the *same* packet.
    `tol * B²` is a cofinal version of `o(B²)`. -/
def CofinalPackets (D : ClassLogDerivatives sh) (γ : ℝ) (ψ : G → ℂ) (κ : ℝ) : Prop :=
  ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol Bmin : ℝ, 0 < tol → ∃ P : TwoSlotPacket G,
    Bmin ≤ P.B ∧ profileEnergy P.T P.F ≤ A * P.u₀ ∧
    (∀ shift, 0 < shift → shift ≤ 1 / 4 →
      D.spectralEnergy P.T shift (P.F - packetProfile γ ψ P.u₀ P.T) ≤ ENNReal.ofReal (tol * P.B ^ 2)) ∧
    P.centered sh K ≤ (κ + tol) * P.B ^ 2

theorem CofinalPackets.toTests {D : ClassLogDerivatives sh} {γ κ : ℝ} {ψ : G → ℂ}
    (h : CofinalPackets D γ ψ κ) : CofinalTests D γ ψ κ := by
  obtain ⟨K, A, hA, h⟩ := h
  refine ⟨K, A, hA, fun tol R htol => ?_⟩
  obtain ⟨P, hB, hE, hZ, hC⟩ := h tol R htol
  refine ⟨P.T, P.u₀, P.F, P.one_le, P.scale_le, hB, P.regular, P.nonneg, hE, hZ, ?_⟩
  simpa only [TwoSlotPacket.centered, TwoSlotPacket.correlation_eq, TwoSlotPacket.R, TwoSlotPacket.B] using hC

/-- Step witness version: the error in the spectral functional can use the
    fixed allowance `loss`. -/
def StepPackets (D : ClassLogDerivatives sh) (γ : ℝ) (ψ : G → ℂ) (κ loss : ℝ) : Prop :=
  ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol Bmin : ℝ, 0 < tol → ∃ P : TwoSlotPacket G,
    Bmin ≤ P.B ∧ profileEnergy P.T P.F ≤ A * P.u₀ ∧
    (∀ shift, 0 < shift → shift ≤ 1 / 4 →
      D.spectralFunctional P.T shift P.F -
        D.spectralFunctional P.T shift (packetProfile γ ψ P.u₀ P.T) ≤
          (2 * Real.pi * loss) * P.B ^ 2) ∧
    P.centered sh K ≤ (κ + tol) * P.B ^ 2

theorem StepPackets.toTests {D : ClassLogDerivatives sh} {γ κ loss : ℝ} {ψ : G → ℂ}
    (h : StepPackets D γ ψ κ loss) : BudgetedTests D γ ψ κ loss := by
  obtain ⟨K, A, hA, h⟩ := h
  refine ⟨K, A, hA, fun tol R htol => ?_⟩
  obtain ⟨P, hB, hE, hZ, hC⟩ := h tol R htol
  refine ⟨P.T, P.u₀, P.F, P.one_le, P.scale_le, hB, P.regular, P.nonneg, hE, hZ, ?_⟩
  simpa only [TwoSlotPacket.centered, TwoSlotPacket.correlation_eq, TwoSlotPacket.R, TwoSlotPacket.B] using hC

/-- Extract the analytic lower envelope without assuming any prime upper
bound. If it failed cofinally, those very windows would feed the promoted
contour contradiction with budget `packetSignal/2 - loss - ε`. -/
theorem normalized_analytic_lower (D : ClassLogDerivatives sh) (hsh : FrobeniusWeights sh)
    (hS : SpectralInput D) (hP : PrimeContourInput D) (hzero : ∑ σ, D.theta 0 σ = 0)
    (γ : ℝ) (φ : G → ℂ) (hφ : ∀ τ, ‖φ τ‖ ≤ 1) (hreal : γ = 0 → ∀ τ, (φ τ).im = 0)
    (P : ℕ → TwoSlotPacket G) (K : ℕ) (A loss : ℝ) (hA : 0 ≤ A)
    (cofinal : Tendsto (fun n => (P n).B) atTop atTop)
    (energy : ∀ n, profileEnergy (P n).T (P n).F ≤ A * (P n).u₀)
    (compare : ∀ n shift, 0 < shift → shift ≤ 1 / 4 →
      D.spectralFunctional (P n).T shift (P n).F -
        D.spectralFunctional (P n).T shift (packetProfile γ (sideband γ φ) (P n).u₀ (P n).T) ≤
          (2 * Real.pi * loss) * (P n).B ^ 2) :
    ∀ ε > 0, ∀ᶠ n in atTop, packetSignal (D.theta γ) γ φ / 2 - loss - ε ≤ (P n).excess sh K := by
  intro ε he
  by_contra hf
  have bad := Filter.not_eventually.mp hf
  refine targeted_contradiction_budget D hsh hS hP hzero γ φ hφ hreal
    (loss := loss) (exc := packetSignal (D.theta γ) γ φ / 2 - loss - ε) (by linarith)
    ⟨K, A, hA, fun tol Bmin ht => ?_⟩
  obtain ⟨n, hn, hB⟩ := (bad.and_eventually (cofinal.eventually_ge_atTop Bmin)).exists
  let W := P n
  refine ⟨W.T, W.u₀, W.F, W.one_le, W.scale_le, hB, W.regular, W.nonneg, energy n, compare n, ?_⟩
  have hp := sq_pos_of_pos W.B_pos
  change ¬ packetSignal (D.theta γ) γ φ / 2 - loss - ε ≤ W.centered sh K / W.B ^ 2 at hn
  have h₁ := (div_lt_iff₀ hp).mp (lt_of_not_ge hn)
  have h₂ := mul_le_mul_of_nonneg_right (show packetSignal (D.theta γ) γ φ / 2 - loss - ε ≤
    packetSignal (D.theta γ) γ φ / 2 - loss - ε + tol by linarith) hp.le
  rw [← W.correlation_eq sh K]
  exact h₁.le.trans h₂

/-- A cofinal upper bound with a vanishing *normalized* error can be used at
    every strictly larger coefficient. No intersections of two cofinal sets. -/
theorem cofinal_excess_upper (P : ℕ → TwoSlotPacket G) (K : ℕ) (err : ℕ → ℝ) {a b : ℝ}
    (hab : a < b) (he : Tendsto (fun n => err n / (P n).B ^ 2) atTop (𝓝 0))
    (h : ∃ᶠ n : ℕ in atTop, (P n).centered sh K ≤ a * (P n).B ^ 2 + err n) :
    ∃ᶠ n : ℕ in atTop, (P n).excess sh K ≤ b := by
  have ht := he.eventually (Iio_mem_nhds (sub_pos.mpr hab))
  refine (h.and_eventually ht).mono fun n ⟨hn, ht'⟩ => ?_
  have hp := sq_pos_of_pos (P n).B_pos
  have hsplit : (P n).excess sh K ≤ a + err n / (P n).B ^ 2 := by
    rw [TwoSlotPacket.excess, div_le_iff₀ hp]
    rwa [add_mul, div_mul_cancel₀ _ hp.ne']
  exact hsplit.trans (by have : err n / (P n).B ^ 2 < b - a := ht'; linarith)

/-- Option 4 complex-sideband gate. `low` is the explicit-formula lower
    envelope on these very packets, in the stated comparison normalization. -/
theorem posDef_step_packets {θ model : G → ℂ} {dmax K : ℕ} {κ : ℝ}
    (hModel : IsPosDef model) (detect : DetectsBelow θ dmax)
    (hκ : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (P : (G → ℂ) → ℕ → TwoSlotPacket G) (err : (G → ℂ) → ℕ → ℝ)
    (low : ∀ φ, (∀ g, ‖φ g‖ ≤ 1) → ∀ ε > 0, ∀ᶠ n in atTop,
      complexSlope θ φ - ε ≤ (P φ n).excess sh K)
    (small : ∀ φ, Tendsto (fun n => err φ n / (P φ n).B ^ 2) atTop (𝓝 0))
    (up : ∀ φ, (∀ g, ‖φ g‖ ≤ 1) → ∃ᶠ n in atTop,
      (P φ n).centered sh K ≤ (complexSlope model φ + κ) * (P φ n).B ^ 2 + err φ n) : IsPosDef θ := by
  obtain ⟨a, ha, hg⟩ := exists_between hκ
  exact posDef_of_cofinal_complex_packets hModel detect hg (fun φ n => (P φ n).excess sh K) low
    (fun φ hφ => cofinal_excess_upper (P φ) K (err φ) (show complexSlope model φ + κ < complexSlope model φ + a by linarith) (small φ) (up φ hφ))

private theorem agreement_of_packets (P : ℕ → TwoSlotPacket G) (K : ℕ) (err : ℕ → ℝ) {s a : ℝ}
    (low : ∀ ε > 0, ∀ᶠ n in atTop, s - ε ≤ (P n).excess sh K)
    (small : Tendsto (fun n => err n / (P n).B ^ 2) atTop (𝓝 0))
    (up : ∃ᶠ n in atTop, (P n).centered sh K ≤ a * (P n).B ^ 2 + err n) : s ≤ a := by
  by_contra! h
  obtain ⟨b, hab, hbs⟩ := exists_between h
  exact (not_lt_of_ge (slope_le_of_cofinal_excess (fun n => (P n).excess sh K) low
    (cofinal_excess_upper P K err hab small up))) hbs

/-- Height-zero form of the Option 4 step gate. Complex witness packets
    cannot simply be substituted at height zero. -/
theorem posDef_real_step_packets {θ model : G → ℂ} {dmax K : ℕ} {κ : ℝ}
    (hModel : IsPosDef model) (detect : DetectsBelow θ dmax) (r : G → ℝ) (hr : θ = fun g => (r g : ℂ))
    (hκ : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (P : (G → ℝ) → ℕ → TwoSlotPacket G) (err : (G → ℝ) → ℕ → ℝ)
    (low : ∀ x, (∀ g, |x g| ≤ 1) → ∀ ε > 0, ∀ᶠ n in atTop,
      realSlope θ x - ε ≤ (P x n).excess sh K)
    (small : ∀ x, Tendsto (fun n => err x n / (P x n).B ^ 2) atTop (𝓝 0))
    (up : ∀ x, (∀ g, |x g| ≤ 1) → ∃ᶠ n in atTop,
      (P x n).centered sh K ≤ (realSlope model x + κ) * (P x n).B ^ 2 + err x n) : IsPosDef θ :=
  posDef_of_real_agreement hModel detect r hr hκ
    (fun x hx => agreement_of_packets (P x) K (err x) (low x hx) (small x) (up x hx))

/-- The pure-block, nonzero-height slope comparison used in Option 4. -/
def PurePackets (θ model : G → ℂ) (d : ℕ) (E κ : ℝ) (K : ℕ) (sh : G → ℕ → ℝ) : Prop :=
  ∀ W : PureSignal θ d E, ∃ (P : ℕ → TwoSlotPacket G) (err : ℕ → ℝ),
    (∀ ε > 0, ∀ᶠ n in atTop, smoothSlope θ W.test - ε ≤ (P n).excess sh K) ∧
    Tendsto (fun n => err n / (P n).B ^ 2) atTop (𝓝 0) ∧
    (∃ᶠ n in atTop, (P n).centered sh K ≤ (smoothSlope model W.test + κ) * (P n).B ^ 2 + err n)

theorem posDef_a5_smooth_packets {θ model : G → ℂ} {K : ℕ} {κ₄ κ₃ : ℝ}
    (hModel : IsPosDef model)
    (detect : ¬ IsPosDef θ → Nonempty (PureSignal θ 4 60) ∨ Nonempty (PureSignal θ 3 50))
    (hκ₄ : κ₄ < 15 / 4) (hκ₃ : κ₃ < 25 / 6)
    (h₄ : PurePackets θ model 4 60 κ₄ K sh) (h₃ : PurePackets θ model 3 50 κ₃ K sh) : IsPosDef θ := by
  apply posDef_of_a5_smooth_agreement hModel detect hκ₄ hκ₃
  · intro W
    obtain ⟨P, e, low, small, up⟩ := h₄ W
    exact agreement_of_packets P K e low small up
  · intro W
    obtain ⟨P, e, low, small, up⟩ := h₃ W
    exact agreement_of_packets P K e low small up

end Gates

section Artin

variable {G ι β V : Type*} [Group G] [Fintype G] [Fintype β]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {sh : G → ℕ → ℝ}

/-- The already separate GRH, contour and signed Brauer inputs. -/
structure ArtinInput (G ι β : Type*) [Group G] [Fintype G] [Fintype β] (sh : G → ℕ → ℝ) where
  U : UnitaryFourierData G ι
  D : ClassLogDerivatives sh
  weights : FrobeniusWeights sh
  spectral : SpectralInput D
  contour : PrimeContourInput D
  central : ∀ g σ p, sh (g * σ * g⁻¹) p = sh σ p
  zero_sum : ∑ σ, D.theta 0 σ = 0
  brauer : ι → BrauerOrderData G β
  residue : ∀ i, BrauerResidueInput D (brauer i)
  character : ∀ i, (brauer i).character = fun g => (U.rep i g).trace

/-- The conclusion is an entire continuation of the signed Euler product on
    `Re > 1`, plus the critical-line location in the open right half-plane. -/
def ArtinConclusion (D : ClassLogDerivatives sh) (Q : BrauerOrderData G β) : Prop :=
  (∀ γ, IsPosDef (D.theta γ)) ∧ (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧ (∀ s, 1 < s.re → Q.signedProduct s = f s))

/-- General smooth criterion including the sharper per-block applications.
    All blocks must be covered, or independently excluded from negative orders. -/
theorem artin_smooth_blocks (A : ArtinInput G ι β sh) (m κ : ι → ℝ) (gap : ∀ i, κ i < 1 / 4 * m i)
    (packets : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (m i) φ ∧
        CofinalPackets A.D γ (sideband γ φ) (κ i))
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    ArtinConclusion A.D Q := by
  have hp := posDef_quantized_smooth A.U A.D A.weights A.spectral A.contour A.central A.zero_sum
    (fun γ i => ⟨_, integer_pairings_of_Brauer A.U A.D A.brauer A.residue A.character γ i⟩) m κ gap
    (fun γ i h => by obtain ⟨φ, ht, hp⟩ := packets γ i h; exact ⟨φ, ht, hp.toTests⟩)
  exact ⟨hp, artinEntireCore Q ρ hρ hirr hnt A.D.theta hp hq.order⟩

/-- Literal adapter to the promoted uniform smooth capstone. -/
theorem artin_smooth (A : ArtinInput G ι β sh) (dmax : ℕ) (hd : ∀ i, A.U.d i ≤ dmax) (κ : ℝ)
    (gap : κ < (Fintype.card G : ℝ) / (4 * (dmax : ℝ) ^ 2))
    (packets : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (Fintype.card G / (A.U.d i : ℝ) ^ 2) φ ∧
        CofinalPackets A.D γ (sideband γ φ) κ)
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    ArtinConclusion A.D Q :=
  artin_entire_quantized_smooth A.U A.D A.weights A.spectral A.contour A.central A.zero_sum
    A.brauer A.residue A.character dmax hd κ gap
    (fun γ i h => by obtain ⟨φ, ht, hp⟩ := packets γ i h; exact ⟨φ, ht, hp.toTests⟩)
    Q hq ρ hρ hirr hnt

/-- Literal adapter to the promoted step capstone. -/
theorem artin_step (A : ArtinInput G ι β sh) (dmax : ℕ) (hd : ∀ i, A.U.d i ≤ dmax) (κ : ℝ)
    (gap : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (packets : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (Fintype.card G / (A.U.d i : ℝ) ^ 2) φ ∧
        StepPackets A.D γ (sideband γ φ) κ (packetSignal (A.D.theta γ) γ φ / 8))
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    ArtinConclusion A.D Q :=
  artin_entire_quantized_step A.U A.D A.weights A.spectral A.contour A.central A.zero_sum
    A.brauer A.residue A.character dmax hd κ gap
    (fun γ i h => by obtain ⟨φ, ht, hp⟩ := packets γ i h; exact ⟨φ, ht, hp.toTests⟩)
    Q hq ρ hρ hirr hnt

end Artin

/-- A nonzero smooth packet on `S₃`, with no contour or arithmetic hypotheses. -/
def symmetricThreePacket : TwoSlotPacket (Equiv.Perm (Fin 3)) :=
  TwoSlotPacket.smooth 0 (fun τ => if τ = 1 then 0 else 1)
    (by intro τ; split <;> simp) 4 1 le_rfl (by norm_num)

theorem symmetricThreePacket_nonzero : symmetricThreePacket.F 1 1 = 1 / 2 := by
  norm_num [symmetricThreePacket, TwoSlotPacket.smooth, packetProfile]

/-- A 3-cycle test label, so its square is neither trivial nor the original. -/
def symmetricThreeFrob : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem symmetricThreeFrob_square : symmetricThreeFrob ^ 2 ≠ 1 ∧
    symmetricThreeFrob ^ 2 ≠ symmetricThreeFrob := by decide

/-- The square shift reads two nonzero values at distinct times *and* the
second value changes when the squared label is replaced by the identity. -/
theorem symmetricThreePacket_square_sample :
    0 < primeProfile symmetricThreePacket.F 1 (3 - (2 : ℝ) * Real.log 2) *
      primeProfile symmetricThreePacket.F (symmetricThreeFrob ^ 2 * 1) 3 ∧
    symmetricThreePacket.F (symmetricThreeFrob ^ 2) 3 = 2 * symmetricThreePacket.F 1 3 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hu : 0 ≤ (3 : ℝ) - 2 * Real.log 2 ∧ (3 : ℝ) - 2 * Real.log 2 ≤ 4 := by constructor <;> linarith
  have hφ : symmetricThreeFrob ^ 2 ≠ 1 := symmetricThreeFrob_square.1
  have ha : symmetricThreePacket.F 1 (3 - 2 * Real.log 2) = 1 / (1 + (3 - 2 * Real.log 2)) := by
    simp [symmetricThreePacket, TwoSlotPacket.smooth, packetProfile, hu]
  have hb : symmetricThreePacket.F (symmetricThreeFrob ^ 2) 3 = 1 / 2 := by
    norm_num [symmetricThreePacket, TwoSlotPacket.smooth, packetProfile, hφ]
  constructor
  · unfold primeProfile
    rw [mul_one, ha, hb]
    exact mul_pos (mul_pos (Real.exp_pos _) (div_pos one_pos (by linarith [hu.1]))) (by positivity)
  · rw [hb]
    norm_num [symmetricThreePacket, TwoSlotPacket.smooth, packetProfile]

end Shtukas.Stage3a
