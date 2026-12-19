module

public import Shtukas.Stage3aTwoSlotPacketBridge
public import Shtukas.TrackBUnifiedBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A restricted comparison interface, not a construction of the arithmetic
realization. Provenance: `project-zeros/P/M32793` (collision read), `M53181`
(three reads and a recovery charge), `M53759`, `M34393` (uniform filler
and cancellation), `M33881` (column budget), `M45704` (outgoing inequality).
The signed reads need not be inner products on the original lattice carrier. -/

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ENNReal
open Shtukas.FrontB Shtukas.FrontB.Phase4
open Shtukas.SevenField Shtukas.TrackB

namespace Shtukas.Stage3a

section Ledger

variable {G : Type*} [Group G] [Fintype G]

omit [Group G] in
private theorem weightedMass_nonnegative (P : TwoSlotPacket G) :
    0 ≤ weightedMass P.T (primeProfile P.F) := by
  have hT : 0 ≤ P.T := by linarith [P.one_le, P.scale_le]
  refine Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ => ?_
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (P.nonneg τ u)) (Real.exp_pos _).le

/-- A restricted slice of the filtration comparison: test, neutral and joint
reads use the same local calibrated probe. Only their real readouts are kept.
The two calibrated baselines (`mask`, `marker`) cancel in the signed difference.
`filler` is an unweighted mass, not a second set of independently chosen samples. -/
structure CorrelationReads (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) where
  signal : ℕ → ℝ
  neutral : ℕ → ℝ
  joint : ℕ → ℝ
  mask : ℕ → ℝ
  marker : ℕ → ℝ
  localError : ℕ → ℝ
  signal_read : ∀ p ∈ P.primes K, P.localPair sh p + mask p ≤ signal p + localError p
  neutral_read : ∀ p ∈ P.primes K, marker p ≤ neutral p + localError p
  joint_read : ∀ p ∈ P.primes K, joint p ≤ mask p + marker p + localError p
  rate : ℝ
  filler : ℝ
  recovery : ℝ
  recoveryError : ℝ
  fill_mass : (Fintype.card G : ℝ) * rate ≤ filler + mass P.T (primeProfile P.F)
  recovery_read : weightedMass P.T (primeProfile P.F) * filler / Fintype.card G ≤
    recovery + recoveryError

namespace CorrelationReads

variable {P : TwoSlotPacket G} {sh : G → ℕ → ℝ} {K : ℕ}

/-- Signed local defect after the neutral substitutions. -/
def net (S : CorrelationReads P sh K) (p : ℕ) : ℝ := S.signal p + S.neutral p - S.joint p

def bill (S : CorrelationReads P sh K) : ℝ := (∑ p ∈ P.primes K, S.net p) + S.recovery

def error (S : CorrelationReads P sh K) : ℝ :=
  3 * (∑ p ∈ P.primes K, S.localError p) + S.recoveryError

theorem local_le (S : CorrelationReads P sh K) (p : ℕ) (hp : p ∈ P.primes K) :
    P.localPair sh p ≤ S.net p + 3 * S.localError p := by
  unfold net
  linarith only [S.signal_read p hp, S.neutral_read p hp, S.joint_read p hp]

theorem recovery_le (S : CorrelationReads P sh K) :
    S.rate * weightedMass P.T (primeProfile P.F) ≤ S.recovery + P.R + S.recoveryError := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have he := mul_le_mul_of_nonneg_left S.fill_mass (show 0 ≤ weightedMass P.T (primeProfile P.F) /
      (Fintype.card G : ℝ) from div_nonneg (weightedMass_nonnegative P) hN.le)
  have he' : (weightedMass P.T (primeProfile P.F) / (Fintype.card G : ℝ)) *
      ((Fintype.card G : ℝ) * S.rate) = S.rate * weightedMass P.T (primeProfile P.F) := by
    field_simp [hN.ne']
  rw [he', mul_add] at he
  have hm (y : ℝ) : (weightedMass P.T (primeProfile P.F) / (Fintype.card G : ℝ)) * y =
      weightedMass P.T (primeProfile P.F) * y / Fintype.card G := by ring
  rw [hm, hm] at he
  unfold TwoSlotPacket.R trivialMassTerm
  linarith only [he, S.recovery_read]

theorem centered_charge (S : CorrelationReads P sh K) :
    P.centered sh K + S.rate * weightedMass P.T (primeProfile P.F) ≤ S.bill + S.error := by
  have hc := Finset.sum_le_sum (fun p hp => S.local_le p hp)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  unfold TwoSlotPacket.centered TwoSlotPacket.correlation bill error
  linarith only [hc, S.recovery_le]

end CorrelationReads

/-- A column comparison at one window. `adelic` accounts for the *whole*
    bill at once; `columns` is a separate norm/degree estimate with no prime
    correlation on either side. All energies are in prime-side units. -/
structure WindowComparison (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) (κ tol : ℝ) where
  reads : CorrelationReads P sh K
  budget : ℝ
  transportError : ℝ
  adelic : reads.bill ≤ budget + transportError
  columns : budget + transportError + reads.error ≤
    reads.rate * weightedMass P.T (primeProfile P.F) + (κ + tol) * P.B ^ 2

theorem WindowComparison.centered {P : TwoSlotPacket G} {sh : G → ℕ → ℝ} {K : ℕ} {κ tol : ℝ}
    (W : WindowComparison P sh K κ tol) : P.centered sh K ≤ (κ + tol) * P.B ^ 2 := by
  linarith only [W.reads.centered_charge, W.adelic, W.columns]

/-- The more literal packed accounting of `M53181` and `M34393`, before
grouping the filler and the split-prime credit. `s` can be places/marked
residue maps, including places used only by the extension. The entry `hit i`
is a collision read of the extended profile, not a centered quantity.
The split-prime lower read is kept distinct from the uniform filler estimate. -/
structure PackedReadComparison {ι : Type*} (s : Finset ι) (P : TwoSlotPacket G)
    (sh : G → ℕ → ℝ) (K : ℕ) (κ tol : ℝ) where
  weight : ι → ℝ
  hit : ι → ℝ
  signal : ι → ℝ
  neutral : ι → ℝ
  joint : ι → ℝ
  mask : ι → ℝ
  marker : ι → ℝ
  localError : ι → ℝ
  weight_nonneg : ∀ i ∈ s, 0 ≤ weight i
  signal_read : ∀ i ∈ s, hit i + mask i ≤ signal i + localError i
  neutral_read : ∀ i ∈ s, marker i ≤ neutral i + localError i
  joint_read : ∀ i ∈ s, joint i ≤ mask i + marker i + localError i
  filler : ℝ
  rate : ℝ
  splitRate : ℝ
  splitCharge : ℝ
  splitError : ℝ
  packingError : ℝ
  budget : ℝ
  transportError : ℝ
  extension : P.correlation sh K + weightedMass P.T (primeProfile P.F) * filler / Fintype.card G ≤
    (∑ i ∈ s, weight i * hit i) + packingError
  fill_mass : (Fintype.card G : ℝ) * (rate - splitRate) ≤ filler + mass P.T (primeProfile P.F)
  split_read : splitRate * weightedMass P.T (primeProfile P.F) ≤ splitCharge + splitError
  adelic : (∑ i ∈ s, weight i * (signal i + neutral i - joint i)) + splitCharge ≤ budget + transportError
  columns : budget + transportError + 3 * (∑ i ∈ s, weight i * localError i) + splitError + packingError ≤
    rate * weightedMass P.T (primeProfile P.F) + (κ + tol) * P.B ^ 2

/-- Finite transport port of the filler/split cancellation in `M34393`.
This also applies to an extended read of all powers if its nonnegative
higher-power and filler terms have been included in `extension`. -/
theorem PackedReadComparison.centered {ι : Type*} {s : Finset ι} {P : TwoSlotPacket G}
    {sh : G → ℕ → ℝ} {K : ℕ} {κ tol : ℝ} (W : PackedReadComparison s P sh K κ tol) :
    P.centered sh K ≤ (κ + tol) * P.B ^ 2 := by
  let mMinus := weightedMass P.T (primeProfile P.F)
  let mZero := mass P.T (primeProfile P.F)
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hf := mul_le_mul_of_nonneg_left W.fill_mass (div_nonneg (weightedMass_nonnegative P) hN.le)
  have hfl : mMinus / (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * (W.rate - W.splitRate)) =
      W.rate * mMinus - W.splitRate * mMinus := by field_simp [hN.ne']
  change mMinus / (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) * (W.rate - W.splitRate)) ≤
    mMinus / (Fintype.card G : ℝ) * (W.filler + mZero) at hf
  rw [hfl] at hf
  have hfr : mMinus / (Fintype.card G : ℝ) * (W.filler + mZero) =
      mMinus * W.filler / Fintype.card G + P.R := by
    unfold TwoSlotPacket.R trivialMassTerm
    change _ = _ + mMinus * mZero / Fintype.card G
    ring
  rw [hfr] at hf
  have hlocal : ∀ i ∈ s, W.weight i * W.hit i ≤
      W.weight i * (W.signal i + W.neutral i - W.joint i) + 3 * (W.weight i * W.localError i) := by
    intro i hi
    have h : W.hit i ≤ W.signal i + W.neutral i - W.joint i + 3 * W.localError i := by
      linarith only [W.signal_read i hi, W.neutral_read i hi, W.joint_read i hi]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h (W.weight_nonneg i hi)
         _ = _ := by ring
  have hs := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold TwoSlotPacket.centered
  dsimp only [mMinus] at hf
  linarith only [hf, hs, W.extension, W.split_read, W.adelic, W.columns]

variable {sh : G → ℕ → ℝ}

/-- The arithmetic host at the restricted read/transport seam. Its certificate
    can use grouped prime reads or the literal finite packed reads of the
    extension and split-prime computation. No ambient filtration operations
    or kernel built from residue multiplicities are required. -/
def MinimalCorrelationHost (D : ClassLogDerivatives sh) (γ : ℝ) (ψ : G → ℂ) (κ : ℝ) : Prop :=
  ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol Bmin : ℝ, 0 < tol → ∃ P : TwoSlotPacket G,
    Bmin ≤ P.B ∧ profileEnergy P.T P.F ≤ A * P.u₀ ∧
    (∀ shift, 0 < shift → shift ≤ 1 / 4 →
      D.spectralEnergy P.T shift (P.F - packetProfile γ ψ P.u₀ P.T) ≤ ENNReal.ofReal (tol * P.B ^ 2)) ∧
    (Nonempty (WindowComparison P sh K κ tol) ∨
      ∃ n : ℕ, Nonempty (PackedReadComparison (Finset.univ : Finset (Fin n)) P sh K κ tol))

theorem MinimalCorrelationHost.toPackets {D : ClassLogDerivatives sh} {γ κ : ℝ} {ψ : G → ℂ}
    (H : MinimalCorrelationHost D γ ψ κ) : CofinalPackets D γ ψ κ := by
  obtain ⟨K, A, hA, H⟩ := H
  refine ⟨K, A, hA, fun tol Bmin ht => ?_⟩
  obtain ⟨P, hB, hE, hZ, W⟩ := H tol Bmin ht
  rcases W with W | W
  · obtain ⟨W⟩ := W
    exact ⟨P, hB, hE, hZ, W.centered⟩
  · obtain ⟨_, ⟨W⟩⟩ := W
    exact ⟨P, hB, hE, hZ, W.centered⟩

theorem MinimalCorrelationHost.toStepPackets {D : ClassLogDerivatives sh} {γ κ loss : ℝ} {ψ : G → ℂ}
    (H : MinimalCorrelationHost D γ ψ κ) (hS : SpectralInput D) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1)
    (hloss : 0 < loss) : StepPackets D γ ψ κ loss := by
  obtain ⟨K, A, hA, h⟩ := H.toPackets.toTests.toBudget hS hψ hloss
  refine ⟨K, A, hA, fun tol Bmin ht => ?_⟩
  obtain ⟨T, u, F, hu, huT, hB, hBV, hn, he, hz, hc⟩ := h tol Bmin ht
  let P : TwoSlotPacket G := ⟨T, u, F, hu, huT, hBV, hn⟩
  refine ⟨P, hB, he, hz, ?_⟩
  rw [TwoSlotPacket.centered, P.correlation_eq]
  exact hc

/-- The realization data required of a geometric construction. The read and
    transport matching are real extra obligations: a bare seven-field host does
    not select the simultaneous Frobenius probes or bound their column size. -/
structure LatticeReadout (L : MinimalV746865Seven) (P : TwoSlotPacket G) (sh : G → ℕ → ℝ)
    (K : ℕ) (κ tol : ℝ) where
  reads : CorrelationReads P sh K
  presentation : ArakelovPacket L.toGlobal
  places : Set Nat.Primes
  transferError : ℝ
  matched : reads.bill ≤ presentation.restrictedCost places + transferError
  columns : presentation.archBudget + transferError + reads.error ≤
    reads.rate * weightedMass P.T (primeProfile P.F) + (κ + tol) * P.B ^ 2

/-- The product-formula step of the projection is proved, not a field of
    `LatticeReadout`. It uses the promoted presentation's *one* transport plan. -/
def LatticeReadout.forget {L : MinimalV746865Seven} {P : TwoSlotPacket G} {K : ℕ} {κ tol : ℝ}
    (W : LatticeReadout L P sh K κ tol) : WindowComparison P sh K κ tol where
  reads := W.reads
  budget := W.presentation.archBudget
  transportError := W.transferError
  adelic := W.matched.trans (add_le_add_left (W.presentation.restrictedCost_le W.places) _)
  columns := W.columns

/-- Frobenius-matched realization of the seven-field host on just a cofinal
    family of tests. `sh` is the given arithmetic labeling of the places. -/
def GaloisRealization (L : MinimalV746865Seven) (D : ClassLogDerivatives sh)
    (γ : ℝ) (ψ : G → ℂ) (κ : ℝ) : Prop :=
  ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol Bmin : ℝ, 0 < tol → ∃ P : TwoSlotPacket G,
    Bmin ≤ P.B ∧ profileEnergy P.T P.F ≤ A * P.u₀ ∧
    (∀ shift, 0 < shift → shift ≤ 1 / 4 →
      D.spectralEnergy P.T shift (P.F - packetProfile γ ψ P.u₀ P.T) ≤ ENNReal.ofReal (tol * P.B ^ 2)) ∧
    Nonempty (LatticeReadout L P sh K κ tol)

theorem GaloisRealization.project {L : MinimalV746865Seven} {D : ClassLogDerivatives sh}
    {γ κ : ℝ} {ψ : G → ℂ} (H : GaloisRealization L D γ ψ κ) : MinimalCorrelationHost D γ ψ κ := by
  obtain ⟨K, A, hA, H⟩ := H
  refine ⟨K, A, hA, fun tol Bmin ht => ?_⟩
  obtain ⟨P, hB, hE, hZ, ⟨W⟩⟩ := H tol Bmin ht
  exact ⟨P, hB, hE, hZ, Or.inl ⟨W.forget⟩⟩

variable {ι β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- With the per-block mass `m = E/d`, the four and threes have strict budgets
    `15/4` and `25/6`. Other blocks are not silently dropped. -/
theorem artin_of_host (A : ArtinInput G ι β sh) (m κ : ι → ℝ) (gap : ∀ i, κ i < m i / 4)
    (host : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (m i) φ ∧
        MinimalCorrelationHost A.D γ (sideband γ φ) (κ i))
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) : ArtinConclusion A.D Q :=
  artin_smooth_blocks A m κ (fun i => by linarith [gap i])
    (fun γ i h => by obtain ⟨φ, ht, H⟩ := host γ i h; exact ⟨φ, ht, H.toPackets⟩)
    Q hq ρ hρ hirr hnt

/-- The strict step route, with matrix-coefficient targets and the promoted
    perturbation allowance. Choice of an actual test is made only after `tol`. -/
theorem artin_step_of_host (A : ArtinInput G ι β sh) (dmax : ℕ) (hd : ∀ i, A.U.d i ≤ dmax) (κ : ℝ)
    (gap : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (host : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (Fintype.card G / (A.U.d i : ℝ) ^ 2) φ ∧
        MinimalCorrelationHost A.D γ (sideband γ φ) κ)
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) : ArtinConclusion A.D Q := by
  refine artin_step A dmax hd κ gap (fun γ i hi => ?_) Q hq ρ hρ hirr hnt
  obtain ⟨φ, ht, H⟩ := host γ i hi
  have hψ : ∀ τ, ‖sideband γ φ τ‖ ≤ 1 := fun τ => by
    by_cases h : γ = 0 <;> simp [sideband, h, ht.1 τ]
  have hm : 0 < (Fintype.card G : ℝ) / (A.U.d i : ℝ) ^ 2 := by
    have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hd' : (0 : ℝ) < A.U.d i := by exact_mod_cast A.U.dim_pos i
    positivity
  exact ⟨φ, ht, H.toStepPackets A.spectral hψ (by linarith [ht.2.2])⟩

end Ledger

section Separation

/-- A normalized positive mean on the same two-point sample in both models. -/
def boolMean : FinAddMean Bool where
  toLinearMap :=
    { toFun := fun f => (f false + f true) / 2
      map_add' := by intro f g; simp only [add_apply]; ring
      map_smul' := by intro a f; simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  normalized := by change ((1 : ℝ) + 1) / 2 = 1; norm_num
  positive := fun _ h => div_nonneg (add_nonneg (h false) (h true)) (by norm_num)

/-- Nonconstant in tensor degree; all scalar laws, including product formula,
    are satisfied with equality. Nothing can change this system when the
    coupling of the two *additional* labels is changed. -/
def stationaryPrice : ScalarPriceSystem ℕ Bool where
  combine := (· + ·)
  cold := fun _ => 0
  localPrice := fun n => BddFun.const (-(n : ℝ))
  logBudget := fun n => n
  mean := boolMean
  cold_sub := by intros; norm_num
  local_super := by intros; simp only [BddFun.const_apply, Nat.cast_add]; linarith
  budget_sub := fun _ _ => le_of_eq (Nat.cast_add _ _)
  product_formula := by intro n; rw [FinAddMean.const]; ring_nf; exact le_rfl

/-- A unary statistic of a broadcast label. The two couplings have exactly
    the same laws of the left and the right label, against every unary test. -/
def observed (f : ℝ → ℝ) (B : ℝ) (label : Bool) : BddFun Bool :=
  BddFun.ofAbsBound (fun s => f (if s = label then 2 * B else 0)) (max |f (2 * B)| |f 0|)
    (fun s => by
      by_cases h : s = label
      · rw [ite_eq_left h]; exact le_max_left _ _
      · rw [ite_eq_right h]; exact le_max_right _ _)

theorem observed_mean (f : ℝ → ℝ) (B : ℝ) (label : Bool) :
    boolMean (observed f B label) = (f 0 + f (2 * B)) / 2 := by
  change ((observed f B label) false + (observed f B label) true) / 2 = _
  cases label <;> simp [observed, add_comm]

/-- The whole scalar system (even its pointwise prices), together with all
    scalar single-slot statistics. This is a specified forgetful map, not an
    assertion about arbitrary joint probes on integral tensors. -/
def scalarView {T : Type*} (S : ScalarPriceSystem T Bool) (B : ℝ) (label : Bool) :
    ScalarPriceSystem T Bool × ((ℝ → ℝ) → ℝ × ℝ) :=
  (S, fun f => (S.mean (observed f B false), S.mean (observed f B label)))

theorem scalarView_eq {T : Type*} (S : ScalarPriceSystem T Bool) (hS : S.mean = boolMean) (B : ℝ) :
    scalarView S B false = scalarView S B true := by
  simp only [scalarView, hS, observed_mean]

/-- A common-sample product, multiplied by the square-continuum factor.
    The group twist may be any permutation of the group labels: the sample
    bit is broadcast over those labels. The subtraction is the product of
    the equal marginals (this is a finite moment model, not a zeta divisor). -/
def squareModel (N B : ℝ) (label : Bool) : ℝ :=
  N / 4 * (boolMean (observed id B false * observed id B label) - B ^ 2)

theorem squareModel_values (N B : ℝ) :
    squareModel N B false = N / 4 * B ^ 2 ∧ squareModel N B true = -(N / 4 * B ^ 2) := by
  unfold squareModel
  change N / 4 * (((observed id B false * observed id B false) false +
      (observed id B false * observed id B false) true) / 2 - B ^ 2) = _ ∧
    N / 4 * (((observed id B false * observed id B true) false +
      (observed id B false * observed id B true) true) / 2 - B ^ 2) = _
  constructor
  · simp only [mul_apply, observed, BddFun.ofAbsBound_apply, id_eq,
      ite_true, ite_eq_right (by decide : true ≠ false)]
    ring
  · simp only [mul_apply, observed, BddFun.ofAbsBound_apply, id_eq,
      ite_eq_right (by decide : true ≠ false), ite_eq_right (by decide : false ≠ true)]
    ring

/-- Sharp non-identifiability: no scalar-view estimator has a uniform error
    *strictly* smaller than `N B²/4` on these two couplings. In particular the
    error cannot be subquadratic. Taking `N = 60` gives a `15 B²` radius. -/
theorem scalar_view_separation {T : Type*} (S : ScalarPriceSystem T Bool) (hS : S.mean = boolMean)
    (predict : ScalarPriceSystem T Bool × ((ℝ → ℝ) → ℝ × ℝ) → ℝ) (N B : ℝ) :
    ∃ label, N / 4 * B ^ 2 ≤ |predict (scalarView S B label) - squareModel N B label| := by
  by_contra! h
  have hf := abs_lt.mp (h false)
  have ht := abs_lt.mp (h true)
  rw [scalarView_eq S hS B] at hf
  obtain ⟨e₁, e₂⟩ := squareModel_values N B
  rw [e₁] at hf
  rw [e₂] at ht
  linarith only [hf.1, ht.2]

/-- Even an upper bound uniform in all couplings of this scalar view must
    pay the larger value, not merely reproduce the independent coupling. -/
theorem scalar_view_upper_obstruction {T : Type*} (S : ScalarPriceSystem T Bool) (hS : S.mean = boolMean)
    (upper : ScalarPriceSystem T Bool × ((ℝ → ℝ) → ℝ × ℝ) → ℝ) (N B : ℝ)
    (h : ∀ label, squareModel N B label ≤ upper (scalarView S B label)) :
    N / 4 * B ^ 2 ≤ upper (scalarView S B true) := by
  rw [← scalarView_eq S hS B, ← (squareModel_values N B).1]
  exact h false

/-- Every postprocessing of these unary statistics, e.g. taking minima and
    infimal convolutions *of the marginal data*, has the same obstruction. -/
theorem marginal_probe_equivalence {T : Type*} {X : Type*} (S : ScalarPriceSystem T Bool)
    (hS : S.mean = boolMean) (B : ℝ) (probe : (ScalarPriceSystem T Bool × ((ℝ → ℝ) → ℝ × ℝ)) → X) :
    probe (scalarView S B false) = probe (scalarView S B true) :=
  congrArg probe (scalarView_eq S hS B)

/-- An actual same-sample minimum with the second leg having a common offset.
The price system and all unary laws (including laws after this offset) stay
the same. One diagonal minimum cannot see changes in the bigger leg. -/
def shiftedMin (B : ℝ) (label : Bool) : Bool → ℝ :=
  fun s => min (observed id B false s) (observed (fun x => 2 * B + x) B label s)

theorem shiftedMin_eq (B : ℝ) (hB : 0 ≤ B) : shiftedMin B false = shiftedMin B true := by
  ext s
  have h (label : Bool) : shiftedMin B label s = observed id B false s := by
    apply min_eq_left
    simp only [observed, BddFun.ofAbsBound_apply, id_eq]
    split <;> split <;> linarith
  rw [h, h]

/-- Even with the additional minimum from `shiftedMin`, the centred mixed
moment changes by `2 B²`. The two marginal means are `B` and `3 B`.
This does not apply to the family of all independently shifted joint tests. -/
theorem shifted_mixed_values (B : ℝ) :
    (boolMean (observed id B false * observed (fun x => 2 * B + x) B false) - B * (3 * B)) = B ^ 2 ∧
    (boolMean (observed id B false * observed (fun x => 2 * B + x) B true) - B * (3 * B)) = -B ^ 2 := by
  let a := observed id B false
  let b (label : Bool) := observed (fun x => 2 * B + x) B label
  change ((a * b false) false + (a * b false) true) / 2 - B * (3 * B) = _ ∧
    ((a * b true) false + (a * b true) true) / 2 - B * (3 * B) = _
  constructor <;>
    simp only [a, b, mul_apply, observed,
      BddFun.ofAbsBound_apply, id_eq, ite_true, ite_eq_right (by decide : true ≠ false),
      ite_eq_right (by decide : false ≠ true)] <;> ring

end Separation

end Shtukas.Stage3a
