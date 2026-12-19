module

public import Shtukas.Stage3bJointNeutralRead
public import Shtukas.FrontBPhase4QuantizedArtinShortcut
public import Shtukas.Option4ScalarArtinGate

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3b

open Shtukas.Stage2 Shtukas.TrackB
open Shtukas.FrontB Shtukas.FrontB.Phase4
open scoped BigOperators Matrix

/-- Forward representative on a reciprocal grid, with the inverse left twist. -/
def address {G : Type} [Group G] (c : G) (m k : ℕ) (τ : G) (j : ℕ) : G × ℕ :=
  (c⁻¹ ^ k * τ, j + k * m)

theorem address_common {G : Type} [Group G] (c τ : G) (m j k d : ℕ) :
    address c m (d+k) (c^d * τ) j = address c m k τ (j+d*m) := by
  unfold address
  rw [add_mul]
  congr 1
  · rw [add_comm d k, pow_add, mul_assoc, inv_pow, inv_pow, inv_mul_cancel_left]
  · omega

abbrev S3 := Equiv.Perm (Fin 3)

def cycle : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

def transposition : S3 := Equiv.swap 1 2

theorem cycle_square : cycle ^ 2 = cycle⁻¹ := by
  ext i
  fin_cases i <;> decide

theorem cycle_cube : cycle ^ 3 = 1 := by
  rw [pow_succ, cycle_square, inv_mul_cancel]

theorem cycle_conjugation : transposition * cycle * transposition⁻¹ = cycle⁻¹ := by
  ext i
  fin_cases i <;> decide

theorem cycle_nonsquare : cycle ^ 2 ≠ cycle := by
  intro h
  have h0 := congrArg (fun g : S3 => g 0) h
  exact (by decide : ¬ (cycle ^ 2 : S3) 0 = cycle 0) h0

theorem s3_card : Fintype.card S3 = 6 := by rw [Fintype.card_perm]; decide

theorem cycle_sign : Equiv.Perm.sign cycle = 1 := by
  rw [cycle, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), neg_mul_neg, one_mul]

/-- The same F_343 for both powers. Coordinates are coefficients of `1,a,a²`, `a³=2`. -/
abbrev Residue7 := ZMod 7 × ZMod 7 × ZMod 7

def mul7 (x y : Residue7) : Residue7 :=
  (x.1*y.1 + 2*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1+x.2.1*y.1+2*x.2.2*y.2.2,
   x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)

def pow7 (x : Residue7) (n : ℕ) : Residue7 := (mul7 x)^[n] (1,0,0)

theorem cubic7_irreducible : Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ZMod 7)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_X_pow_sub_C]
    decide
  · intro x hx
    have hh : ∀ y : ZMod 7, y ^ 3 ≠ 2 := by decide
    apply hh x
    simpa [Polynomial.IsRoot, sub_eq_zero] using hx

def tag7 (i : Fin 3) (even : Bool) : Residue7 :=
  (if even then 4 else 2, (4 : ZMod 7) ^ i.val, 0)

def actualTag7 (g : S3) : Residue7 := tag7 (g 0) (Equiv.Perm.sign g == 1)

theorem tag7_power_one (i : Fin 3) (even : Bool) :
    pow7 (tag7 (cycle⁻¹ i) even) 7 = tag7 i even := by
  fin_cases i <;> cases even <;> decide

set_option maxRecDepth 4096 in
theorem tag7_power_two (i : Fin 3) (even : Bool) :
    pow7 (tag7 ((cycle ^ 2)⁻¹ i) even) 49 = tag7 i even := by
  fin_cases i <;> cases even <;> decide

theorem tag7_actual_both (g : S3) :
    pow7 (actualTag7 (cycle⁻¹ * g)) 7 = actualTag7 g ∧
    pow7 (actualTag7 ((cycle ^ 2)⁻¹ * g)) (7^2) = actualTag7 g := by
  constructor
  · simpa [actualTag7, Equiv.Perm.mul_apply, cycle_sign] using
      tag7_power_one (g 0) (Equiv.Perm.sign g == 1)
  · simpa [actualTag7, Equiv.Perm.mul_apply, cycle_sign] using
      tag7_power_two (g 0) (Equiv.Perm.sign g == 1)

set_option maxRecDepth 4096 in
theorem tag7_wrong_square : pow7 (actualTag7 (cycle⁻¹ * (1 : S3))) (7^2) ≠ actualTag7 1 := by
  decide

theorem square_does_not_lift : ((1 + 7 : ℤ)^49 - (1+7)) % 49 = 42 := by decide

theorem split31_roots : (4 : ZMod 31)^3 = 2 ∧ (7 : ZMod 31)^3 = 2 ∧ (20 : ZMod 31)^3 = 2 ∧
    (5 : ZMod 31)^2 + 5 + 1 = 0 ∧ (25 : ZMod 31)^2 + 25 + 1 = 0 := by decide

/-- Encodes the residue tag by its position among the six distinguishable names.
For 7 the sorted coefficients of `a` are 1,2,4, so the order of slots is 0,2,1. -/
def code7 (i : Fin 3) (even : Bool) : Fin 7 :=
  ⟨(if even then 3 else 0) + (if i = 0 then 0 else if i = 1 then 2 else 1), by
    split_ifs <;> decide⟩

theorem code7_equivalence (i j : Fin 3) (b d : Bool) :
    code7 i b = code7 j d ↔ tag7 i b = tag7 j d := by
  fin_cases i <;> fin_cases j <;> cases b <;> cases d <;> decide

noncomputable section

/-- ASHI's normalized local colengths on the reciprocal band `[7/8,1]`
and its two translates. The second `j=1` panel also contributes. -/
def shortPanel : CorrelationReads (Fin 3) :=
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  panelReads (p := 7) (fun _ => code7 0 true) (fun _ => code7 0 true)
    (![2, 1, 2]) (![1, 2, 2]) (fun _ => 1) (fun _ => 2)

/-- The two input labels/levels for *each* column pair in this one prepared
three-slot window. Pair 2 uses levels 0 and 2, not two new residue maps. -/
def shortLow (i : Fin 3) : S3 × ℕ := if i = 1 then (cycle,1) else (1,0)

def shortHigh (i : Fin 3) : S3 × ℕ := if i = 0 then (cycle,1) else (cycle^2,2)

def untwistShort (x : S3 × ℕ) : S3 := cycle⁻¹ ^ x.2 * x.1

theorem short_addresses (i : Fin 3) : untwistShort (shortLow i) = 1 ∧ untwistShort (shortHigh i) = 1 := by
  constructor <;> ext j <;> fin_cases i <;> fin_cases j <;> decide

theorem shortPanel_from_addresses : shortPanel =
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
     let code (x : S3 × ℕ) := code7 (untwistShort x 0) (Equiv.Perm.sign (untwistShort x) == 1)
     panelReads (p := 7) (fun i => code (shortLow i)) (fun i => code (shortHigh i))
       (![2,1,2]) (![1,2,2]) (fun _ => 1) (fun _ => 2)) := by
  have hl : (fun i => untwistShort (shortLow i)) = fun _ => 1 := funext fun i => (short_addresses i).1
  have hh : (fun i => untwistShort (shortHigh i)) = fun _ => 1 := funext fun i => (short_addresses i).2
  have h1 (i : Fin 3) := congrFun hl i
  have h2 (i : Fin 3) := congrFun hh i
  simp only [h1, h2, map_one]
  rfl

def shortWeight (i : Fin 3) : ℝ := (if i = 0 then 1/56 else 1/392) * Real.log 7

theorem short_local_realization :
    shortPanel.bill Finset.univ shortWeight = (2/49 + 1/98) * Real.log 7 ∧
    0 < (1/98 : ℝ) * Real.log 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hh (i : Fin 3) : shortPanel.net i = shortPanel.collision i := panel_net _ _ _ _ _ _ i
  constructor
  · simp only [CorrelationReads.bill, Fin.sum_univ_three, hh]
    simp [shortPanel, panelReads, shortWeight]
    ring
  · exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Pairing from a volume upper bound can be charged to this packet only with
an explicit fee. Here the two ASHI terms are written in the dispersion form. -/
theorem centered_with_ashi_fee {ι J V : Type} [AddCommGroup V] [Module ℝ V]
    {P : CorrelationReads ι} {s : Finset ι} {w : ι → ℝ}
    {E C₁ C₂ Mminus Mzero fill rate split D extra : ℝ}
    (j : Finset J) (A K C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B R : V →ₗ[ℝ] ℝ) (e : ℝ)
    (d : J → V) (c : J → ℝ) (q : V)
    (L : PackedReadComparison P s w E C₁ C₂ Mminus Mzero fill rate split D
      (extra + (C q q - B q * R q / e + leafCharge j (ashiEnergy A K C B R e) d c))) :
    C₁ + C₂ - Mminus * Mzero / E ≤
      D - rate * Mminus + (extra + (A q q + K q q + dispersion j (ashiEnergy A K C B R e) d c q)) +
      L.splitError + L.recoveryError + 3 * ∑ i ∈ s, w i * P.err i := by
  simpa only [← ashi_volume_identity j A K C B R e d c q] using L.centered

/-- Algebraic value of a nonnegative local price population on the exterior
scalar. The input width of the matrix is not an upper bound on this fee. -/
def exteriorFee (p : ℕ) (a b : ℤ) : ℝ := Real.log ((contactMatrix p a b).det : ℝ)

theorem exteriorFee_ge {p : ℕ} (hp : 0 < p) (a b : ℤ) : Real.log p ≤ exteriorFee p a b := by
  apply Real.log_le_log (by positivity)
  rw [contact_det]
  push_cast
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A selected-chamber packed subtest, not the exhaustive prime sieve. The
core is the three bands above, with weight 1/2 for the chosen place at 7.
The filler is the uniform band Q²[1,8/7] inside [L₀,2L₀] in log units
(L₀=2 log Q). Only its indicated cross panel is charged in this subtest. -/
def shortPackedReads : CorrelationReads (Sum (Fin 3) Unit) :=
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  let F := panelReads (p := 31) (fun (_ : Unit) => 0) (fun _ => 0)
    (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 2)
  ⟨Sum.elim shortPanel.signal F.signal, Sum.elim shortPanel.neutral F.neutral,
    Sum.elim shortPanel.joint F.joint, Sum.elim shortPanel.mask F.mask,
    Sum.elim shortPanel.marker F.marker, Sum.elim shortPanel.collision F.collision,
    Sum.elim shortPanel.err F.err, Sum.rec shortPanel.signal_ge F.signal_ge,
    Sum.rec shortPanel.neutral_ge F.neutral_ge, Sum.rec shortPanel.joint_le F.joint_le⟩

def shortPackedWeight : Sum (Fin 3) Unit → ℝ :=
  Sum.elim (fun i => shortWeight i / 2) (fun _ => Real.log 31 / (8*31^2))

def shortMass : ℝ := (1/8)*(2+1/7+2/49)

def shortLength : ℝ := Real.log (8/7)

def shortSplit : ℝ := shortMass * Real.log 31

def shortCross : ℝ := 2 * Real.log 31 / (8*31^2)

set_option maxHeartbeats 800000 in
theorem shortPacked_net_read :
    ∀ i, shortPackedReads.net i = shortPackedReads.collision i := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  intro i
  cases i with
  | inl i =>
    change shortPanel.net i = shortPanel.collision i
    exact panel_net (p := 7) (fun _ => code7 0 true) (fun _ => code7 0 true)
      (![2,1,2]) (![1,2,2]) (fun _ => 1) (fun _ => 2) i
  | inr i =>
    exact panel_net (p := 31) (fun _ : Unit => 0) (fun _ => 0)
      (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 2) i

theorem shortPacked_bill :
    shortPackedReads.bill Finset.univ shortPackedWeight = (1/49 + 1/196)*Real.log 7 + shortCross := by
  unfold CorrelationReads.bill
  simp only [shortPacked_net_read, Fintype.sum_sum_type, Fin.sum_univ_three]
  norm_num [shortPackedReads, shortPackedWeight, shortPanel, panelReads, shortWeight, shortCross]
  ring

/-- Every listed contribution includes its actual decoy column pair. There is
no subtraction of this archimedean cost when that pair has residue rank two. -/
def shortExterior : ℝ :=
  (1/49 + 1/196) * exteriorFee 7 0 0 + (1/112 + 2/784)*exteriorFee 7 0 1 +
  (2*exteriorFee 31 0 0 + exteriorFee 31 0 1)/(8*31^2) + shortSplit

def shortPacked_budget :
    PackedReadComparison shortPackedReads Finset.univ shortPackedWeight 6
      ((1/49)*Real.log 7) ((1/196)*Real.log 7) shortMass (5*shortLength) (6*shortLength)
      (Real.log 31 + 11*shortLength/6) (Real.log 31) shortExterior 0 := by
  refine ⟨?_, by norm_num, by norm_num [shortMass], ?_, max 0 (shortMass*shortLength-shortCross),
    0, shortSplit, ?_, ?_, ?_⟩
  · intro i _
    cases i with
    | inl i => unfold shortPackedWeight shortWeight; dsimp; split_ifs <;> positivity
    | inr i => simp only [shortPackedWeight, Sum.elim_inr]; positivity
  · ring_nf
    rfl
  · simp_rw [← shortPacked_net_read]
    change _ ≤ shortPackedReads.bill _ _ + _
    rw [shortPacked_bill]
    linarith only [le_max_right 0 (shortMass*shortLength-shortCross)]
  · unfold shortSplit
    linarith only [mul_comm (Real.log 31) shortMass]
  · rw [shortPacked_bill]
    unfold shortExterior exteriorFee shortCross
    simp only [contact_det, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Int.cast_natCast]
    have h7 : 0 ≤ Real.log ((7 + ((0 : ℤ) - 1)^2 : ℤ) : ℝ) := by norm_num; positivity
    have h31 : 0 ≤ Real.log ((31 + ((0 : ℤ) - 1)^2 : ℤ) : ℝ) := by norm_num; positivity
    push_cast at h7 h31 ⊢
    linarith only [h7,h31]

theorem all_pairs_fee {p : ℕ} (hp : 0 < p) :
    36 * Real.log p ≤ ∑ a : Fin 6, ∑ b : Fin 6, exteriorFee p a.val b.val := by
  have h : (∑ _a : Fin 6, ∑ _b : Fin 6, Real.log p) ≤ _ :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => exteriorFee_ge hp a.val b.val
  norm_num [← mul_assoc] at h
  exact h

/-- When a full address product is priced by a Kronecker product, the
unmatched pairs already cost the leading split+filler scale. This theorem
only concerns this exterior-product implementation, not arbitrary probes. -/
theorem full_pair_excess_floor {D bill Cext Mminus rate split e : ℝ}
    (hall : 6 * Cext + split * Mminus ≤ D) (hbill : bill = Cext + split * Mminus)
    (hrecover : (rate-split)*Mminus - e ≤ Cext) :
    D - rate * Mminus ≥ bill - rate * Mminus + 5 * ((rate-split)*Mminus - e) := by
  linarith

theorem after_full_pair_recovery {D Cext Mminus rate split e B κ : ℝ}
    (hall : 6 * Cext + split * Mminus ≤ D)
    (hrecover : (rate-split)*Mminus - e ≤ Cext)
    (hgap : κ * B^2 < 5*(rate-split)*Mminus - 6*e) :
    κ * B^2 < D - rate*Mminus := by linarith

/-- Sharp per-pair scale distinction, before any archimedean comparison. -/
theorem square_phase_ratio (p : ℝ) (hp : 1 < p) :
    ((1-1/p)*p⁻¹^2 * Real.log p) / (Real.log p / p) = (1-1/p)/p := by
  field_simp [(Real.log_pos hp).ne', (by linarith : p ≠ 0)]

/-- A fiber-constant carry only reads the averaged second argument. The
hypothesis is right-translation invariance, not commutativity. -/
theorem quotient_average {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v x y z : V)
    (hx : W v x = W v y) (hy : W v y = W v z) :
    W v ((1/3 : ℝ) • (x+y+z)) = W v x := by
  simp [hx, hy, smul_eq_mul]
  ring

theorem quotient_kills_mean_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v x y z : V)
    (hx : W v x = W v y) (hy : W v y = W v z) (hzero : x+y+z = 0) : W v x = 0 := by
  have hh := quotient_average W v x y z hx hy
  simpa [hzero] using hh.symm

/-- A real standard two-dimensional representation in the basis
`(e₀-e₂,e₁-e₂)`, here over the complex numbers. -/
def augment (x : Fin 2 → ℂ) : Fin 3 → ℂ := ![x 0,x 1,-x 0-x 1]

theorem augment_sum (x : Fin 2 → ℂ) : ∑ i, augment x i = 0 := by
  simp [augment, Fin.sum_univ_three]

def standardMap (g : S3) : Module.End ℂ (Fin 2 → ℂ) where
  toFun x := ![augment x (g⁻¹ 0), augment x (g⁻¹ 1)]
  map_add' x y := by
    have ha (i : Fin 3) : augment (x+y) i = augment x i + augment y i := by
      fin_cases i <;> simp [augment]
      ring
    ext i
    fin_cases i <;> simp [ha]
  map_smul' a x := by
    have ha (i : Fin 3) : augment (a • x) i = a * augment x i := by
      fin_cases i <;> simp [augment]
      ring
    ext i
    fin_cases i <;> simp [ha, smul_eq_mul]

theorem augment_standard (g : S3) (x : Fin 2 → ℂ) (i : Fin 3) :
    augment (standardMap g x) i = augment x (g⁻¹ i) := by
  have hp : (∑ j : Fin 3, augment x (g⁻¹ j)) = 0 := by
    simpa using (Equiv.sum_comp g⁻¹ (augment x)).trans (augment_sum x)
  fin_cases i
  · rfl
  · rfl
  · simp only [Fin.sum_univ_three] at hp
    change -augment x (g⁻¹ 0) - augment x (g⁻¹ 1) = augment x (g⁻¹ 2)
    linear_combination -hp

def standardRep : Representation ℂ S3 (Fin 2 → ℂ) where
  toFun := standardMap
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext i
    have h1 (j : Fin 2) (z : Fin 2 → ℂ) (g' : S3) :
        standardMap g' z j = augment z (g'⁻¹ (Fin.castSucc j)) := by fin_cases j <;> rfl
    simp only [mul_apply_eq_comp, h1, augment_standard, mul_inv_rev,
      Equiv.Perm.mul_apply]

theorem standard_dimension : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp

theorem standard_cycle (x : Fin 2 → ℂ) : standardMap cycle x = ![-x 0-x 1,x 0] := by
  have h0 : cycle⁻¹ 0 = 2 := by decide
  have h1 : cycle⁻¹ 1 = 0 := by decide
  simp [standardMap, augment, h0, h1]

theorem standard_swap (x : Fin 2 → ℂ) : standardMap transposition x = ![x 0,-x 0-x 1] := by
  have h0 : transposition⁻¹ 0 = 0 := by decide
  have h1 : transposition⁻¹ 1 = 2 := by decide
  simp [standardMap, augment, h0, h1]

/-- Test of irreducibility by the two actual generator actions (no census of
irreducible characters is needed). -/
theorem standard_no_proper_invariant (U : Submodule ℂ (Fin 2 → ℂ))
    (hC : ∀ x ∈ U, standardMap cycle x ∈ U)
    (hS : ∀ x ∈ U, standardMap transposition x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hb : U = ⊥
  · exact Or.inl hb
  right
  have hex : ∃ x ∈ U, x ≠ 0 := by
    by_contra! h
    apply hb
    apply bot_unique
    intro y hy
    rw [h y hy]
    exact Submodule.zero_mem _
  obtain ⟨x, hx, hn⟩ := hex
  have get1 : ∀ y ∈ U, y 0 + 2*y 1 ≠ 0 → ![(0 : ℂ),1] ∈ U := by
    intro y hy hy0
    have hdiff := U.sub_mem hy (hS _ hy)
    have hv : y - standardMap transposition y = ![0, y 0+2*y 1] := by
      rw [standard_swap]
      funext i
      fin_cases i <;> simp
      ring
    rw [hv] at hdiff
    have hh := U.smul_mem (y 0+2*y 1)⁻¹ hdiff
    rwa [show (y 0+2*y 1)⁻¹ • (![0,y 0+2*y 1] : Fin 2 → ℂ) = ![0,1] by
      funext i; fin_cases i <;> simp [hy0, smul_eq_mul]] at hh
  have h1 : (![(0 : ℂ),1] : Fin 2 → ℂ) ∈ U := by
    by_cases hc : x 0 + 2*x 1 = 0
    · apply get1 _ (hC _ hx)
      rw [standard_cycle]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hz
      apply hn
      funext i
      fin_cases i
      · change x 0 = 0; linear_combination (1/3 : ℂ) * hc + (2/3 : ℂ) * hz
      · change x 1 = 0; linear_combination (1/3 : ℂ) * hc - (1/3 : ℂ) * hz
    · exact get1 _ hx hc
  have h0 : (![(1 : ℂ),0] : Fin 2 → ℂ) ∈ U := by
    have hh := U.neg_mem (hC _ h1)
    rwa [standard_cycle, show -(![-(![(0 : ℂ),1] : Fin 2 → ℂ) 0 - ![(0 : ℂ),1] 1,
      ![(0 : ℂ),1] 0] : Fin 2 → ℂ) = ![1,0] by funext i; fin_cases i <;> simp] at hh
  apply top_unique
  intro y _
  have hh := U.add_mem (U.smul_mem (y 0) h0) (U.smul_mem (y 1) h1)
  rwa [show y 0 • ![1,0] + y 1 • ![0,1] = y by funext i; fin_cases i <;> simp [smul_eq_mul]] at hh

theorem standard_irreducible : standardRep.IsIrreducible := by
  apply (isSimpleOrder_iff _).mpr
  have hne : (⊥ : Subrepresentation standardRep) ≠ ⊤ := by
    intro h
    have hx : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation standardRep).toSubmodule := by trivial
    rw [← h] at hx
    change (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) at hx
    simp at hx
  refine ⟨⟨⟨⊥, ⊤, hne⟩⟩, fun U => ?_⟩
  rcases standard_no_proper_invariant U.toSubmodule (fun _ hx => U.apply_mem_toSubmodule cycle hx)
      (fun _ hx => U.apply_mem_toSubmodule transposition hx) with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

def omega3 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem omega3_norm : ‖omega3‖ = 1 := by
  rw [omega3, Complex.norm_exp]
  have h : ((2 * (Real.pi : ℂ) * Complex.I / 3 : ℂ)).re = 0 := by
    rw [show (2 * (Real.pi : ℂ) * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp [Complex.mul_re]
  rw [h, Real.exp_zero]

theorem omega3_sum : 1 + omega3 + omega3^2 = 0 := by
  have hr : IsPrimitiveRoot omega3 3 := by simpa [omega3] using Complex.isPrimitiveRoot_exp 3 (by decide)
  simpa [Finset.sum_range_succ] using hr.geom_sum_eq_zero (by decide)

/-- Rotation coordinate test of the standard block, with full unit mass on
all six group elements (not the normalized character). -/
def rotationTest (ω : ℂ) (g : S3) : ℂ := ω ^ (g 0).val

theorem rotation_mass {ω : ℂ} (hw : ‖ω‖ = 1) : ∑ g : S3, ‖rotationTest ω g‖ ^ 2 = 6 := by
  simp [rotationTest, norm_pow, hw, s3_card]

theorem rotation_fiber_zero (ω : ℂ) (hω : 1+ω+ω^2 = 0) (g : S3) :
    rotationTest ω g + rotationTest ω (cycle*g) + rotationTest ω (cycle^2*g) = 0 := by
  simp only [rotationTest, Equiv.Perm.mul_apply]
  generalize g 0 = i
  have h01 : cycle 0 = 1 := by decide
  have h12 : cycle 1 = 2 := by decide
  have h20 : cycle 2 = 0 := by decide
  have h02 : (cycle ^ 2 : S3) 0 = 2 := by decide
  have h10 : (cycle ^ 2 : S3) 1 = 0 := by decide
  have h21 : (cycle ^ 2 : S3) 2 = 1 := by decide
  have h0 : ω ^ (0 : Fin 3).val = 1 := by simp
  have h1 : ω ^ (1 : Fin 3).val = ω := by simp
  have h2 : ω ^ (2 : Fin 3).val = ω^2 := rfl
  fin_cases i
  · change ω ^ (0 : Fin 3).val + ω ^ (cycle 0).val + ω ^ ((cycle ^ 2 : S3) 0).val = 0
    rwa [h01,h02,h0,h1,h2]
  · change ω ^ (1 : Fin 3).val + ω ^ (cycle 1).val + ω ^ ((cycle ^ 2 : S3) 1).val = 0
    rw [h12,h10,h0,h1,h2]
    linear_combination hω
  · change ω ^ (2 : Fin 3).val + ω ^ (cycle 2).val + ω ^ ((cycle ^ 2 : S3) 2).val = 0
    rw [h20,h21,h0,h1,h2]
    linear_combination hω

theorem rotation_is_coefficient (g : S3) :
    rotationTest omega3 g = standardRep g⁻¹ ![1,omega3] 0 := by
  change omega3 ^ (g 0).val = augment ![1,omega3] ((g⁻¹)⁻¹ 0)
  rw [inv_inv]
  generalize g 0 = i
  fin_cases i
  · change omega3^0 = 1; simp
  · change omega3^1 = omega3; simp
  · change omega3^2 = -1-omega3; linear_combination omega3_sum

theorem actual_rotation_mass : ∑ g : S3, ‖rotationTest omega3 g‖^2 = 6 := rotation_mass omega3_norm

theorem square_continuum_s3 (B : ℝ) : (Fintype.card S3 : ℝ) * B^2 / 4 = (3/2)*B^2 := by
  rw [s3_card]
  push_cast
  ring

theorem step_gate_s3 : 3 * (Fintype.card S3 : ℝ) / (16*(2 : ℝ)^2) = 9/32 := by
  norm_num [s3_card]

theorem smooth_gap_from_paid {θ : S3 → ℂ} (W : Shtukas.Option4.PureSignal θ 2 6)
    {κ : ℝ} (hκ : κ < 3/4) : κ < Shtukas.Option4.smoothSlope θ W.test := by
  have h := W.smooth_gap
  norm_num at h
  linarith

/-- The exact missing finite comparison, in the consumer's units. The two
prime powers enter *before* taking the paid normalized bound. -/
theorem paid_power_window {ι : Type} {P : CorrelationReads ι} {s : Finset ι}
    {w : ι → ℝ} {C₁ C₂ Mminus Mzero fill rate split D extra B κ : ℝ}
    (L : PackedReadComparison P s w 6 C₁ C₂ Mminus Mzero fill rate split D extra)
    (paid : D - rate*Mminus + extra + L.splitError + L.recoveryError +
      3 * ∑ i ∈ s, w i * P.err i ≤ κ * B^2) :
    C₁ + C₂ - Mminus * Mzero / 6 ≤ κ * B^2 := L.centered.trans paid

/-- Exact, un-tilted splitting of the promoted prime-side expression. -/
theorem promoted_power_split (sh : S3 → ℕ → ℝ) (K₀ : ℕ) (T : ℝ) (f : S3 → ℝ → ℝ) :
    correlationPowers sh K₀ T (· ≤ 2) f =
      correlationPowers sh K₀ T (· = 1) f + correlationPowers sh K₀ T (· = 2) f := by
  classical
  unfold correlationPowers
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h1 : j = 1
  · subst j; simp
  by_cases h2 : j = 2
  · subst j; simp
  have hlo := (Finset.mem_Icc.mp hj).1
  have hhi : ¬ j ≤ 2 := by omega
  simp [h1,h2,hhi]

/-- Exact output of a paid packed window to the Phase 4 interface. -/
theorem paid_phase4_window {ι : Type} {P : CorrelationReads ι} {s : Finset ι} {w : ι → ℝ}
    {sh : S3 → ℕ → ℝ} {K₀ : ℕ} {T : ℝ} {f : S3 → ℝ → ℝ} {fill rate split D extra B κ : ℝ}
    (L : PackedReadComparison P s w 6 (correlationPowers sh K₀ T (· = 1) f)
      (correlationPowers sh K₀ T (· = 2) f) (weightedMass T f) (mass T f) fill rate split D extra)
    (paid : D - rate * weightedMass T f + extra + L.splitError + L.recoveryError +
      3 * ∑ i ∈ s, w i * P.err i ≤ κ * B^2) :
    correlationPowers sh K₀ T (· ≤ 2) f - trivialMassTerm T f ≤ κ * B^2 := by
  rw [promoted_power_split, trivialMassTerm, s3_card]
  exact paid_power_window L paid

end

end Shtukas.Stage3b
