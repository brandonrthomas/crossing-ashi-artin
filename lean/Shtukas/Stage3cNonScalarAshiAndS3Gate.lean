module

public import Shtukas.Stage3cSingleRateFolding

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Unequal leaf shares, two directions in one symmetric block, and
finite-window criteria. The volume inequality itself is an explicit
hypothesis, not an import of the analytic source. -/
noncomputable section
open scoped BigOperators Matrix
open Shtukas.Stage3a
namespace Shtukas.Stage3c

section Shares
variable {ι : Type*} [Fintype ι]

def roots (w : ι → ℝ) : ℝ := ∑ i, Real.sqrt (w i)
def share (w : ι → ℝ) (i : ι) : ℝ := Real.sqrt (w i) / roots w
def energy (w c : ι → ℝ) : ℝ := ∑ i, w i / c i
def dispersion (w c : ι → ℝ) (whole : ℝ) : ℝ := energy w c - whole

/-- Exact gap in the Cauchy inequality. Zeros are allowed here. -/
theorem share_gap {w c : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = 1) :
    energy w c - roots w ^ 2 = ∑ i, (Real.sqrt (w i) - c i * roots w)^2 / c i := by
  have h (i : ι) : (Real.sqrt (w i) - c i * roots w)^2 / c i =
      w i / c i - 2 * roots w * Real.sqrt (w i) + c i * roots w ^ 2 := by
    field_simp [(hc i).ne']
    nlinarith only [Real.sq_sqrt (hw i)]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs]
  unfold energy roots
  ring

theorem energy_lower {w c : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = 1) : roots w ^ 2 ≤ energy w c := by
  rw [← sub_nonneg, share_gap hw hc hs]
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hc i).le

/-- The minimum over the open real simplex. This is a relaxation of the
common negative-power-of-two shares of the volume theorem. -/
theorem share_minimum [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    (∀ i, 0 < share w i) ∧ (∑ i, share w i) = 1 ∧ energy w (share w) = roots w ^ 2 ∧
    ∀ c, (∀ i, 0 < c i) → ∑ i, c i = 1 → energy w (share w) ≤ energy w c := by
  have hr : 0 < roots w := Finset.sum_pos (fun i _ => Real.sqrt_pos_of_pos (hw i)) Finset.univ_nonempty
  have hc (i : ι) : 0 < share w i := div_pos (Real.sqrt_pos_of_pos (hw i)) hr
  have hs : ∑ i, share w i = 1 := by
    unfold share
    rw [← Finset.sum_div]
    exact div_self hr.ne'
  have he : energy w (share w) = roots w ^ 2 := by
    rw [← sub_eq_zero, share_gap (fun i => (hw i).le) hc hs]
    simp [share, hr.ne']
  refine ⟨hc, hs, he, fun c h1 h2 => ?_⟩
  rw [he]
  exact energy_lower (fun i => (hw i).le) h1 h2

theorem dispersion_opt [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (whole : ℝ) :
    dispersion w (share w) whole = roots w ^ 2 - whole := by
  rw [dispersion, (share_minimum hw).2.2.1]

theorem equal_share [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    energy w (fun _ => 1 / (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ) * ∑ i, w i ∧
    roots w ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, w i := by
  have he : energy w (fun _ => 1 / (Fintype.card ι : ℝ)) = (Fintype.card ι : ℝ) * ∑ i, w i := by
    simp [energy, div_eq_mul_inv, ← Finset.sum_mul, mul_comm]
  refine ⟨he, ?_⟩
  rw [← he]
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine energy_lower hw (fun _ => by positivity) ?_
  simp [hn.ne']

/-- In a mixed list, a strictly positive share on a zero leaf precludes
attainment of the relaxed value. -/
theorem positive_waste {w c : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i = 1) (hr : 0 < roots w) {j : ι} (hj : w j = 0) :
    roots w ^ 2 < energy w c := by
  rw [← sub_pos, share_gap hw hc hs]
  apply Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (hc i).le)
  refine ⟨j, Finset.mem_univ _, ?_⟩
  rw [hj, Real.sqrt_zero, zero_sub, neg_sq]
  exact div_pos (sq_pos_of_pos (mul_pos (hc _) hr)) (hc _)

/-- Merge two equal-depth siblings. -/
theorem dyadic_merge (a b d : ℝ) : a / (d/2) + b / (d/2) = 2*(a+b)/d := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Shares

section Block

/-- Two possible shear bases. The row with larger order is unchanged. -/
theorem shear_change :
    (!![1,0;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
    (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  norm_num [Matrix.det_fin_two]

theorem shear_frame (x y : ℂ) : ‖x‖^2 + ‖y‖^2 + ‖x+y‖^2 ≤ 3*(‖x‖^2+‖y‖^2) := by
  nlinarith [norm_add_le x y, norm_nonneg (x+y), sq_nonneg (‖x‖-‖y‖)]

/-- For a right translate the two coordinate lines have equal eccentric
mass; all other lines have zero. This is the half-mass test with zero flags. -/
theorem two_line_balance {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (c : G) :
    (∑ g, max (f g - f (g*c)) 0) = (∑ g, max (f (g*c) - f g) 0) := by
  have hh := Equiv.sum_comp (Equiv.mulRight c) f
  have d (g : G) : max (f g - f (g*c)) 0 - max (f (g*c) - f g) 0 = f g - f (g*c) := by
    rcases le_total (f g) (f (g*c)) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [d]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hh.symm

/-- Difference from the one-packet scalar identity: no target contact is
within any packet if each packet lies in a narrow frequency band. -/
theorem strict_volume {C₁ C₂ tail within : ℝ} (h : 0 < C₁ + C₂) (ht : 0 ≤ tail) :
    2*within < 2*(within+C₁+C₂+tail) := by linarith

/-- Input `volume` is Theorem D after the determinant-one changes and
right translation. Packet totals are before dividing by two. -/
theorem two_direction_comparison {C₁ C₂ tail eq small R arch dif leaf w frame : ℝ}
    (ht : 0 ≤ tail)
    (volume : 2*(eq+small+C₁+C₂+tail) ≤ 2*R + arch + dif + (leaf-w) + frame) :
    C₁+C₂-R ≤ (arch+dif+(leaf-w)+frame)/2 - eq - small := by linarith

/-- With these costs the two-jet price can serve the promoted grouped
interface, if the complete two-jet read is identified as indicated. -/
def blockWindow {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
    {K : ℕ} {κ tol : ℝ} {P : TwoSlotPacket G} (S : CorrelationReads P sh K)
    {C₁ C₂ tail eq small R arch dif leaf w frame fee : ℝ}
    (ht : 0 ≤ tail)
    (volume : 2*(eq+small+C₁+C₂+tail) ≤ 2*R + arch + dif + (leaf-w) + frame)
    (read : S.bill ≤ C₁+C₂+fee)
    (price : R + ((arch+dif+(leaf-w)+frame)/2-eq-small) + fee + S.error ≤
      S.rate * Shtukas.FrontB.weightedMass P.T (Shtukas.FrontB.primeProfile P.F) +
        (κ+tol)*P.B^2) : WindowComparison P sh K κ tol where
  reads := S
  budget := R + ((arch+dif+(leaf-w)+frame)/2-eq-small)
  transportError := fee
  adelic := by linarith only [read, two_direction_comparison ht volume]
  columns := price

/-- A packet supported on at most four regression cells sees neither of
the target powers of a prime above 5, nor any higher one. -/
theorem band_exclusion {G : Type*} (q : G → ℝ → ℝ) (l : ℝ) (hl : 0 < l)
    (supp : ∀ g x, q g x ≠ 0 → l ≤ x ∧ x ≤ (25/16 : ℝ)^4 * l)
    {p j : ℕ} (hp : 7 ≤ p) (hj : 1 ≤ j) (a b : G) (x : ℝ) :
    q a x * q b ((p : ℝ)^j * x) = 0 := by
  by_cases h : q a x = 0
  · rw [h, zero_mul]
  have hx := (supp a x h).1
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have hpow : (7 : ℝ) ≤ (p : ℝ)^j := hp'.trans (by
    simpa using pow_le_pow_right₀ (show 1 ≤ (p : ℝ) by linarith) hj)
  apply mul_eq_zero_of_right
  by_contra h'
  have hu := (supp _ _ h').2
  linarith only [hu, mul_le_mul hpow hx hl.le (by positivity), hl]

/-- The third packet gets the lesser order. Nonnegative contact kernels
can be summed against this pointwise inequality (no factor three). -/
def routed (x y : ℝ) : Fin 3 → ℝ :=
  if y ≤ x then ![x,0,y] else ![0,y,x]

theorem shear_domination {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∑ i, routed x y i * routed u v i ≤ x*u+y*v := by
  by_cases h : y ≤ x <;> by_cases h' : v ≤ u <;>
    simp [routed, h, h', Fin.sum_univ_three] <;> nlinarith

/-- After bounding same-packet contacts by the contacts outside the
target, the only remaining charges are common leaf and frame costs.
`masses` is the sum of the individual packet B R / e terms. -/
theorem band_reduction {target rest R self masses leaf frame : ℝ}
    (volume : 2*(target+rest) ≤ 2*R + self - masses + leaf + frame)
    (narrow : self ≤ 2*rest) : target-R ≤ (leaf+frame-masses)/2 := by linarith

open Shtukas.FrontB

/-- Rate M₀/N, identically zero filler, and both powers in `localPair`. -/
def directReads {G : Type*} [Group G] [Fintype G] (P : TwoSlotPacket G)
    (sh : G → ℕ → ℝ) (K : ℕ) : CorrelationReads P sh K where
  signal := P.localPair sh
  neutral _ := 0
  joint _ := 0
  mask _ := 0
  marker _ := 0
  localError _ := 0
  signal_read _ _ := le_rfl
  neutral_read _ _ := by simp
  joint_read _ _ := by simp
  rate := mass P.T (primeProfile P.F) / Fintype.card G
  filler := 0
  recovery := 0
  recoveryError := 0
  fill_mass := by
    have h : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    rw [mul_div_cancel₀ _ h, zero_add]
  recovery_read := by simp

def narrowWindow {G : Type*} [Group G] [Fintype G] {P : TwoSlotPacket G}
    {sh : G → ℕ → ℝ} {K : ℕ} {κ tol rest self masses leaf frame : ℝ}
    (volume : 2*(P.correlation sh K+rest) ≤ 2*P.R + self - masses + leaf + frame)
    (narrow : self ≤ 2*rest)
    (cost : (leaf+frame-masses)/2 ≤ (κ+tol)*P.B^2) : WindowComparison P sh K κ tol where
  reads := directReads P sh K
  budget := P.R + (leaf+frame-masses)/2
  transportError := 0
  adelic := by
    simp only [CorrelationReads.bill, CorrelationReads.net, directReads, add_zero, sub_zero]
    change P.correlation sh K ≤ _
    linarith only [band_reduction volume narrow]
  columns := by
    simp only [CorrelationReads.error, directReads, Finset.sum_const_zero, mul_zero, add_zero]
    rw [TwoSlotPacket.R, trivialMassTerm]
    rw [mul_div_assoc, mul_comm (weightedMass _ _)]
    exact add_le_add_right cost _

end Block

/- The standard representation and its rotation coefficient below are
adapted from `Stage3bFiniteWindowS3Prototype`. -/
abbrev S3 := Equiv.Perm (Fin 3)

def cycle : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

def transposition : S3 := Equiv.swap 1 2
theorem s3_card : Fintype.card S3 = 6 := by rw [Fintype.card_perm]; decide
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

/-- Each odd conjugacy-class orbit averages to zero on the standard
coordinate at delay one. At delay two the *same* triple has become three
copies of the identity. No quotient average on the packet itself. -/
def oddOrbit (j : ℕ) (g : S3) : ℂ :=
  rotationTest omega3 (transposition ^ j * g) +
  rotationTest omega3 ((cycle * transposition) ^ j * g) +
  rotationTest omega3 ((cycle ^ 2 * transposition) ^ j * g)

theorem oddOrbit_one (g : S3) : oddOrbit 1 g = 0 := by
  simpa only [oddOrbit, pow_one, mul_assoc] using rotation_fiber_zero omega3 omega3_sum (transposition*g)

theorem oddOrbit_two (g : S3) : oddOrbit 2 g = 3 * rotationTest omega3 g := by
  have h1 : transposition ^ 2 = 1 := by decide
  have h2 : (cycle * transposition) ^ 2 = 1 := by decide
  have h3 : (cycle ^ 2 * transposition) ^ 2 = 1 := by decide
  rw [oddOrbit, h1, h2, h3, one_mul]
  ring

theorem oddOrbit_mass : (∑ g, ‖oddOrbit 1 g‖^2) = 0 ∧ (∑ g, ‖oddOrbit 2 g‖^2) = 54 := by
  constructor
  · simp [oddOrbit_one]
  · simp only [oddOrbit_two, norm_mul, mul_pow, ← Finset.mul_sum, actual_rotation_mass]
    norm_num

theorem cycles_survive (g : S3) :
    rotationTest omega3 (cycle*g) + rotationTest omega3 (cycle^2*g) = -rotationTest omega3 g := by
  linear_combination rotation_fiber_zero omega3 omega3_sum g

/-- Sorted-layer capacity is independent of the actual Frobenius: every
individual pair of levels has this upper bound. -/
theorem cap_inter {X : Type} [DecidableEq X] (s t : Finset X) (e : Equiv.Perm X) :
    (s ∩ t.map e.toEmbedding).card ≤ min s.card t.card := by
  apply le_min (Finset.card_le_card Finset.inter_subset_left)
  simpa using Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := t.map e.toEmbedding))

/-- RMS bound for the two sorted, centered triples. -/
theorem centered_cap {ι : Type*} [Fintype ι] (x y : ι → ℝ) (k : ℝ)
    (hx : ∑ i, x i ^ 2 ≤ k) (hy : ∑ i, y i ^ 2 ≤ k) : ∑ i, x i * y i ≤ k := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show 2*(x i*y i) ≤ x i ^ 2 + y i ^ 2 by nlinarith [sq_nonneg (x i - y i)])
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

/-- Price of a class after averaging columns, if the averaged match is
known but the number of turns charged at 2 is known only by capacity. -/
theorem odd_class_price {mass capacity ratio : ℝ} (hm : mass ≤ capacity)
    (hc : capacity ≤ (1 + 3/5)*mass) (hr : ratio ≤ 9/25) :
    mass + (capacity-mass)*ratio ≤ mass + (3/5)*(9/25)*mass := by
  linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hm), hc]

/-- Numeric certificate port. `base` is the paid regression residual,
`odd` is the prime-only transposition part, `u` includes *both* powers.
The final transfer error here is a bound per non-annihilated unit,
not per prime. All inputs are in B squared units. -/
theorem S3_step_certificate {base odd u actualPaid error : ℝ}
    (hbase : base ≤ -(423/100)) (hweighted : u-odd+(9/25)*odd ≤ 673/100)
    (hother : u-odd ≤ 5)
    (hcolumns : actualPaid ≤ base + (3/5)*(u-odd+(9/25)*odd))
    (htransfer : error ≤ (9/100)*(u-odd)) :
    actualPaid + error < 9/32 ∧ actualPaid + error < 3/4 := by
  constructor <;> linarith

/-- Alternatively certify a packet directly, after paying for arbitrary
transport errors. This uses the promoted sum over j ≤ 2. -/
theorem S3_folds_step {P : TwoSlotPacket S3} {sh : S3 → ℕ → ℝ} {K : ℕ} {κ tol : ℝ}
    (W : FoldWindow P sh K κ tol) (h : κ + tol < 9/32) (hb : 0 < P.B) :
    P.centered sh K < 9/32 * P.B^2 ∧ P.centered sh K < 3/4 * P.B^2 := by
  exact ⟨W.centered.trans_lt (mul_lt_mul_of_pos_right h (by positivity)),
    W.centered.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))⟩

end Shtukas.Stage3c
