module

public import Shtukas.Stage3bJointNeutralRead

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3d

open scoped BigOperators Matrix
open Finset MeasureTheory
open Shtukas.Stage3b (diagonalEnergy dispersion leafCharge)

noncomputable section

/-- Integer orders; index `j` compares orders at `j` and `j+1`. -/
structure Descent (J : ℕ) where
  order : ℕ → ℕ
  decreases : ∀ j < J, order (j + 1) ≤ order j

namespace Descent

variable {J : ℕ}

def drop (a : Descent J) (j : ℕ) : ℕ := a.order j - a.order (j + 1)

def lowMixed (a : Descent J) : ℕ := ∑ j ∈ range J, a.order (j + 1) * a.drop j

def highMixed (a : Descent J) : ℕ := ∑ j ∈ range J, a.order j * a.drop j

def dropSquares (a : Descent J) : ℕ := ∑ j ∈ range J, a.drop j ^ 2

theorem step (a : Descent J) {j : ℕ} (hj : j < J) : a.order (j + 1) + a.drop j = a.order j := by
  unfold drop
  have := a.decreases j hj
  omega

theorem order_le_start (a : Descent J) {j : ℕ} (hj : j ≤ J) : a.order j ≤ a.order 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (a.decreases j (by omega)).trans (ih (by omega))

private theorem telescope (a : Descent J) (j : ℕ) (hj : j ≤ J) :
    a.order j ^ 2 + ∑ i ∈ range j, (2 * (a.order (i + 1) * a.drop i) + a.drop i ^ 2) =
      a.order 0 ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
    calc
      _ = (a.order (j + 1) + a.drop j) ^ 2 +
          ∑ i ∈ range j, (2 * (a.order (i + 1) * a.drop i) + a.drop i ^ 2) := by ring
      _ = _ := by rw [a.step (by omega : j < J)]

theorem lowMixed_formula (a : Descent J) :
    2 * a.lowMixed = a.order 0 ^ 2 - a.order J ^ 2 - a.dropSquares := by
  have h := a.telescope J le_rfl
  rw [sum_add_distrib, ← mul_sum, ← lowMixed, ← dropSquares] at h
  omega

theorem highMixed_eq (a : Descent J) : a.highMixed = a.lowMixed + a.dropSquares := by
  unfold highMixed lowMixed dropSquares
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← a.step (mem_range.mp hj)]
  ring

theorem highMixed_formula (a : Descent J) :
    2 * a.highMixed = a.order 0 ^ 2 - a.order J ^ 2 + a.dropSquares := by
  have h := a.telescope J le_rfl
  rw [sum_add_distrib, ← mul_sum, ← lowMixed, ← dropSquares] at h
  rw [a.highMixed_eq]
  omega

theorem replication_counts (a b : Descent J) {Z w : ℕ} (ha : a.order 0 = Z)
    (hw : a.order J = w) (hb : b.order 0 = Z) (hzero : b.order J = 0) (hZ : 0 < Z) :
    2 * a.lowMixed = Z ^ 2 - w ^ 2 - a.dropSquares ∧
    2 * b.highMixed = Z ^ 2 + b.dropSquares ∧
    a.lowMixed ≤ b.highMixed ∧ 0 < b.highMixed := by
  have ha' := a.lowMixed_formula
  have hb' := b.highMixed_formula
  rw [ha, hw] at ha'
  rw [hb, hzero, zero_pow (by decide : 2 ≠ 0), Nat.sub_zero] at hb'
  have hpos : 0 < Z ^ 2 := by positivity
  exact ⟨ha', hb', by omega, by omega⟩

end Descent

theorem exact_mixed_cancellation (P Q : ℕ) (mixed : ℝ) :
    2 * ((Q : ℝ) * P - (P : ℝ) * Q) * mixed = 0 := by ring

theorem select_complement_sign {P Q H : ℝ} (hP : 0 ≤ P) (hPQ : P ≤ Q) :
    2 * (P - if 0 < H then Q else 0) * H ≤ 0 := by
  split_ifs with h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt h)

/-- The two scalar profiles really output the residue formulas used in (3).
The hypotheses describe exactly the three possible binary slot types. -/
theorem complementary_cell {D S u v : ℝ} (hD : D = 0 ∨ D = 1) (hS : S = 0 ∨ S = 1)
    (hSD : S ≤ D) (hv : 0 ≤ v) (hvu : v ≤ u) :
    min (u * S) (v * D) = v * S ∧
      max (u * S) (v * D) = v * D + (u - v) * S ∧
      min (u * (D - S)) (v * D) = v * (D - S) ∧
      max (u * (D - S)) (v * D) = u * D - (u - v) * S := by
  rcases hD with rfl | rfl <;> rcases hS with rfl | rfl
  · simp
  · norm_num at hSD
  · simp [min_eq_left hv, max_eq_right hv, min_eq_right hvu, max_eq_left hvu]
  · simp [min_eq_right hvu, max_eq_left hvu, min_eq_left hv, max_eq_right hv]

/-- Separate blocks are added, not merged by taking the product of summed masses. -/
theorem independent_block_normalization {e s n : ℝ} {copies : ℕ}
    (he : e ≠ 0) (hs : s ≠ 0) (hn : n ≠ 0) (hc : copies ≠ 0) (b r : ℝ) :
    (∑ _i : Fin copies, b * r / (2 * e)) / (2 * s * n ^ 2 * copies) =
      b * r / (4 * e * s * n ^ 2) := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcr : (copies : ℝ) ≠ 0 := by exact_mod_cast hc
  field_simp
  norm_num

/-- Exact algebra after the unequal-exponent inertia count, the equal-exponent
different contribution and the common-profile archimedean calculation. -/
theorem common_energy_extension {e δ A B R S C : ℝ} (he : e ≠ 0) :
    e * A + δ * (e * S) / 2 + (e * B) * (e * R) / e - (e * C + δ * (e * S) / 2) =
      e * (A + B * R - C) := by
  field_simp
  ring

section Energy

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- The marked leaves are a separate family from the `Z-a` empty leaves. -/
theorem binary_packet_dispersion (Z a : ℕ) (v : V) :
    dispersion (range a) W (fun _ => v) (fun _ => (Z : ℝ)⁻¹) ((a : ℝ) • v) =
      (a : ℝ) * ((Z : ℝ) - a) * diagonalEnergy W v := by
  simp only [dispersion, leafCharge, diagonalEnergy, div_inv_eq_mul, sum_const, card_range,
    nsmul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem full_packet_dispersion (Z : ℕ) (v : V) :
    dispersion (range Z) W (fun _ => v) (fun _ => (Z : ℝ)⁻¹) ((Z : ℝ) • v) = 0 := by
  rw [binary_packet_dispersion]; ring

/-- Per-step dispersion coefficient from the common leaf shares. -/
def carryDispersionCoeff (Z u : ℝ) : ℝ := u * (Z - u)

def principalCost {J : ℕ} (a : Descent J) (Z : ℝ) (D S : V) : ℝ :=
  ∑ j ∈ range J, (carryDispersionCoeff Z (a.order (j + 1)) * diagonalEnergy W D +
    diagonalEnergy W ((a.order (j + 1) : ℝ) • D + (a.drop j : ℝ) • S))

def complementCost {J : ℕ} (b : Descent J) (Z : ℝ) (D S : V) : ℝ :=
  ∑ j ∈ range J, (carryDispersionCoeff Z (b.order (j + 1)) * diagonalEnergy W D +
    diagonalEnergy W ((b.order j : ℝ) • D - (b.drop j : ℝ) • S))

private theorem plus_expand (D S : V) (u v : ℝ) :
    diagonalEnergy W (u • D + v • S) =
      u ^ 2 * diagonalEnergy W D + v ^ 2 * diagonalEnergy W S +
        (u * v) * (W D S + W S D) := by
  simp only [diagonalEnergy, map_add, map_smul, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul]
  ring

private theorem minus_expand (D S : V) (u v : ℝ) :
    diagonalEnergy W (u • D - v • S) =
      u ^ 2 * diagonalEnergy W D + v ^ 2 * diagonalEnergy W S -
        (u * v) * (W D S + W S D) := by
  simp only [diagonalEnergy, map_sub, map_smul, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  ring

private theorem principal_expand {J : ℕ} (a : Descent J) (Z : ℝ) (D S : V) :
    principalCost W a Z D S =
      (∑ j ∈ range J, ((carryDispersionCoeff Z (a.order (j + 1)) + (a.order (j + 1) : ℝ) ^ 2) *
        diagonalEnergy W D + (a.drop j : ℝ) ^ 2 * diagonalEnergy W S)) +
      (a.lowMixed : ℝ) * (W D S + W S D) := by
  unfold principalCost
  simp_rw [plus_expand]
  have h (j : ℕ) :
      let u : ℝ := a.order (j + 1)
      let v : ℝ := a.drop j
      carryDispersionCoeff Z u * diagonalEnergy W D +
        (u ^ 2 * diagonalEnergy W D + v ^ 2 * diagonalEnergy W S + u * v * (W D S + W S D)) =
        ((carryDispersionCoeff Z u + u ^ 2) * diagonalEnergy W D + v ^ 2 * diagonalEnergy W S) +
          u * v * (W D S + W S D) := by dsimp; ring
  simp_rw [h]
  rw [sum_add_distrib, ← sum_mul]
  simp [Descent.lowMixed]

private theorem complement_expand {J : ℕ} (b : Descent J) (Z : ℝ) (D S : V) :
    complementCost W b Z D S =
      (∑ j ∈ range J, ((carryDispersionCoeff Z (b.order (j + 1)) + (b.order j : ℝ) ^ 2) *
        diagonalEnergy W D + (b.drop j : ℝ) ^ 2 * diagonalEnergy W S)) -
      (b.highMixed : ℝ) * (W D S + W S D) := by
  unfold complementCost
  simp_rw [minus_expand]
  have h (j : ℕ) :
      let u : ℝ := b.order (j + 1)
      let v : ℝ := b.order j
      let w : ℝ := b.drop j
      carryDispersionCoeff Z u * diagonalEnergy W D +
        (v ^ 2 * diagonalEnergy W D + w ^ 2 * diagonalEnergy W S - v * w * (W D S + W S D)) =
        ((carryDispersionCoeff Z u + v ^ 2) * diagonalEnergy W D + w ^ 2 * diagonalEnergy W S) -
          v * w * (W D S + W S D) := by dsimp; ring
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_mul]
  simp [Descent.highMixed]

private theorem step_bound {Z a b d U v w : ℝ} (ha : 0 ≤ a) (haZ : a ≤ Z)
    (hb : 0 ≤ b) (hbZ : b ≤ Z) (hd : 0 ≤ d) (hdU : d ≤ U) :
    (carryDispersionCoeff Z a + b ^ 2) * v + d ^ 2 * w ≤ 2 * Z ^ 2 * |v| + U ^ 2 * |w| := by
  have hZ := ha.trans haZ
  have h₁ : 0 ≤ carryDispersionCoeff Z a + b ^ 2 := by unfold carryDispersionCoeff; positivity
  have h₂ : carryDispersionCoeff Z a + b ^ 2 ≤ 2 * Z ^ 2 := by
    unfold carryDispersionCoeff
    nlinarith [mul_nonneg hZ (sub_nonneg.mpr haZ), mul_nonneg hb (sub_nonneg.mpr hbZ),
      mul_nonneg hZ (sub_nonneg.mpr hbZ), sq_nonneg a]
  have h₃ : d ^ 2 ≤ U ^ 2 := by
    nlinarith [mul_nonneg (hd.trans hdU) (sub_nonneg.mpr hdU), mul_nonneg hd (sub_nonneg.mpr hdU)]
  exact add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self v) h₁).trans
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg v)))
    ((mul_le_mul_of_nonneg_left (le_abs_self w) (sq_nonneg d)).trans
      (mul_le_mul_of_nonneg_right h₃ (abs_nonneg w)))

/-- Equation (3), before division. No sign is assumed for the quadratic form.
The drop bound is the property needed of the rounded interpolation. -/
theorem replicated_cost {J Z : ℕ} (a b : Descent J) (D S : V)
    (ha : a.order 0 = Z) (hb : b.order 0 = Z) (hzero : b.order J = 0) (hZ : 0 < Z)
    (hda : ∀ j < J, (a.drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ) / J) :
    (b.highMixed : ℝ) * principalCost W a Z D S + (a.lowMixed : ℝ) * complementCost W b Z D S ≤
    (b.highMixed : ℝ) * (4 * J * (Z : ℝ) ^ 2 * |diagonalEnergy W D| +
      2 * J * (1 + (Z : ℝ) / J) ^ 2 * |diagonalEnergy W S|) := by
  let P : ℝ := a.lowMixed
  let Q : ℝ := b.highMixed
  let U : ℝ := 1 + (Z : ℝ) / J
  let M : ℝ := 2 * (Z : ℝ) ^ 2 * |diagonalEnergy W D| + U ^ 2 * |diagonalEnergy W S|
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPQ : P ≤ Q := by
    dsimp [P, Q]
    exact_mod_cast (a.replication_counts b ha rfl hb hzero hZ).2.2.1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have bound (c : Descent J) (hc : c.order 0 = Z) (d : ℕ → ℕ) (hd : ∀ j < J, d j ≤ J)
      (hc' : ∀ j < J, (c.drop j : ℝ) ≤ U) :
      (∑ j ∈ range J, ((carryDispersionCoeff Z (c.order (j + 1)) + (c.order (d j) : ℝ) ^ 2) *
        diagonalEnergy W D + (c.drop j : ℝ) ^ 2 * diagonalEnergy W S)) ≤ (J : ℝ) * M := by
    have hsum : (∑ _j ∈ range J, M) = (J : ℝ) * M := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [← hsum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have aZ := c.order_le_start (Nat.succ_le_of_lt hj')
    have bZ := c.order_le_start (hd j hj')
    rw [hc] at aZ bZ
    exact step_bound (by positivity) (by exact_mod_cast aZ) (by positivity) (by exact_mod_cast bZ)
      (by positivity) (hc' j hj')
  have hA := bound a ha (fun j => j + 1) (fun _ hj => Nat.succ_le_of_lt hj) hda
  have hB := bound b hb id (fun _ hj => hj.le) hdb
  rw [principal_expand, complement_expand]
  change Q * (_ + P * _) + P * (_ - Q * _) ≤ _
  have hcancel (x y z : ℝ) : Q * (x + P * z) + P * (y - Q * z) = Q * x + P * y := by ring
  rw [hcancel]
  calc
    _ ≤ Q * ((J : ℝ) * M) + P * ((J : ℝ) * M) :=
      add_le_add (mul_le_mul_of_nonneg_left hA hQ) (mul_le_mul_of_nonneg_left hB hP)
    _ ≤ Q * ((J : ℝ) * M) + Q * ((J : ℝ) * M) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hPQ (mul_nonneg (Nat.cast_nonneg J) hM))
    _ = _ := by dsimp [Q, M, U]; ring

theorem normalized_cost {J Z : ℕ} (a b : Descent J) (D S : V)
    (ha : a.order 0 = Z) (hb : b.order 0 = Z) (hzero : b.order J = 0) (hZ : 0 < Z)
    (hda : ∀ j < J, (a.drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ) / J) :
    ((b.highMixed : ℝ) * principalCost W a Z D S + (a.lowMixed : ℝ) * complementCost W b Z D S) /
      (b.highMixed : ℝ) ≤ 4 * J * (Z : ℝ) ^ 2 * |diagonalEnergy W D| +
        2 * J * (1 + (Z : ℝ) / J) ^ 2 * |diagonalEnergy W S| := by
  have hQ := (a.replication_counts b ha rfl hb hzero hZ).2.2.2
  apply (div_le_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < b.highMixed)).mpr
  rw [mul_comm _ (b.highMixed : ℝ)]
  exact replicated_cost W a b D S ha hb hzero hZ hda hdb

end Energy

/-- Neither the diagonal's `√2` length nor orthogonal projection onto the
quotient is the level determinant for the two-line comparison. -/
theorem comparison_lift_determinants :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      |(-1 : ℝ)| = 1 ∧ |(1 : ℝ)| = 1 := by norm_num [Matrix.det_fin_two]

theorem comparison_preserves_squares (a b : ℝ) :
    min a b ^ 2 + max a b ^ 2 = a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

theorem arch_pair_cost {κ A B C D : ℝ} (hκ : 0 ≤ κ) (h₁ : A ≤ B) (h₂ : D ≤ C) :
    (-κ * (A * C + B * D)) - (-κ * (A * D + B * C)) = κ * (B - A) * (C - D) ∧
      0 ≤ κ * (B - A) * (C - D) := by
  exact ⟨by ring, mul_nonneg (mul_nonneg hκ (sub_nonneg.mpr h₁)) (sub_nonneg.mpr h₂)⟩

/-- The final projection, keeping the three probe coordinates as coordinates
on its kernel by means of the fixed complementary main-coordinate section. -/
def probeQuotient (v : Fin 5 → ℝ) : Fin 2 → ℝ :=
  ![v 0 + v 2 + v 4, v 1 + v 3 + v 4]

theorem probeQuotient_injective_on_main {v : Fin 5 → ℝ} (h₂ : v 2 = 0) (h₃ : v 3 = 0) (h₄ : v 4 = 0)
    (h : probeQuotient v = 0) : v = 0 := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [probeQuotient, h₂, h₃, h₄] at h₀ h₁
  funext i; fin_cases i <;> assumption

theorem probe_raw_active_lift (t : ℝ) : probeQuotient ![0, 0, 0, 0, t] = ![t, t] := by
  funext i; fin_cases i <;> simp [probeQuotient]

/-- Obstruction at the `e₁+e₂` probe. Its raw preimage has coefficient one,
but has norm one while its image has norm `√2`. The level determinant map
from the Euclidean quotient line back to the packet line contracts. -/
theorem probe_metric_obstruction :
    let out := probeQuotient ![0, 0, 0, 0, 1]
    Real.sqrt ((out 0) ^ 2 + (out 1) ^ 2) = Real.sqrt 2 ∧
      (1 : ℝ) / Real.sqrt 2 < 1 ∧ Real.sqrt 2 ≠ 1 := by
  dsimp only
  rw [probe_raw_active_lift]
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, (div_lt_one (by positivity)).mpr h, ne_of_gt h⟩

/-- Equal added probe masses preserve the half-mass inequalities. -/
theorem stable_with_probes {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    m + r ≤ (2 * m + 3 * r) / 2 ∧ r ≤ (2 * m + 3 * r) / 2 := by
  constructor <;> linarith

section Quantiles

/-- Lower quantile; the domain used below is the unit probability interval. -/
def lowerQuantile (F : ℝ → ℝ) (u : ℝ) : ℝ := sInf {t : ℝ | u ≤ F t}

theorem lowerQuantile_mono_cdf {Fplus Fminus : ℝ → ℝ} {u : ℝ}
    (h : ∀ t, Fminus t ≤ Fplus t) (hb : BddBelow {t | u ≤ Fplus t})
    (hne : {t | u ≤ Fminus t}.Nonempty) : lowerQuantile Fplus u ≤ lowerQuantile Fminus u := by
  apply le_csInf hne
  intro t ht
  exact csInf_le hb ((show u ≤ Fminus t from ht).trans (h t))

/-- The strict right-gap property is implied by right continuity (and holds for
right-continuous finite step CDFs). It is needed at atoms. -/
theorem lowerQuantile_le_iff {F : ℝ → ℝ} (hm : Monotone F)
    (hgap : ∀ t v, F t < v → ∃ y > t, F y < v) {u t : ℝ}
    (hb : BddBelow {y | u ≤ F y}) (hne : {y | u ≤ F y}.Nonempty) :
    lowerQuantile F u ≤ t ↔ u ≤ F t := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨y, hyt, hy⟩ := hgap t u hbad
    have hyl : y ≤ lowerQuantile F u := by
      apply le_csInf hne
      intro x hx
      by_contra! hxy
      exact hy.not_ge ((show u ≤ F x from hx).trans (hm hxy.le))
    exact hyt.not_ge (hyl.trans h)
  · exact csInf_le hb

/-- The same uniform draw feeds both quantiles. This is an exact Lebesgue
probability statement, and includes jumps and zero-length intervals. -/
theorem common_uniform_interval {Fplus Fminus : ℝ → ℝ}
    (hmp : Monotone Fplus) (hmm : Monotone Fminus)
    (hrp : ∀ t v, Fplus t < v → ∃ y > t, Fplus y < v)
    (hrm : ∀ t v, Fminus t < v → ∃ y > t, Fminus y < v)
    (hs : ∀ u ∈ Set.Ioc (0 : ℝ) 1, BddBelow {y | u ≤ Fplus y} ∧ {y | u ≤ Fplus y}.Nonempty ∧
      BddBelow {y | u ≤ Fminus y} ∧ {y | u ≤ Fminus y}.Nonempty)
    (hl : ∀ t, 0 ≤ Fminus t) (hu : ∀ t, Fplus t ≤ 1) (hdom : ∀ t, Fminus t ≤ Fplus t)
    (t : ℝ) :
    volume.real {u ∈ Set.Ioc (0 : ℝ) 1 | lowerQuantile Fplus u ≤ t ∧ t < lowerQuantile Fminus u} =
      Fplus t - Fminus t := by
  have he : {u ∈ Set.Ioc (0 : ℝ) 1 | lowerQuantile Fplus u ≤ t ∧ t < lowerQuantile Fminus u} =
      Set.Ioc (Fminus t) (Fplus t) := by
    ext u
    constructor
    · rintro ⟨hu', hp, hm⟩
      obtain ⟨hbp, hnep, hbm, hnem⟩ := hs u hu'
      exact ⟨lt_of_not_ge fun h => hm.not_ge ((lowerQuantile_le_iff hmm hrm hbm hnem).2 h),
        (lowerQuantile_le_iff hmp hrp hbp hnep).1 hp⟩
    · rintro ⟨h₁, h₂⟩
      have hi : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨(hl t).trans_lt h₁, h₂.trans (hu t)⟩
      obtain ⟨hbp, hnep, hbm, hnem⟩ := hs u hi
      exact ⟨hi, (lowerQuantile_le_iff hmp hrp hbp hnep).2 h₂,
        lt_of_not_ge fun h => h₁.not_ge ((lowerQuantile_le_iff hmm hrm hbm hnem).1 h)⟩
  rw [he]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hdom t))]

end Quantiles

end
end Shtukas.Stage3d
