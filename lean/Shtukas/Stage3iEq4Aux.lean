module

public import Shtukas.Stage3iListLift

@[expose] public section

/-!
# Auxiliary estimates for Equation (4)

* properties of list profiles (nonnegativity, measurability, window, bound, monotonicity and
  scaling in the heights);
* sums over the lifted index;
* the row-norm bill of one copy: rows of `Stage3f.Chains.packet` have entries in `{-1, 0, 1}`;
* the dyadic order `Z = 2^κ` with `n H < Z ≤ 2 (n H + 2)` and the replication counts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter
open Shtukas.Tier1

noncomputable section

section ListProfiles

variable {G : Type} {ι : Type} [Fintype ι] (τ : ι → G) (t β : ι → ℝ)

/-- A window containing every interval of the list. -/
def listLo : ℝ := -∑ i, |t i|

def listHi : ℝ := ∑ i, (|t i| + |β i|)

theorem listProfile_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (σ : G) (x : ℝ) :
    0 ≤ listProfile τ t β w σ x := by
  classical
  unfold listProfile
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (hw i) (indicator_nonneg (fun _ _ => zero_le_one) _)
  · exact le_rfl

theorem listProfile_mono {w w' : ι → ℝ} (_hw : ∀ i, 0 ≤ w i) (hww : ∀ i, w i ≤ w' i)
    (σ : G) (x : ℝ) : listProfile τ t β w σ x ≤ listProfile τ t β w' σ x := by
  classical
  unfold listProfile
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Real.exp_pos _).le
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hww i) (indicator_nonneg (fun _ _ => zero_le_one) _)
  · exact le_rfl

theorem listProfile_smul (c : ℝ) (w : ι → ℝ) :
    listProfile τ t β (fun i => c * w i) = fun σ x => c * listProfile τ t β w σ x := by
  classical
  funext σ x
  unfold listProfile
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem measurable_listProfile (w : ι → ℝ) (σ : G) : Measurable (listProfile τ t β w σ) := by
  classical
  unfold listProfile
  refine (Real.measurable_exp.comp (measurable_id.div_const 2).neg).mul
    (Finset.measurable_sum _ fun i _ => ?_)
  split_ifs
  · exact measurable_const.mul (measurable_const.indicator measurableSet_Ico)
  · exact measurable_const

theorem listProfile_window (w : ι → ℝ) (σ : G) (x : ℝ) (hx : x ∉ Icc (listLo t) (listHi t β)) :
    listProfile τ t β w σ x = 0 := by
  classical
  unfold listProfile
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  split_ifs
  · rw [indicator_of_notMem, mul_zero]
    intro hmem
    apply hx
    have h1 : -|t i| ≤ t i := neg_abs_le _
    have h2 : |t i| ≥ t i := le_abs_self _
    have h3 : |β i| ≥ β i := le_abs_self _
    have hs1 : |t i| ≤ ∑ j, |t j| :=
      Finset.single_le_sum (f := fun j => |t j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hs2 : |t i| + |β i| ≤ ∑ j, (|t j| + |β j|) :=
      Finset.single_le_sum (f := fun j => |t j| + |β j|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    exact ⟨by unfold listLo; linarith [hmem.1], by unfold listHi; linarith [hmem.2]⟩
  · rfl

theorem listProfile_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (σ : G) (x : ℝ) :
    listProfile τ t β w σ x ≤ Real.exp (∑ i, |t i| / 2) * ∑ i, w i := by
  classical
  by_cases hx : x ∈ Icc (listLo t) (listHi t β)
  · unfold listProfile
    have he : Real.exp (-(x / 2)) ≤ Real.exp (∑ i, |t i| / 2) := by
      apply Real.exp_le_exp.mpr
      have := hx.1; unfold listLo at this
      rw [← Finset.sum_div]; linarith
    refine mul_le_mul he (Finset.sum_le_sum fun i _ => ?_)
      (Finset.sum_nonneg fun i _ => ?_) (Real.exp_pos _).le
    · split_ifs
      · by_cases hm : x ∈ Ico (t i) (t i + β i)
        · rw [indicator_of_mem hm, mul_one]
        · rw [indicator_of_notMem hm, mul_zero]; exact hw i
      · exact hw i
    · split_ifs
      · exact mul_nonneg (hw i) (indicator_nonneg (fun _ _ => zero_le_one) _)
      · exact le_rfl
  · rw [listProfile_window τ t β w σ x hx]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => hw i)

theorem listProfile_empty [IsEmpty ι] (w : ι → ℝ) : listProfile τ t β w = fun _ _ => 0 := by
  funext σ x
  simp [listProfile]

end ListProfiles

section Lifted

open Classical

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E]
variable {ι : Type} [Fintype ι] (τ : ι → L ≃ₐ[ℚ] L)

theorem sum_liftIdx (φ : ι → ℝ) :
    ∑ x : LiftIdx τ E, φ x.1 = relDeg L E * ∑ i, φ i := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ _y : {g : E ≃ₐ[ℚ] E // resHom L E g = τ i}, φ i = _
  rw [Finset.sum_const, Finset.card_univ, card_fibre L E (τ i), nsmul_eq_mul]

end Lifted

section Bill

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem packet_sq_le {M J : ℕ} (p : Fin M × Fin (J + 1)) (k : ℕ) :
    (((Stage3f.Chains.packet ℚ p k : ℚ) : ℝ)) ^ 2 ≤ 1 := by
  by_cases hp : p.2.val = 0
  · have : Stage3f.Chains.packet ℚ p = Stage3f.Chains.tailRow ℚ J p.1 0 := by
      unfold Stage3f.Chains.packet; rw [ite_eq_left hp]
    rw [this]
    unfold Stage3f.Chains.tailRow
    split_ifs <;> norm_num
  · rw [Stage3f.Chains.fresh_packet p hp k]
    split_ifs <;> norm_num

theorem rowNorm_packet_le {M J : ℕ} (p : Fin M × Fin (J + 1)) (m : ℕ) :
    rowNorm m (Stage3f.Chains.packet ℚ p) ≤ Real.sqrt m := by
  unfold rowNorm
  apply Real.sqrt_le_sqrt
  calc ∑ k ∈ range m, (((Stage3f.Chains.packet ℚ p k : ℚ) : ℝ)) ^ 2 ≤ ∑ _k ∈ range m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => packet_sq_le p k
    _ = m := by simp

theorem log_le_max_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.log x ≤ max 0 (Real.log y) := by
  rcases hx.lt_or_eq with h | h
  · exact (Real.log_le_log h hxy).trans (le_max_right _ _)
  · rw [← h, Real.log_zero]; exact le_max_left _ _

omit [IsGalois ℚ E] in
/-- **Row-norm bill of one copy.** -/
theorem copyBill_le {M' J Z : ℕ} (a' : Fin M' → Stage3d.Descent J)
    (V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E)) {B Λ : ℝ} (hB : 0 ≤ B) (hΛ0 : 0 ≤ Λ)
    (hΛ : Real.log (Real.sqrt (M' * (J + 1) : ℕ) * Real.sqrt ((J + 2) * M' : ℕ)) ≤ Λ)
    (hord : ∀ p : Fin M' × Fin (J + 1), (a' p.1).order p.2 ≤ Z)
    (hmass : ∀ p : Fin M' × Fin (J + 1), 0 ≤ mass (chainVec V0 V1 p) ∧ mass (chainVec V0 V1 p) ≤ B) :
    copyBill a' V0 V1 ≤ (M' * (J + 1) : ℕ) * (Z * B * Λ) := by
  unfold copyBill
  have hcard : Fintype.card (Fin M' × Fin (J + 1)) = M' * (J + 1) := by simp
  have hlog : ∀ p : Fin M' × Fin (J + 1), Real.log (Real.sqrt (Fintype.card
      (Fin M' × Fin (J + 1))) * rowNorm ((J + 2) * M') (Stage3f.Chains.packet ℚ p)) ≤ Λ := by
    intro p
    rw [hcard]
    refine (log_le_max_of_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (rowNorm_packet_le p _) (Real.sqrt_nonneg _))).trans ?_
    exact max_le hΛ0 hΛ
  calc ∑ p : Fin M' × Fin (J + 1),
        (if 0 < mass (((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p) then
          mass (((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p) *
            Real.log (Real.sqrt (Fintype.card (Fin M' × Fin (J + 1))) *
              rowNorm ((J + 2) * M') (Stage3f.Chains.packet ℚ p)) else 0)
      ≤ ∑ _p : Fin M' × Fin (J + 1), Z * B * Λ := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hZB : ((a' p.1).order p.2 : ℝ) * mass (chainVec V0 V1 p) ≤ Z * B :=
          mul_le_mul (by exact_mod_cast hord p) (hmass p).2 (hmass p).1 (Nat.cast_nonneg _)
        split_ifs with h
        · rw [map_smul, smul_eq_mul] at h ⊢
          calc ((a' p.1).order p.2 : ℝ) * mass (chainVec V0 V1 p) *
                Real.log (Real.sqrt (Fintype.card (Fin M' × Fin (J + 1))) *
                  rowNorm ((J + 2) * M') (Stage3f.Chains.packet ℚ p))
              ≤ ((a' p.1).order p.2 : ℝ) * mass (chainVec V0 V1 p) * Λ :=
                mul_le_mul_of_nonneg_left (hlog p) h.le
            _ ≤ Z * B * Λ := mul_le_mul_of_nonneg_right hZB hΛ0
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) hΛ0
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end Bill

section Dyadic

/-- The dyadic exponent: `n H < 2^κ ≤ 2 (n H + 2)`. -/
def dyadicExp (x : ℝ) : ℕ := Nat.clog 2 (⌈x⌉₊ + 1)

theorem dyadic_ge {x : ℝ} : x + 1 ≤ ((2 ^ dyadicExp x : ℕ) : ℝ) := by
  have h1 := Nat.le_pow_clog (b := 2) one_lt_two (⌈x⌉₊ + 1)
  have h2 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have h3 : ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 (⌈x⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  unfold dyadicExp
  push_cast at h3 ⊢
  linarith

theorem dyadic_le {x : ℝ} (hx : 0 ≤ x) : ((2 ^ dyadicExp x : ℕ) : ℝ) ≤ 2 * (x + 2) := by
  unfold dyadicExp
  set y := ⌈x⌉₊ + 1 with hy
  rcases Nat.lt_or_ge 1 y with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have hc : 0 < Nat.clog 2 y := Nat.clog_pos one_lt_two h
    have h2 : 2 ^ Nat.clog 2 y = 2 * 2 ^ (Nat.clog 2 y).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
    have h3 : 2 ^ Nat.clog 2 y < 2 * y := by rw [h2]; omega
    have h4 : ((2 ^ Nat.clog 2 y : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast h3.le
    have h5 : (y : ℝ) ≤ x + 2 := by
      rw [hy]; push_cast; linarith [Nat.ceil_lt_add_one hx]
    linarith
  · have : Nat.clog 2 y = 0 := Nat.clog_of_right_le_one h 2
    rw [this]; norm_num; linarith

theorem dyadic_pos (x : ℝ) : 0 < 2 ^ dyadicExp x := by positivity

end Dyadic

section Counts

variable {J : ℕ}

theorem lowMixed_le (a b : Stage3d.Descent J) {Z : ℕ} (ha : a.order 0 = Z)
    (hb : b.order 0 = Z) (hb0 : b.order J = 0) (hZ : 0 < Z) :
    2 * (a.lowMixed : ℝ) ≤ (Z : ℝ) ^ 2 := by
  obtain ⟨h1, -, -, -⟩ := Stage3d.Descent.replication_counts a b ha rfl hb hb0 hZ
  have : 2 * a.lowMixed ≤ Z ^ 2 := by omega
  exact_mod_cast this

theorem highMixed_ge (a b : Stage3d.Descent J) {Z : ℕ} (ha : a.order 0 = Z)
    (hb : b.order 0 = Z) (hb0 : b.order J = 0) (hZ : 0 < Z) :
    (Z : ℝ) ^ 2 ≤ 2 * (b.highMixed : ℝ) := by
  obtain ⟨-, h2, -, -⟩ := Stage3d.Descent.replication_counts a b ha rfl hb hb0 hZ
  have : Z ^ 2 ≤ 2 * b.highMixed := by omega
  exact_mod_cast this

theorem highMixed_pos (a b : Stage3d.Descent J) {Z : ℕ} (ha : a.order 0 = Z)
    (hb : b.order 0 = Z) (hb0 : b.order J = 0) (hZ : 0 < Z) : 0 < b.highMixed :=
  (Stage3d.Descent.replication_counts a b ha rfl hb hb0 hZ).2.2.2

end Counts

end

end Shtukas.Stage3i
