module

public import Shtukas.AlpogeStage1Spec

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The two normalizations of the four-terminal crossing problem

Mathematical provenance: `Transcendence/Tensor/Diagonal/PatchCrossing.lean:34–81`
(Dec 14) and `project-zeros/P/M32970.lean`. The adapter proves equivalence of
interfaces; neither lower bound is assumed or proved unconditionally here.
-/

noncomputable section
open Filter
open scoped Topology
open Shtukas.AlpogeCore.Stage1

namespace Shtukas.Option4

private def cycle {R : Type*} [Semiring R] {n l m : ℕ}
    (T : Fin 4 → Fin n → Fin l → Fin m → R) (x : Fin 4 → Fin n) : R :=
  ∑ i, ∑ j, ∑ b, ∑ a, T 0 (x 0) i b * T 1 (x 1) i a * T 2 (x 2) j a * T 3 (x 3) j b

/-- Integer tables on the four corners of a square. The two opposite bonds of
each kind have widths `u` and `v`. A single table with a corner index is used
instead of four separate table fields; the coefficient is `2^e`. -/
structure OaiCycleTerm (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  table : Fin 4 → Fin (2 ^ w) → Fin (2 ^ u) → Fin (2 ^ v) → ℤ
  e : ℤ

/-- Square contraction in the `PatchCrossing` convention. The two inner sums
may be commuted to give the companion convention used by the sign tables. -/
def OaiCycleTerm.contract {w : ℕ} (t : OaiCycleTerm w) (x : Fin 4 → Fin (2 ^ w)) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b, t.table 0 (x 0) i b * t.table 1 (x 1) i a *
    t.table 2 (x 2) j a * t.table 3 (x 3) j b

/-- `PatchCrossing.Term.Small`: the bound on the exponent is two-sided, in
addition to the exponential bound on all four integer tables. -/
def OaiCycleTerm.Small {w : ℕ} (t : OaiCycleTerm w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧ ∀ s x i a, |t.table s x i a| ≤ 2 ^ (C * w)

/-- Approximation at fixed width, length, precision, and height rate. The
representative `z` is chosen separately at each four-tuple, not once globally. -/
def OaiApprox (w r A C : ℕ) : Prop :=
  ∃ t : Fin r → OaiCycleTerm w, (∀ i, (t i).Small C) ∧
    ∀ x : Fin 4 → Fin (2 ^ w), ∃ z : ℤ,
      |(crossingTensor w x : ℝ) - ∑ i, (2 : ℝ) ^ (t i).e * (t i).contract x -
        2 ^ (A * w) * z| ≤ 1 / 2 ^ (A * w)

/-- The literal rule's term budget is `2 ^ (w / D)` with **natural** division.
The height rate can depend on both precision and the term budget. -/
def OaiCrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ r : ℕ, r ≤ 2 ^ (w / D) ∧ OaiApprox w r A C

/-- Proposition corresponding to the single field of `PatchCrossing.NoCrossing`. -/
def OaiNoCrossing : Prop := ¬ OaiCrossingRule

private theorem four_coords {n : ℕ} (x : Fin 4 → Fin n) :
    ![x 0, x 1, x 2, x 3] = x := by
  funext i
  fin_cases i <;> rfl

private theorem crossing_real {w : ℕ} (x : Fin 4 → Fin (2 ^ w)) :
    (crossingTensor w x : ℝ) = if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0 := by
  by_cases h : x 0 = x 2 ∧ x 1 = x 3 <;> simp [crossingTensor, h]

/-- Check the literal four-port formula, including the reciprocal error and
the *positive* modulus. The uniform corner bound in `Small` is just the four
conjuncts indexed by `Fin 4`. -/
theorem oaiApprox_iff_four_ports {w r A C : ℕ} :
    OaiApprox w r A C ↔
      ∃ t : Fin r → OaiCycleTerm w, (∀ i, (t i).Small C) ∧
        ∀ x₁ x₂ x₃ x₄ : Fin (2 ^ w), ∃ z : ℤ,
          |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0) -
            (∑ i, (2 : ℝ) ^ (t i).e * (t i).contract ![x₁, x₂, x₃, x₄]) -
              2 ^ (A * w) * z| ≤ ((2 : ℝ) ^ (A * w))⁻¹ := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, fun x₁ x₂ x₃ x₄ => ?_⟩
    have hcross : (crossingTensor w ![x₁, x₂, x₃, x₄] : ℝ) =
        if x₁ = x₃ ∧ x₂ = x₄ then 1 else 0 :=
      crossing_real ![x₁, x₂, x₃, x₄]
    rw [← hcross, ← one_div]
    exact h ![x₁, x₂, x₃, x₄]
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, fun x => ?_⟩
    simpa [crossing_real, one_div, four_coords] using h (x 0) (x 1) (x 2) (x 3)

private theorem contract_eq_cycle {w : ℕ} (t : OaiCycleTerm w) (x : Fin 4 → Fin (2 ^ w)) :
    t.contract x = cycle t.table x := by
  unfold OaiCycleTerm.contract cycle
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def zeroExtend {R : Type*} [Zero R] {l m : ℕ} (f : Fin l → R) (a : Fin m) : R :=
  if h : a.val < l then f ⟨a.val, h⟩ else 0

private theorem sum_zeroExtend {R : Type*} [AddCommMonoid R] {l m : ℕ}
    (hlm : l ≤ m) (f : Fin l → R) : ∑ a : Fin m, zeroExtend f a = ∑ a, f a := by
  let e := Fin.castLEEmb hlm
  have h := Finset.sum_subset (s₁ := Finset.univ.map e) (s₂ := Finset.univ)
    (f := zeroExtend (m := m) f) (Finset.subset_univ _) (fun a _ ha => by
      have hnot : ¬ a.val < l := by
        intro hlt
        exact ha (Finset.mem_map.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [zeroExtend, hnot])
  rw [Finset.sum_map] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by simp [zeroExtend, e, a.isLt]

private def pad {w : ℕ} (t : OaiCycleTerm w) :
    Fin 4 → Fin (2 ^ w) → Fin (2 ^ t.u) → Fin (2 ^ (w - t.u)) → ℤ :=
  fun s x i => zeroExtend (t.table s x i)

private theorem pad_cycle {w : ℕ} (t : OaiCycleTerm w) (x : Fin 4 → Fin (2 ^ w)) :
    cycle (pad t) x = t.contract x := by
  have hwidth := t.width
  have hdim : 2 ^ t.v ≤ 2 ^ (w - t.u) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [contract_eq_cycle]
  unfold cycle
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let f := fun (b a : Fin (2 ^ t.v)) =>
    t.table 0 (x 0) i b * t.table 1 (x 1) i a * t.table 2 (x 2) j a * t.table 3 (x 3) j b
  calc
    _ = ∑ b : Fin (2 ^ (w - t.u)), zeroExtend (fun b => ∑ a, f b a) b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.val < 2 ^ t.v
      · simp only [pad, zeroExtend, hb, dite_true]
        rw [← sum_zeroExtend hdim (f ⟨b.val, hb⟩)]
        exact Finset.sum_congr rfl fun a _ => by
          by_cases ha : a.val < 2 ^ t.v <;> simp [zeroExtend, f, ha]
      · simp [pad, zeroExtend, hb]
    _ = _ := sum_zeroExtend hdim _

private theorem pad_height {w C : ℕ} (t : OaiCycleTerm w) (ht : t.Small C)
    (s : Fin 4) (x : Fin (2 ^ w)) (i : Fin (2 ^ t.u)) (b : Fin (2 ^ (w - t.u))) :
    |pad t s x i b| ≤ (2 : ℤ) ^ (C * w) := by
  by_cases hb : b.val < 2 ^ t.v
  · simpa [pad, zeroExtend, hb] using ht.2 s x i ⟨b.val, hb⟩
  · simp [pad, zeroExtend, hb]

private def bit (z : ℕ) : ℕ → ℕ
  | 0 => z % 2
  | k + 1 => bit (z / 2) k

private theorem bit_le_one (z k : ℕ) : bit z k ≤ 1 := by
  induction k generalizing z with
  | zero => simpa only [bit] using Nat.le_of_lt_succ (Nat.mod_lt z (by decide : 0 < 2))
  | succ k ih => exact ih _

private theorem bit_expansion (L z : ℕ) (hz : z < 2 ^ L) :
    ∑ k : Fin L, 2 ^ (k : ℕ) * bit z k = z := by
  induction L generalizing z with
  | zero =>
    have hz₀ : z = 0 := by simpa using hz
    simp [hz₀]
  | succ L ih =>
    have hhalf : z / 2 < 2 ^ L := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hz)
    rw [Fin.sum_univ_succ]
    change 1 * (z % 2) + (∑ k : Fin L, 2 ^ ((k : ℕ) + 1) * bit (z / 2) k) = z
    simp_rw [pow_succ]
    -- Factor the base out of the successor digits.
    have he : (∑ k : Fin L, 2 ^ (k : ℕ) * 2 * bit (z / 2) k) =
        2 * ∑ k : Fin L, 2 ^ (k : ℕ) * bit (z / 2) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, ih _ hhalf, one_mul, Nat.mod_add_div]

private def signedBit (z : ℤ) (k : ℕ) : SignType :=
  if bit z.natAbs k = 0 then 0 else if z < 0 then -1 else 1

private theorem signedBit_cast (z : ℤ) (k : ℕ) :
    (signedBit z k : ℝ) = (if z < 0 then -1 else 1) * (bit z.natAbs k : ℝ) := by
  by_cases hb : bit z.natAbs k = 0
  · simp [signedBit, hb]
  · have he : bit z.natAbs k = 1 := by have := bit_le_one z.natAbs k; omega
    by_cases hz : z < 0 <;> simp [signedBit, he, hz]

private theorem signed_expansion (L : ℕ) (z : ℤ) (hz : z.natAbs < 2 ^ L) :
    (z : ℝ) = ∑ k : Fin L, (2 : ℝ) ^ (k : ℕ) * signedBit z k := by
  have hB : ∑ k : Fin L, (2 : ℝ) ^ (k : ℕ) * (bit z.natAbs k : ℝ) = z.natAbs := by
    exact_mod_cast bit_expansion L z.natAbs hz
  simp_rw [signedBit_cast, mul_left_comm ((2 : ℝ) ^ _)]
  rw [← Finset.mul_sum, hB]
  have habs : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs]
  by_cases h : z < 0
  · simp [h, abs_of_neg (show (z : ℝ) < 0 by exact_mod_cast h)]
  · simp [h, abs_of_nonneg (show 0 ≤ (z : ℝ) by exact_mod_cast le_of_not_gt h)]

private abbrev Layers (L : ℕ) := Fin L × Fin L × Fin L × Fin L

private def layerIndex {L : ℕ} (k : Layers L) (s : Fin 4) : Fin L :=
  if s = 0 then k.1 else if s = 1 then k.2.1 else if s = 2 then k.2.2.1 else k.2.2.2

private def layerDegree {L : ℕ} (k : Layers L) : ℕ :=
  (k.1 : ℕ) + k.2.1 + k.2.2.1 + k.2.2.2

private def layer {w L : ℕ} (t : OaiCycleTerm w) (k : Layers L) : CycleContraction w where
  p := t.u
  hp := by have := t.width; omega
  h := 0
  table s x i b := signedBit (pad t s x i b) (layerIndex k s)

private theorem layer_product {L : ℕ} (a b c d : Fin L → ℝ) :
    (∑ i, a i) * (∑ j, b j) * (∑ k, c k) * (∑ l, d l) =
      ∑ k : Layers L, a k.1 * b k.2.1 * c k.2.2.1 * d k.2.2.2 := by
  simp only [Fintype.sum_prod_type]
  rw [show (∑ i, a i) * (∑ j, b j) = ∑ i, a i * (∑ j, b j) by rw [Finset.sum_mul]]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show a i * (∑ j, b j) = ∑ j, a i * b j by rw [Finset.mul_sum]]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show a i * b j * (∑ k, c k) = ∑ k, a i * b j * c k by rw [Finset.mul_sum]]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

private theorem sum_flip4 {X Y Z H I R : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype I] [AddCommMonoid R] (f : X → Y → Z → H → I → R) :
    (∑ x, ∑ y, ∑ z, ∑ h, ∑ i, f x y z h i) = ∑ i, ∑ x, ∑ y, ∑ z, ∑ h, f x y z h i := by
  simp_rw [Finset.sum_comm (α := I) (β := R) (γ := H),
    Finset.sum_comm (α := I) (β := R) (γ := Z),
    Finset.sum_comm (α := I) (β := R) (γ := Y), Finset.sum_comm (α := I) (β := R) (γ := X)]

private theorem layer_contract {w C : ℕ} (t : OaiCycleTerm w) (ht : t.Small C)
    (x : Fin 4 → Fin (2 ^ w)) :
    (t.contract x : ℝ) = ∑ k : Layers (C * w + 1),
      (2 : ℝ) ^ layerDegree k * (layer t k).eval x := by
  let L := C * w + 1
  have hbit (s : Fin 4) (y : Fin (2 ^ w)) (i : Fin (2 ^ t.u)) (a : Fin (2 ^ (w - t.u))) :
      (pad t s y i a : ℝ) = ∑ k : Fin L, (2 : ℝ) ^ (k : ℕ) * signedBit (pad t s y i a) k := by
    apply signed_expansion
    have h := pad_height t ht s y i a
    rw [← Int.natCast_natAbs] at h
    have hn : (pad t s y i a).natAbs ≤ 2 ^ (C * w) := by exact_mod_cast h
    exact hn.trans_lt (by simp [L, pow_succ])
  rw [← pad_cycle]
  unfold cycle
  push_cast
  simp_rw [hbit, layer_product]
  rw [sum_flip4]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [CycleContraction.eval, layer, pow_zero, div_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp [layerDegree, layerIndex, pow_add]
  ring

private def withDenom {w : ℕ} (t : CycleContraction w) (h : ℕ) : CycleContraction w :=
  { t with h := h }

private theorem withDenom_eval {w : ℕ} (t : CycleContraction w) (h : ℕ)
    (x : Fin 4 → Fin (2 ^ w)) :
    (withDenom t h).eval x = (t.num x : ℝ) / 2 ^ h := by
  rw [CycleContraction.eval_eq_num]
  rfl

private theorem recode_dyadic {w : ℕ} (t : CycleContraction w) (ht : t.h = 0)
    (e : ℤ) (x : Fin 4 → Fin (2 ^ w)) :
    ∃ z : ℤ, (2 : ℝ) ^ e * t.eval x = (withDenom t (-e).toNat).eval x + z := by
  rw [withDenom_eval, CycleContraction.eval_eq_num, ht, pow_zero, div_one]
  by_cases he : 0 ≤ e
  · refine ⟨((2 : ℤ) ^ e.toNat - 1) * t.num x, ?_⟩
    rw [Int.toNat_of_nonpos (show -e ≤ 0 by omega), pow_zero, div_one]
    have hp : (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [hp]
    push_cast
    ring
  · refine ⟨0, ?_⟩
    have hcast : e = -(((-e).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (show 0 ≤ -e by omega), neg_neg]
    have hp : (2 : ℝ) ^ e = ((2 : ℝ) ^ (-e).toNat)⁻¹ := by
      conv_lhs => rw [hcast, zpow_neg, zpow_natCast]
    rw [hp, Int.cast_zero, add_zero, div_eq_mul_inv]
    ring

private theorem crossing_scaled (k : ℕ) :
    (2 : ℝ) ^ k / 2 ^ (2 * k) = 1 / 2 ^ k := by
  rw [two_mul, pow_add]
  field_simp

private theorem inverse_cast_sub (a : ℤ) (k b : ℕ) :
    (2 : ℝ) ^ (a + (b : ℤ) - (k : ℤ)) = (2 : ℝ) ^ a * 2 ^ b / 2 ^ k := by
  rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]

/-- Fixed-width integer-to-sign recoding, with exactly `(C*w+1)^4` slots per
term (including possibly zero layers). The result is divided by `2^(A*w)`;
nonnegative dyadic exponents after rescaling contribute integer residues. -/
theorem approxBy_of_oaiApprox {w r A C : ℕ} (H : OaiApprox w r A C) :
    ApproxBy w (r * (C * w + 1) ^ 4) (1 / 2 ^ (A * w)) (1 / 2 ^ (2 * A * w)) := by
  obtain ⟨t, ht, h⟩ := H
  let K := Fin r × Layers (C * w + 1)
  have hcard : Fintype.card K = r * (C * w + 1) ^ 4 := by
    simp only [K, Layers, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : K ≃ Fin (r * (C * w + 1) ^ 4) := (Fintype.equivFin K).trans (finCongr hcard)
  let f : K → CycleContraction w := fun k => layer (t k.1) k.2
  let q : K → ℤ := fun k => (t k.1).e + (layerDegree k.2 : ℤ) - (A * w : ℕ)
  let g : K → CycleContraction w := fun k => withDenom (f k) (-(q k)).toNat
  choose b hb using fun k x => recode_dyadic (f k) rfl (q k) x
  choose z hz using h
  refine ⟨fun i => g (e.symm i), fun x => z x + ∑ k, b k x, fun x => ?_⟩
  change |_ - (∑ i, (g (e.symm i)).eval x) - _| ≤ _
  rw [e.symm.sum_comp (fun k => (g k).eval x)]
  have hsum : (∑ i, (2 : ℝ) ^ (t i).e * (t i).contract x) / 2 ^ (A * w) =
      (∑ k : K, (g k).eval x) + ∑ k : K, (b k x : ℝ) := by
    simp_rw [layer_contract (t _) (ht _), Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← hb (i, k) x]
    rw [show q (i, k) = (t i).e + (layerDegree k : ℤ) - (A * w : ℕ) from rfl,
      inverse_cast_sub]
    ring
  have hid : (1 / (2 : ℝ) ^ (A * w)) * crossingTensor w x - ∑ k : K, (g k).eval x -
      ((z x + ∑ k : K, b k x : ℤ) : ℝ) =
      ((crossingTensor w x : ℝ) - ∑ i, (2 : ℝ) ^ (t i).e * (t i).contract x -
        2 ^ (A * w) * z x) / 2 ^ (A * w) := by
    push_cast
    rw [sub_div, sub_div, hsum]
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (A * w) by positivity)]
  -- The scaled error bound is the square of the original reciprocal.
  have hpow : (2 : ℝ) ^ (2 * A * w) = 2 ^ (A * w) * 2 ^ (A * w) := by
    rw [← pow_add]; congr 1; ring
  rw [hpow, ← div_div]
  exact div_le_div_of_nonneg_right (hz x) (by positivity)

private theorem sign_abs (s : SignType) : |(s : ℝ)| ≤ 1 := by cases s <;> norm_num

private theorem cycle_abs {w : ℕ} (t : CycleContraction w) (x : Fin 4 → Fin (2 ^ w)) :
    |(t.num x : ℝ)| ≤ (2 : ℝ) ^ (2 * w) := by
  unfold CycleContraction.num
  push_cast
  calc
    _ ≤ ∑ i : Fin (2 ^ t.p), ∑ j : Fin (2 ^ t.p), ∑ b : Fin (2 ^ (w - t.p)),
        ∑ a : Fin (2 ^ (w - t.p)), (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_mul, abs_mul]
      calc
        _ ≤ (1 : ℝ) * 1 * 1 * 1 := by gcongr <;> apply sign_abs
        _ = _ := by norm_num
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_one]
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := t.hp
      omega

private def toOai {w : ℕ} (t : CycleContraction w) (k : ℕ) (keep : Prop) [Decidable keep] :
    OaiCycleTerm w where
  u := t.p
  v := w - t.p
  width := by have := t.hp; omega
  table s x i a := if keep then (t.table s x i a : ℤ) else 0
  e := if keep then (k : ℤ) - t.h else 0

private theorem toOai_height {w k H : ℕ} (t : CycleContraction w)
    (hk : k ≤ H * w) : (toOai t k (t.h ≤ H * w)).Small H := by
  constructor
  · change |(if t.h ≤ H * w then (k : ℤ) - t.h else 0)| ≤ _
    split
    · rw [abs_le]; omega
    · simp only [abs_zero]; positivity
  · intro s x i a
    change |(if t.h ≤ H * w then (t.table s x i a : ℤ) else 0)| ≤ _
    have hone : (1 : ℤ) ≤ 2 ^ (H * w) := one_le_pow₀ (by norm_num)
    split
    · exact (show |(t.table s x i a : ℤ)| ≤ 1 by cases t.table s x i a <;> norm_num).trans hone
    · simp

private theorem toOai_eval {w k : ℕ} (t : CycleContraction w) (keep : Prop) [Decidable keep]
    (x : Fin 4 → Fin (2 ^ w)) :
    (2 : ℝ) ^ (toOai t k keep).e * (toOai t k keep).contract x =
      if keep then (2 : ℝ) ^ k * t.eval x else 0 := by
  by_cases hh : keep
  · simp only [toOai, hh, ite_true, contract_eq_cycle, cycle, CycleContraction.eval_eq_num,
      CycleContraction.num, zpow_sub₀ (show (2 : ℝ) ≠ 0 by norm_num), zpow_natCast]
    ring
  · simp [toOai, hh, OaiCycleTerm.contract]

/-- Fixed-width sign-to-integer recoding. Multiply by `2^((A+1)*w)` and
zero out the terms with `h > ((A+1)+A+4)*w`. The total loss is at most
`2^(-(A+1)*w)` when the term count is at most `2^w`. -/
theorem oaiApprox_of_approxBy {w J A : ℕ} (hw : 1 ≤ w) (hJ : J ≤ 2 ^ w)
    (H : ApproxBy w J (1 / 2 ^ ((A + 1) * w)) (1 / 2 ^ (2 * (A + 1) * w))) :
    OaiApprox w J A ((A + 1) + A + 4) := by
  obtain ⟨t, Z, hZ⟩ := H
  let k := (A + 1) * w
  let H₀ := (A + 1) + A + 4
  have hh₀ : k + 2 * w + (A + 2) * w = H₀ * w := by dsimp [k, H₀]; ring
  have hk : k ≤ H₀ * w := by omega
  refine ⟨fun i => toOai (t i) k ((t i).h ≤ H₀ * w), fun i => toOai_height (t i) hk,
    fun x => ⟨2 ^ w * Z x, ?_⟩⟩
  simp_rw [toOai_eval]
  let d : Fin J → ℝ := fun i => if (t i).h ≤ H₀ * w then 0 else (2 : ℝ) ^ k * (t i).eval x
  have hterm (i : Fin J) : |d i| ≤ 1 / (2 : ℝ) ^ ((A + 2) * w) := by
    by_cases hi : (t i).h ≤ H₀ * w
    · simp [d, hi]
    · rw [show d i = (2 : ℝ) ^ k * (t i).eval x by simp [d, hi],
        CycleContraction.eval_eq_num, abs_mul, abs_div,
        abs_of_pos (show (0 : ℝ) < 2 ^ k by positivity),
        abs_of_pos (show (0 : ℝ) < 2 ^ (t i).h by positivity), ← mul_div_assoc]
      calc
        _ ≤ (2 : ℝ) ^ k * 2 ^ (2 * w) / 2 ^ (t i).h := by gcongr; exact cycle_abs (t i) x
        _ ≤ (2 : ℝ) ^ k * 2 ^ (2 * w) / 2 ^ (H₀ * w) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (le_of_lt (lt_of_not_ge hi)))
        _ = _ := by rw [← hh₀, pow_add, pow_add (2 : ℝ) k]; field_simp
  have htail : |∑ i, d i| ≤ 1 / (2 : ℝ) ^ k := by
    calc
      _ ≤ ∑ i, |d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin J, 1 / (2 : ℝ) ^ ((A + 2) * w) := Finset.sum_le_sum fun i _ => hterm i
      _ ≤ (2 : ℝ) ^ w * (1 / 2 ^ ((A + 2) * w)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)
      _ = _ := by rw [show (A + 2) * w = w + k by dsimp [k]; ring, pow_add]; field_simp
  have herr : |(1 / (2 : ℝ) ^ k) * crossingTensor w x - ∑ i, (t i).eval x - Z x| ≤
      1 / 2 ^ (2 * k) := by simpa only [k, mul_assoc] using hZ x
  have hscaled : |(2 : ℝ) ^ k * ((1 / 2 ^ k) * crossingTensor w x -
      ∑ i, (t i).eval x - Z x)| ≤ 1 / 2 ^ k := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ k by positivity)]
    calc
      _ ≤ (2 : ℝ) ^ k * (1 / 2 ^ (2 * k)) := mul_le_mul_of_nonneg_left herr (by positivity)
      _ = _ := by rw [mul_one_div, crossing_scaled]
  have heq : (crossingTensor w x : ℝ) -
      (∑ i, if (t i).h ≤ H₀ * w then (2 : ℝ) ^ k * (t i).eval x else 0) -
        (2 : ℝ) ^ (A * w) * ((2 ^ w * Z x : ℤ) : ℝ) =
      (2 : ℝ) ^ k * ((1 / 2 ^ k) * crossingTensor w x - ∑ i, (t i).eval x - Z x) + ∑ i, d i := by
    have hsplit : (∑ i, if (t i).h ≤ H₀ * w then (2 : ℝ) ^ k * (t i).eval x else 0) +
        ∑ i, d i = (2 : ℝ) ^ k * ∑ i, (t i).eval x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : (t i).h ≤ H₀ * w <;> simp [d, hi]
    have hpow : (2 : ℝ) ^ k = 2 ^ (A * w) * 2 ^ w := by rw [← pow_add]; congr 1; dsimp [k]; ring
    have hone : (2 : ℝ) ^ k * (1 / 2 ^ k) = 1 := by field_simp
    push_cast
    rw [show (∑ i, if (t i).h ≤ H₀ * w then (2 : ℝ) ^ k * (t i).eval x else 0) =
      (2 : ℝ) ^ k * (∑ i, (t i).eval x) - ∑ i, d i by linarith only [hsplit]]
    calc
      _ = (2 : ℝ) ^ k * (1 / 2 ^ k) * crossingTensor w x -
          (2 : ℝ) ^ k * (∑ i, (t i).eval x) - (2 : ℝ) ^ k * Z x + ∑ i, d i := by
        rw [hone, hpow]; ring
      _ = _ := by ring
  rw [heq]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / (2 : ℝ) ^ k + 1 / 2 ^ k := add_le_add hscaled htail
    _ ≤ _ := by
      rw [← add_div, show k = A * w + w by dsimp [k]; ring, pow_add,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : (2 : ℝ) ≤ 2 ^ w := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hw
      have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 1 ≤ 2 ^ w by linarith)
        (show 0 ≤ (2 : ℝ) ^ (A * w) by positivity)
      nlinarith only [h]

private theorem polynomial_budget (C : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ w : ℕ in atTop, ((C * w + 1 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (α * (w : ℝ)) := by
  have hbase : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hlim' : Tendsto (fun w : ℕ => ((C : ℝ) + 1) ^ 4 *
      ((w : ℝ) ^ 4 / ((2 : ℝ) ^ α) ^ w)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 4 hbase).const_mul (((C : ℝ) + 1) ^ 4)
  filter_upwards [hlim'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with w hw hw1
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, ← mul_pow] at hw
  have hcast : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hmul : ((C * w + 1 : ℕ) : ℝ) ≤ ((C : ℝ) + 1) * w := by push_cast; linarith
  rw [mul_comm α, Real.rpow_natCast_mul (by norm_num)]
  have hrew : ((2 : ℝ) ^ w) ^ α = ((2 : ℝ) ^ α) ^ w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  rw [hrew]
  exact (pow_le_pow_left₀ (by positivity) hmul _).trans hw.le

private theorem floor_budget (D : ℕ) (hD : 0 < D) {w : ℕ} (hw : D ≤ w) :
    (1 / (2 * (D : ℝ))) * w ≤ (w / D : ℕ) := by
  have hmod := Nat.mod_lt w hD
  have hdec := Nat.div_add_mod w D
  have hq : 1 ≤ w / D := (Nat.le_div_iff_mul_le hD).mpr (by simpa using hw)
  have hprod : D ≤ D * (w / D) := Nat.le_mul_of_pos_right D hq
  have hwide : w ≤ 2 * (D * (w / D)) := by omega
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  have hb : (w : ℝ) ≤ 2 * ((D : ℝ) * ((w / D : ℕ) : ℝ)) := by exact_mod_cast hwide
  linarith

private theorem rule_refutes_lower (rule : OaiCrossingRule) : ¬ CrossingLowerBound := by
  rintro ⟨δ, A, hδ, hard⟩
  obtain ⟨D, hD⟩ := exists_nat_gt (2 / δ)
  have hDpos : (0 : ℝ) < D := (by positivity : 0 < 2 / δ).trans hD
  have hDnat : 0 < D := by exact_mod_cast hDpos
  have hδD : (D : ℝ)⁻¹ ≤ δ / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hDpos (by norm_num)]
    have hh := (div_lt_iff₀ hδ).mp hD
    linarith
  obtain ⟨C, hRule⟩ := rule A D hDnat
  obtain ⟨w, hw, ⟨r, hr, hApprox⟩, hp⟩ :=
    ((hard.and_eventually (hRule.and (polynomial_budget C (by positivity : 0 < δ / 2)))).exists)
  apply hw _ _ (approxBy_of_oaiApprox hApprox)
  have hcount : (r : ℝ) ≤ (2 : ℝ) ^ (δ / 2 * w) := by
    calc
      _ ≤ (2 : ℝ) ^ (w / D : ℕ) := by exact_mod_cast hr
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        calc
          _ ≤ (w : ℝ) / D := Nat.cast_div_le
          _ = (D : ℝ)⁻¹ * w := by rw [div_eq_mul_inv, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_right hδD (by positivity)
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ (δ / 2 * w) * (2 : ℝ) ^ (δ / 2 * w) := by
      exact mul_le_mul hcount (by simpa using hp) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

private theorem rule_of_not_lower (H : ¬ CrossingLowerBound) : OaiCrossingRule := by
  intro A D hD
  let δ : ℝ := 1 / (2 * (D : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : ∀ᶠ w : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ (2 : ℝ) ^ (δ * w) ∧
      ApproxBy w J (1 / 2 ^ ((A + 1) * w)) (1 / 2 ^ (2 * (A + 1) * w)) := by
    have hn : ¬ ∃ᶠ w : ℕ in atTop, ∀ J : ℕ, (J : ℝ) ≤ (2 : ℝ) ^ (δ * w) →
        ¬ ApproxBy w J (1 / 2 ^ ((A + 1) * w)) (1 / 2 ^ (2 * (A + 1) * w)) :=
      fun hh => H ⟨δ, A + 1, hδ, hh⟩
    simpa only [not_forall, not_imp, not_not, exists_prop] using not_frequently.mp hn
  refine ⟨(A + 1) + A + 4, ?_⟩
  filter_upwards [he, eventually_ge_atTop D] with w hw hwD
  obtain ⟨J, hJ, hApprox⟩ := hw
  have ht : J ≤ 2 ^ (w / D) := by
    have hl : (J : ℝ) ≤ (2 : ℝ) ^ (w / D : ℕ) := by
      rw [← Real.rpow_natCast]
      exact hJ.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (floor_budget D hD hwD))
    exact_mod_cast hl
  exact ⟨J, ht, oaiApprox_of_approxBy (hD.trans_le hwD)
    (ht.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))) hApprox⟩

/-- Eventual feasibility for **every** precision and positive term exponent
is the negation of a frequent lower bound for **some** precision and exponent. -/
theorem oaiCrossingRule_iff_not_crossingLowerBound : OaiCrossingRule ↔ ¬ CrossingLowerBound :=
  ⟨rule_refutes_lower, rule_of_not_lower⟩

/-- Alpöge's frequent obstruction refutes the OpenAI rule. -/
theorem oaiNoCrossing_of_crossingLowerBound (h : CrossingLowerBound) : OaiNoCrossing :=
  fun rule => rule_refutes_lower rule h

/-- Failure of OpenAI's eventual rule forces a frequent obstruction in the
sign-table normalization. This direction uses classical quantifier negation. -/
theorem crossingLowerBound_of_oaiNoCrossing (h : OaiNoCrossing) : CrossingLowerBound :=
  by_contra fun hl => h (rule_of_not_lower hl)

/-- The exact Stage-1 interface equivalence. -/
theorem crossingLowerBound_iff_oaiNoCrossing : CrossingLowerBound ↔ OaiNoCrossing :=
  ⟨oaiNoCrossing_of_crossingLowerBound, crossingLowerBound_of_oaiNoCrossing⟩

end Shtukas.Option4
