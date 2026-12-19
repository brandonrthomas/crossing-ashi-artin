module

public import Shtukas.Stage3aMinimalArtinHost
public import Shtukas.Stage2HeightBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Common-address layer folding. The two *sets* here are the two active
layers after transport. Use the smaller as `s`. This is a degree calculation
for a specific matrix, not an estimate for arbitrary exterior presentations. -/

noncomputable section
open scoped BigOperators Matrix ENNReal
open Shtukas.Stage2 Shtukas.TrackB
open Shtukas.AlpogeCore.Stage2 (Plane)
open Shtukas.Stage3a
open Shtukas.FrontB Shtukas.FrontB.Phase4 Shtukas.SevenField

namespace Shtukas.Stage3c

section Layers
variable {X : Type} [DecidableEq X]

theorem sameAddress {G : Type*} [Group G] (c a b : G) (k j : ℕ) :
    c⁻¹ ^ (k+j) * b = c⁻¹ ^ k * a ↔ b = c ^ j * a := by
  rw [pow_add, mul_assoc, mul_right_inj, inv_pow, inv_mul_eq_iff_eq_mul]

/-- Counting pairs of levels at one address gives a product, not a minimum. -/
theorem layerProduct (s : Finset X) (a b : X → ℕ) (m n : ℕ)
    (ha : ∀ x ∈ s, a x ≤ m) (hb : ∀ x ∈ s, b x ≤ n) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      ((s.filter fun x => i < a x) ∩ (s.filter fun x => j < b x)).card) =
    ∑ x ∈ s, a x * b x := by
  have h (i j : ℕ) : ((s.filter fun x => i < a x) ∩ (s.filter fun x => j < b x)).card =
      ∑ x ∈ s, (if i < a x then 1 else 0 : ℕ) * (if j < b x then 1 else 0) := by
    rw [show (s.filter fun x => i < a x) ∩ (s.filter fun x => j < b x) =
          s.filter (fun x => i < a x ∧ j < b x) by ext; simp; tauto]
    simp only [ite_mul, one_mul, zero_mul, ← ite_and, Finset.sum_boole, Nat.cast_id]
  simp_rw [h]
  have count (d r : ℕ) (hd : d ≤ r) : (∑ i ∈ Finset.range r, if i < d then 1 else 0 : ℕ) = d := by
    rw [Finset.sum_boole, show (Finset.range r).filter (· < d) = Finset.range d by
      ext; simp; omega, Finset.card_range, Nat.cast_id]
  simp_rw [Finset.sum_comm (s := Finset.range n) (t := s)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [← Finset.mul_sum, count _ _ (hb x hx), ← Finset.sum_mul, count _ _ (ha x hx)]

/-- Coordinate subspace projector, over the integers before reduction. -/
def mask (s : Finset X) : Matrix X X ℤ := Matrix.diagonal fun x => if x ∈ s then 1 else 0

variable [Fintype X]

theorem mask_mul (s t : Finset X) : mask s * mask t = mask (s ∩ t) := by
  unfold mask
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : i ∈ s <;> simp [h]

/-- On the smaller active space: 2I + (p-2) times the compressed
projector. Outside: identity. In particular misses are not priced at p. -/
def block (p : ℕ) (s t : Finset X) : Matrix X X ℤ :=
  1 + mask s + ((p : ℤ) - 2) • (mask s * mask t)

omit [Fintype X] in
def turn (p : ℕ) (s t : Finset X) (x : X) : ℤ :=
  (if x ∈ s ∩ t then (p : ℤ) else 1) * (if x ∈ s \ t then 2 else 1)

theorem block_diagonal (p : ℕ) (s t : Finset X) :
    block p s t = Matrix.diagonal (turn p s t) := by
  rw [block, mask_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;>
      simp [mask, turn, hi, hj]
  · simp [mask, h]

theorem block_det (p : ℕ) (s t : Finset X) :
    (block p s t).det = (p : ℤ) ^ (s ∩ t).card * 2 ^ (s \ t).card := by
  rw [block_diagonal, Matrix.det_diagonal]
  simp only [turn, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Kernel on reduction, with no restriction on coordinates in the meet. -/
theorem block_kernel {p : ℕ} [Fact p.Prime] (hp : (2 : ZMod p) ≠ 0)
    (s t : Finset X) (v : X → ZMod p) :
    ((block p s t).map (Int.cast : ℤ → ZMod p)) *ᵥ v = 0 ↔ ∀ i ∉ s ∩ t, v i = 0 := by
  have H : (block p s t).map (Int.cast : ℤ → ZMod p) =
      Matrix.diagonal fun x => (turn p s t x : ZMod p) := by
    rw [block_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [H, funext_iff]
  apply forall_congr'
  intro i
  by_cases h : i ∈ s ∩ t <;> by_cases g : i ∈ s \ t <;>
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, turn, h, g] <;> simp [hp]

end Layers

/- The following rational calibration is adapted from `Stage3bFiniteWindowS3Prototype`'s
JointNeutralRead, not imported from that experiment. -/
section Rational
open NumberField IsDedekindDomain
/-- Scalar output of a contraction, retaining the same Stage-2 type and layout. -/
@[reducible] def contracted (n : ℤ) (hn : n ≠ 0) : IntegralTensor ℚ where
  Index := Unit
  layout := Layout.unit Plane
  coeff := fun _ => (n : ℚ)
  nonzero := Function.ne_iff.mpr ⟨(), by change (n : ℚ) ≠ 0; exact_mod_cast hn⟩
  integral _ := isIntegral_intCast (R := ℤ) (B := ℚ) n

theorem contracted_cold {A : Type} [Field A] (H : OaiColdPrice A) (i : ℚ →+* A)
    (n : ℤ) (hn : n ≠ 0) : coldRead H i (contracted n hn) = 0 := by
  have hi : i (n : ℚ) ≠ 0 := (map_ne_zero i).mpr (by exact_mod_cast hn)
  change (H.val (Layout.unit Plane) (fun _ => i (n : ℚ))).unbotD 0 = 0
  rw [H.val_const, trivAV]
  classical
  rw [AbsoluteValue.trivial_apply hi]
  simp [logBot]

theorem contracted_warm {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} {v : OaiFinPlace ℚ} (P : OaiSample H i t v) (n : ℤ) (hn : n ≠ 0) :
    P.price.real (contracted n hn).layout (i ∘ (contracted n hn).coeff) =
      t * Real.log (finAbv v (n : ℚ)) := by
  have hp := finAbv_pos v (x := (n : ℚ)) (by exact_mod_cast hn)
  change (P.price.val (Layout.unit Plane) (fun _ => i (n : ℚ))).unbotD 0 = _
  rw [P.price.val_const, P.av_map, logBot, ite_eq_right (Real.rpow_pos_of_pos hp _).ne',
    WithBot.unbotD_coe, Real.log_rpow hp]

theorem contracted_archEu (v : NumberField.InfinitePlace ℚ) (n : ℤ) (hn : n ≠ 0) :
    archEu v (contracted n hn).coeff = v (n : ℚ) := by
  change (√(∑ᶠ _ : Unit, v (n : ℚ) ^ 2)) = _
  rw [finsum_eq_sum_of_fintype]
  simp

def colength (p : ℕ) (n : ℤ) : ℕ := multiplicity p n.natAbs

theorem colength_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    colength p (a * b) = colength p a + colength p b := by
  unfold colength
  rw [Int.natAbs_mul]
  exact Nat.multiplicity_mul (p := p) (Int.natAbs_eq_zero.not.mpr ha) (Int.natAbs_eq_zero.not.mpr hb)

theorem colength_pow {p : ℕ} [Fact p.Prime] (n : ℤ) (r : ℕ) :
    colength p (n ^ r) = r * colength p n := by
  rw [colength, colength, Int.natAbs_pow]
  exact Nat.multiplicity_pow (p := p) _ _

theorem colength_prime_pow {p : ℕ} [hp : Fact p.Prime] (r : ℕ) :
    colength p ((p : ℤ) ^ r) = r := by
  rw [colength_pow]
  simp [colength, Nat.multiplicity_self hp.out.one_lt]
theorem contracted_arch (n : ℤ) (hn : n ≠ 0) :
    arch (contracted n hn).coeff = Real.log |(n : ℝ)| := by
  classical
  have hval (v : NumberField.InfinitePlace ℚ) : v (n : ℚ) = |(n : ℝ)| := by
    rw [← NumberField.InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
  have hwt : (∑ v : NumberField.InfinitePlace ℚ, infWeight v) = 1 := by
    unfold infWeight
    rw [← Finset.sum_div, ← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
    simp
  simp only [arch, fun v => contracted_archEu v n hn, hval, ← Finset.sum_mul, hwt, one_mul]
theorem weighted_prime_log (v : OaiFinPlace ℚ) (n : ℕ) :
    finWeight v * (-Real.log (finAbv v ((rationalPrime v).val ^ n : ℚ))) =
      (n : ℝ) * Real.log (rationalPrime v).val := by
  classical
  let p := (rationalPrime v).val
  have hp : p.Prime := (rationalPrime v).prop
  let E := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hspan : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    have hb := congrArg (Ideal.map (E.symm : ℤ →+* 𝓞 ℚ)) (Rat.HeightOneSpectrum.span_natGenerator v).symm
    have heq : (E.symm : ℤ →+* 𝓞 ℚ).comp (E : 𝓞 ℚ →+* ℤ) = RingHom.id _ := by ext x; simp
    change Ideal.map (E.symm : ℤ →+* 𝓞 ℚ) (Ideal.map (E : 𝓞 ℚ →+* ℤ) v.asIdeal) = _ at hb
    rw [Ideal.map_map, heq, Ideal.map_id, Ideal.map_span, Set.image_singleton] at hb
    exact hb.trans (congrArg (fun x : 𝓞 ℚ => Ideal.span {x}) (map_natCast E.symm p))
  have habs : Ideal.absNorm v.asIdeal = p := by
    rw [hspan, Ideal.absNorm_span_singleton, show (p : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (p : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one]
    simp
  let av := (FinitePlace.equivHeightOneSpectrum.symm v).val
  have hval : av (p : ℚ) = (p : ℝ)⁻¹ := by
    change (FinitePlace.equivHeightOneSpectrum.symm v) (p : ℚ) = _
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def]
    rw [show (p : ℚ) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) by simp,
      HeightOneSpectrum.valuation_of_algebraMap,
      v.intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) hspan,
      WithZeroMulInt.toNNReal_neg_apply _ (by simp), WithZero.log_exp]
    norm_cast
    simp [habs]
  have ha : 0 < av (p : ℚ) := av.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hd' : 0 < finDegree v := Nat.mul_pos (Ideal.ramificationIdx_pos ℤ v.asIdeal) (Ideal.inertiaDeg_pos (R := ℤ) v.asIdeal)
  have hd : (finDegree v : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
  change finWeight v * (-Real.log (finAbv v ((p : ℚ)^n))) = _
  unfold finWeight finAbv
  rw [Module.finrank_self, Nat.cast_one, div_one]
  change (finDegree v : ℝ) * -Real.log (av ((p : ℚ)^n) ^ (finDegree v : ℝ)⁻¹) = _
  rw [map_pow, Real.log_rpow (pow_pos ha _), Real.log_pow, hval, Real.log_inv]
  field_simp
  rfl

theorem rational_unit_abv (v : OaiFinPlace ℚ) (u : ℕ) (hu : ¬ (rationalPrime v).val ∣ u) :
    finAbv v (u : ℚ) = 1 := by
  have hnot : (u : 𝓞 ℚ) ∉ v.asIdeal := by
    intro h
    apply hu
    apply (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr
    let E := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have hx := Ideal.mem_map_of_mem (E : 𝓞 ℚ →+* ℤ) h
    change (u : ℤ) ∈ Ideal.map (E : 𝓞 ℚ →+* ℤ) v.asIdeal
    rwa [map_natCast] at hx
  unfold finAbv
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def]
  rw [show (u : ℚ) = algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) by simp,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot,
    map_one, NNReal.coe_one, Real.one_rpow]

theorem weighted_colength_log (v : OaiFinPlace ℚ) (n : ℕ) (hn : n ≠ 0) :
    finWeight v * (-Real.log (finAbv v (n : ℚ))) =
      (colength (rationalPrime v).val (n : ℤ) : ℝ) * Real.log (rationalPrime v).val := by
  let p := (rationalPrime v).val
  let hp : Fact p.Prime := ⟨(rationalPrime v).prop⟩
  let m := multiplicity p n
  have hd : p^m ∣ n := (Nat.pow_dvd_iff_le_multiplicity (p := p) hp.out.ne_one hn).mpr le_rfl
  obtain ⟨u, he⟩ := hd
  have hu : ¬ p ∣ u := by
    rintro ⟨a, ha⟩
    have hh : p^(m+1) ∣ n := ⟨a, by rw [he, ha, pow_succ, mul_assoc]⟩
    have h := (Nat.pow_dvd_iff_le_multiplicity (p := p) hp.out.ne_one hn).mp hh
    change m+1 ≤ m at h
    omega
  have hcast : (n : ℚ) = (p : ℚ)^m * (u : ℚ) := by exact_mod_cast he
  have hv : (FinitePlace.equivHeightOneSpectrum.symm v) (u : ℚ) ^ (finDegree v : ℝ)⁻¹ = 1 :=
    rational_unit_abv v u hu
  have hab : finAbv v (n : ℚ) = finAbv v ((p : ℚ)^m) := by
    rw [hcast]
    unfold finAbv
    rw [map_mul, Real.mul_rpow (by positivity) (by positivity), hv, mul_one]
  rw [hab, weighted_prime_log]
  rfl

theorem weighted_contracted_loss {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} {v : OaiFinPlace ℚ} (P : OaiSample H i t v) (n : ℕ) (hn : n ≠ 0) :
    finWeight v * (coldRead H i (contracted n (by exact_mod_cast hn)) -
      P.price.real (Layout.unit Plane) (fun _ : Unit => i (n : ℚ))) =
      t * (colength (rationalPrime v).val (n : ℤ) : ℝ) * Real.log (rationalPrime v).val := by
  rw [contracted_cold, show (P.price.real (Layout.unit Plane) (fun _ : Unit => i (n : ℚ))) =
      t * Real.log (finAbv v (n : ℚ)) from by
    simpa only [Function.comp_def, Int.cast_natCast] using contracted_warm P (n : ℤ) (by exact_mod_cast hn)]
  have h := congrArg (t * ·) (weighted_colength_log v n hn)
  linarith only [show t * (finWeight v * -Real.log (finAbv v (n : ℚ))) =
    finWeight v * (0 - t * Real.log (finAbv v (n : ℚ))) by ring,
    show t * ((colength (rationalPrime v).val (n : ℤ) : ℝ) * Real.log (rationalPrime v).val) =
      t * (colength (rationalPrime v).val (n : ℤ) : ℝ) * Real.log (rationalPrime v).val by ring, h]

end Rational

section Batches
variable {X : Type} [DecidableEq X]

/-- One layer, after interchanging the two sets if needed. -/
structure Layer (X : Type) where
  p : ℕ
  prime : p.Prime
  odd : 2 < p
  s : Finset X
  t : Finset X
  small : s.card ≤ t.card

namespace Layer
variable (L : Layer X)

def hits := (L.s ∩ L.t).card
def slack := (L.s \ L.t).card
def size := min L.s.card L.t.card
def value : ℕ := L.p ^ L.hits * 2 ^ L.slack

theorem pos : 0 < L.value := Nat.mul_pos (pow_pos L.prime.pos _) (by positivity)

theorem dimension : L.hits + L.slack = L.size := by
  rw [size, min_eq_left L.small, hits, slack, add_comm, Finset.card_sdiff_add_card_inter]

theorem realization [Fintype X] : (block L.p L.s L.t).det = L.value := by
  rw [block_det]; simp [value, hits, slack]

theorem local_loss {q : ℕ} [hq : Fact q.Prime] (h2 : 2 < q) :
    colength q L.value = if q = L.p then L.hits else 0 := by
  have hp := L.prime.pos
  have h : colength q 2 = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    exact Nat.not_dvd_of_pos_of_lt (by decide) h2
  rw [value, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    colength_mul (by positivity) (by positivity), colength_pow 2, h, mul_zero, add_zero]
  split_ifs with he
  · rw [he.symm, colength_prime_pow]
  have hz : colength q (L.p : ℤ) = 0 := by
    simp only [colength, Int.natAbs_natCast]
    exact multiplicity_eq_zero_of_not_dvd (fun hd => he ((Nat.prime_dvd_prime_iff_eq hq.out L.prime).mp hd))
  rw [colength_pow, hz, mul_zero]

def charge : ℝ := Real.log L.value

theorem exact_charge : L.charge = L.hits * Real.log L.p + L.slack * Real.log 2 := by
  have hp := L.prime.pos
  unfold charge value
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

theorem bounds : L.hits * Real.log L.p ≤ L.charge ∧ L.charge ≤ L.size * Real.log L.p := by
  have hp : (2 : ℝ) ≤ L.p := by exact_mod_cast L.odd.le
  rw [exact_charge, ← dimension, Nat.cast_add, add_mul]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp) (by positivity)) _

end Layer

variable [Fintype X] {n : ℕ} (l : Fin n → Layer X)

/-- One matrix, same column set throughout, no direct sum over primes. -/
def composed : Matrix X X ℤ := Matrix.diagonal fun x => ∏ i, turn (l i).p (l i).s (l i).t x

def total : ℕ := ∏ i, (l i).value

omit [Fintype X] in
theorem total_pos : 0 < total l := Finset.prod_pos fun i _ => (l i).pos

theorem composed_det : (composed l).det = (total l : ℤ) := by
  rw [composed, Matrix.det_diagonal, Finset.prod_comm, total, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← (l i).realization, block_diagonal, Matrix.det_diagonal]

def placed : IntegralTensor ℚ := contracted (total l) (by exact_mod_cast (total_pos l).ne')

omit [Fintype X] in
theorem placed_price : arch (placed l).coeff = ∑ i, (l i).charge := by
  rw [placed, contracted_arch, Int.cast_natCast, abs_of_nonneg (by positivity), total,
    Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (l i).pos.ne')]
  rfl

omit [Fintype X] in
theorem total_local {q : ℕ} [Fact q.Prime] (hq : 2 < q) : colength q (total l) =
    ∑ i, if q = (l i).p then (l i).hits else 0 := by
  rw [total, Nat.cast_prod]
  suffices H : ∀ s : Finset (Fin n), colength q (∏ i ∈ s, ((l i).value : ℤ)) =
      ∑ i ∈ s, if q = (l i).p then (l i).hits else 0 from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, colength, Int.natAbs_one]
    exact multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, colength_mul
      (Int.natCast_ne_zero.mpr (l a).pos.ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => Int.natCast_ne_zero.mpr (l i).pos.ne'),
      ih, (l a).local_loss hq]

omit [Fintype X] in
theorem placed_read {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} {v : OaiFinPlace ℚ} (P : OaiSample H i t v) (hv : 2 < (rationalPrime v).val) :
    finWeight v * (coldRead H i (placed l) - P.price.real (placed l).layout (i ∘ (placed l).coeff)) =
      t * (↑(∑ a, if (rationalPrime v).val = (l a).p then (l a).hits else 0) : ℝ) *
        Real.log (rationalPrime v).val := by
  let : Fact (rationalPrime v).val.Prime := ⟨(rationalPrime v).prop⟩
  have h := weighted_contracted_loss P (total l) (total_pos l).ne'
  rw [total_local l hv] at h
  simpa only [placed, contracted, Function.comp_def, Int.cast_natCast] using h

end Batches

/- Incorporate the split column into the same placed scalar (copies may
be obtained by clearing a denominator). The split valuation adds even
if its rational prime was used already. -/
section Marker
variable {n m : ℕ} (l : Fin n → Layer (Fin m)) (Q r : ℕ) (hQ : Q.Prime)

include hQ in
theorem split_pos : 0 < total l * Q^r := mul_pos (total_pos l) (pow_pos hQ.pos _)

def splitTensor (h : Q.Prime) : IntegralTensor ℚ :=
  contracted ↑(total l * Q^r) (by exact_mod_cast (split_pos l Q r h).ne')

include hQ in
theorem split_price :
    arch (splitTensor l Q r hQ).coeff = arch (placed l).coeff + r * Real.log Q := by
  have hp := hQ.pos
  have ht := total_pos l
  rw [splitTensor, contracted_arch, placed, contracted_arch]
  push_cast
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]

include hQ in
theorem split_local (ho : 2 < Q) : colength Q ↑(total l * Q^r) =
    (∑ a, if Q = (l a).p then (l a).hits else 0) + r := by
  let : Fact Q.Prime := ⟨hQ⟩
  have hp := hQ.pos
  rw [Nat.cast_mul, Nat.cast_pow, colength_mul (by exact_mod_cast (total_pos l).ne') (by positivity),
    total_local l ho, colength_prime_pow]

include hQ in
theorem one_comparison {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    (pf : OaiProductFormulaAt H i) {t : ℝ} (ht : 0 < t) (s : Finset (OaiFinPlace ℚ)) :
    ∃ μ : FinAddMean (Samples H i t), let T := splitTensor l Q r hQ
      (∑ v ∈ s, finWeight v * (coldRead H i T - μ (warmRead ht v T))) ≤
        t * ((∑ a, (l a).charge) + r * Real.log Q) := by
  obtain ⟨μ, hμ⟩ := exists_oaiMean pf ht
  have h := hμ (splitTensor l Q r hQ) s
  rw [split_price, placed_price] at h
  exact ⟨μ, h⟩
end Marker

/-- Six-by-six (or N-by-N) versus a single full layer. Each unmatched
exterior factor in the former has a lower bound of `base` as well. -/
theorem uniform_cut {X : Type} [DecidableEq X] [Fintype X] (L : Layer X)
    (hs : L.s = Finset.univ) (ht : L.t = Finset.univ)
    (fee : X → X → ℝ) (hfee : ∀ i j, Real.log L.p ≤ fee i j) :
    L.charge = Fintype.card X * Real.log L.p ∧
    ((Fintype.card X : ℝ) - 1) * L.charge ≤ (∑ i, ∑ j, fee i j) - L.charge := by
  have h : L.charge = Fintype.card X * Real.log L.p := by
    simp [Layer.exact_charge, Layer.hits, Layer.slack, hs, ht]
  refine ⟨h, ?_⟩
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hfee i j
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  rw [h]
  linarith

/-- Exact leading-rate switch. The two inequalities on the single bill
are independent; recovery alone cannot upper bound it. -/
theorem rate_switch {u e δ n split old folded : ℝ} (hn : 0 ≤ n)
    (lo : u - e ≤ folded - split) (hi : folded - split ≤ u + δ)
    (full : n * (folded - split) ≤ old - split) :
    (n-1)*u - n*e ≤ old - (u+split) ∧ folded - (u+split) ≤ δ := by
  constructor
  · linarith only [full, mul_le_mul_of_nonneg_left lo hn]
  · linarith only [hi]

section Port
variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}
variable {K : ℕ} {κ tol : ℝ} {P : TwoSlotPacket G}

/-- A grouped comparison with the actual placed determinant as column cost. -/
def grouped {m n : ℕ} (l : Fin n → Layer (Fin m)) (S : CorrelationReads P sh K)
    (scale fee : ℝ) (hs : 0 ≤ scale)
    (matchBill : S.bill ≤ scale * (∑ i, (l i).hits * Real.log (l i).p) + fee)
    (residual : scale * arch (placed l).coeff - S.rate * weightedMass P.T (primeProfile P.F) +
      fee + S.error ≤ (κ + tol) * P.B ^ 2) : WindowComparison P sh K κ tol where
  reads := S
  budget := scale * arch (placed l).coeff
  transportError := fee
  adelic := by
    rw [placed_price]
    exact matchBill.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => (l i).bounds.1) hs) _)
  columns := by linarith only [residual]

/-- Start with the *uncentered* extension. Each layer is one repetition after
clearing denominators. Split copies incur exactly their own log price. -/
structure FoldWindow (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) (κ tol : ℝ) where
  width : ℕ
  count : ℕ
  rows : Fin count → Layer (Fin width)
  scale : ℝ
  nonneg : 0 ≤ scale
  filler : ℝ
  rate : ℝ
  splitRate : ℝ
  copies : ℕ
  splitPrime : ℕ
  prime : splitPrime.Prime
  packing : ℝ
  rounding : ℝ
  extension : P.correlation sh K + weightedMass P.T (primeProfile P.F) * filler / Fintype.card G ≤
    (∑ i, (scale * Real.log (rows i).p) * (rows i).hits) + packing
  mass_bound : (Fintype.card G : ℝ) * (rate - splitRate) ≤ filler + mass P.T (primeProfile P.F)
  marker_bound : splitRate * weightedMass P.T (primeProfile P.F) ≤
    scale * copies * Real.log splitPrime + rounding
  residual : scale * arch (placed rows).coeff + scale * copies * Real.log splitPrime -
    rate * weightedMass P.T (primeProfile P.F) + rounding + packing ≤ (κ + tol) * P.B ^ 2

def FoldWindow.pack (W : FoldWindow P sh K κ tol) :
    PackedReadComparison (Finset.univ : Finset (Fin W.count)) P sh K κ tol where
  weight i := W.scale * Real.log (W.rows i).p
  hit i := (W.rows i).hits
  signal i := (W.rows i).hits
  neutral _ := 0
  joint _ := 0
  mask _ := 0
  marker _ := 0
  localError _ := 0
  weight_nonneg i _ := mul_nonneg W.nonneg (Real.log_natCast_nonneg _)
  signal_read _ _ := le_rfl
  neutral_read _ _ := by simp
  joint_read _ _ := by simp
  filler := W.filler
  rate := W.rate
  splitRate := W.splitRate
  splitCharge := W.scale * W.copies * Real.log W.splitPrime
  splitError := W.rounding
  packingError := W.packing
  budget := W.scale * arch (placed W.rows).coeff + W.scale * W.copies * Real.log W.splitPrime
  transportError := 0
  extension := W.extension
  fill_mass := W.mass_bound
  split_read := W.marker_bound
  adelic := by
    simp only [add_zero, sub_zero, placed_price, Finset.mul_sum]
    refine add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
    rw [mul_assoc, mul_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_left (W.rows i).bounds.1 W.nonneg
  columns := by
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    linarith only [W.residual]

theorem FoldWindow.centered (W : FoldWindow P sh K κ tol) : P.centered sh K ≤ (κ + tol) * P.B ^ 2 :=
  W.pack.centered

def CofinalFolds (D : ClassLogDerivatives sh) (γ : ℝ) (ψ : G → ℂ) (κ : ℝ) : Prop :=
  ∃ (K : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ tol Bmin : ℝ, 0 < tol → ∃ P : TwoSlotPacket G,
    Bmin ≤ P.B ∧ profileEnergy P.T P.F ≤ A * P.u₀ ∧
    (∀ shift, 0 < shift → shift ≤ 1 / 4 →
      D.spectralEnergy P.T shift (P.F - packetProfile γ ψ P.u₀ P.T) ≤ ENNReal.ofReal (tol * P.B ^ 2)) ∧
    Nonempty (FoldWindow P sh K κ tol)

theorem CofinalFolds.host {D : ClassLogDerivatives sh} {γ : ℝ} {ψ : G → ℂ}
    (H : CofinalFolds D γ ψ κ) : MinimalCorrelationHost D γ ψ κ := by
  obtain ⟨k, A, hA, h⟩ := H
  refine ⟨k, A, hA, fun t b ht => ?_⟩
  obtain ⟨P, hB, hE, hZ, ⟨W⟩⟩ := h t b ht
  exact ⟨P, hB, hE, hZ, Or.inr ⟨W.count, ⟨W.pack⟩⟩⟩

variable {ι β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem artin_of_folds (A : ArtinInput G ι β sh) (m budget : ι → ℝ) (gap : ∀ i, budget i < m i / 4)
    (host : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (m i) φ ∧
        CofinalFolds A.D γ (sideband γ φ) (budget i))
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) : ArtinConclusion A.D Q :=
  artin_of_host A m budget gap (fun γ i hi => by
    obtain ⟨φ, ht, H⟩ := host γ i hi
    exact ⟨φ, ht, H.host⟩) Q hq ρ hρ hirr hnt

theorem artin_step_of_folds (A : ArtinInput G ι β sh) (dmax : ℕ) (hd : ∀ i, A.U.d i ≤ dmax)
    (gap : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (host : ∀ γ i, (A.U.pairing (A.D.theta γ) i).re ≤ -1 →
      ∃ φ : G → ℂ, UnitaryFourierData.IsTarget (A.D.theta γ) γ (Fintype.card G / (A.U.d i : ℝ) ^ 2) φ ∧
        CofinalFolds A.D γ (sideband γ φ) κ)
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) : ArtinConclusion A.D Q :=
  artin_step_of_host A dmax hd κ gap (fun γ i hi => by
    obtain ⟨φ, ht, H⟩ := host γ i hi
    exact ⟨φ, ht, H.host⟩) Q hq ρ hρ hirr hnt

end Port
end Shtukas.Stage3c
