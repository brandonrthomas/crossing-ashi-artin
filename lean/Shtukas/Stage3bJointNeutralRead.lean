module

public import Shtukas.Stage2WidthAndFlatAdapter
public import Shtukas.Stage2HeightBridge
public import Shtukas.TrackBScalarMean
public import Shtukas.TrackBUnifiedBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3b

open Shtukas.Stage2 Shtukas.TrackB NumberField IsDedekindDomain
open Shtukas.AlpogeCore.Stage2 (Plane)
open scoped BigOperators Matrix

noncomputable section

/-- A single site (all coordinates coincide), where an exterior contraction is local. -/
def oneSite (X : Type) (z : Plane) : Layout Plane X where
  rel t a b := t = z → a = b
  equivalence _ := ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h z rfl
  glue _ f := ⟨f z, fun _ e => by subst e; rfl⟩

theorem oneSite_unit_price {A X : Type} [Field A] [Finite X] {a : AbsoluteValue A ℝ}
    (P : OaiFlexPrice Plane a) (z : Plane) (T : X → A) (hint : ∀ x, a (T x) ≤ 1)
    {x : X} (hunit : a (T x) = 1) : P.real (oneSite X z) T = 0 := by
  classical
  have hp : (oneSite X z).Pure T := by
    refine ⟨{z}, 1, fun w u => if w = z then T u else 1, ?_, by simp⟩
    intro w u v h
    by_cases hw : w = z
    · simp [hw, h hw]
    · simp [hw]
  have hlo := P.entry_le_val (oneSite X z) T x
  rw [hunit] at hlo
  have hzero : P.val (oneSite X z) T = 0 :=
    le_antisymm (P.val_pure_le (oneSite X z) hp hint) (by simpa [logBot] using hlo)
  simp [OaiFlexPrice.real, hzero]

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

/-- Two integral columns; the alternating (exterior) contraction is their determinant.
The bottom-right unit makes the raw array blind at a single site. -/
def contactMatrix (p : ℕ) (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(p : ℤ), a - b; b - a, 1]

theorem contact_det (p : ℕ) (a b : ℤ) :
    (contactMatrix p a b).det = p + (a - b) ^ 2 := by
  rw [Matrix.det_fin_two]
  change (p : ℤ) * 1 - (a - b) * (b - a) = _
  ring

theorem contact_det_pos {p : ℕ} (hp : 0 < p) (a b : ℤ) :
    0 < (contactMatrix p a b).det := by
  rw [contact_det]
  positivity

theorem contact_det_reduction (p : ℕ) (a b : ℤ) :
    ((contactMatrix p a b).det : ZMod p) = (a - b : ℤ) ^ 2 := by
  rw [contact_det]
  push_cast
  simp

/-- The actual single-copy colength of a two-column panel. The unit pivot
leaves one scalar Smith factor, given by the alternating contraction. -/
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

theorem contact_colength {p : ℕ} [hp : Fact p.Prime] (a b : Fin p) :
    colength p (contactMatrix p (a.val : ℤ) (b.val : ℤ)).det = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp [contact_det, colength, Nat.multiplicity_self hp.out.one_lt]
  · rw [ite_eq_right h, colength]
    apply multiplicity_eq_zero_of_not_dvd
    intro hdiv
    have hd := (Int.natCast_dvd).mpr hdiv
    rw [contact_det] at hd
    have hs : (p : ℤ) ∣ ((a.val : ℤ) - b.val) ^ 2 := by
      simpa using dvd_sub hd (dvd_refl (p : ℤ))
    have hd' : p ∣ ((a.val : ℤ) - b.val).natAbs :=
      hp.out.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hs)
    have hab : ((a.val : ℤ) - b.val).natAbs < p := by
      have ha := a.isLt
      have hb := b.isLt
      omega
    have hz := Nat.eq_zero_of_dvd_of_lt hd' hab
    apply h
    apply Fin.ext
    have hh := Int.natAbs_eq_zero.mp hz
    omega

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

/-- Genuine ambient matrix tensor on the common site. -/
@[reducible] def placedContact (p : ℕ) (a b : ℤ) : IntegralTensor ℚ where
  Index := Fin 2 × Fin 2
  layout := oneSite _ 0
  coeff ij := ((contactMatrix p a b) ij.1 ij.2 : ℤ)
  nonzero := Function.ne_iff.mpr ⟨(1,1), by norm_num [contactMatrix]⟩
  integral ij := isIntegral_intCast (R := ℤ) (B := ℚ) ((contactMatrix p a b) ij.1 ij.2)

theorem placedContact_blind {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} (ht : 0 < t) {v : OaiFinPlace ℚ} (P : OaiSample H i t v)
    (p : ℕ) (a b : ℤ) :
    coldRead H i (placedContact p a b) = 0 ∧
      P.price.real (placedContact p a b).layout (i ∘ (placedContact p a b).coeff) = 0 := by
  constructor
  · apply oneSite_unit_price _ _ _ (fun _ => trivial_le_one _) (x := (1,1))
    simp [placedContact, contactMatrix]
  · refine oneSite_unit_price _ _ _ ?_ (x := (1,1)) ?_
    · intro j
      rw [Function.comp_apply, P.av_map]
      exact Real.rpow_le_one (by unfold finAbv; positivity) (finAbv_le_one v ((placedContact p a b).integral j)) ht.le
    · simp [placedContact, contactMatrix]

/-- The actual elementary-matrix factorization used to take this colength. -/
theorem contact_factorization (p : ℕ) (a b : ℤ) :
    contactMatrix p a b =
      (!![1,a-b;0,1] : Matrix (Fin 2) (Fin 2) ℤ) *
      (!![(p : ℤ)+(a-b)^2,0;0,1] * !![1,0;b-a,1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [contactMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The rectangular grid of layer pairs is implemented by actual repeated
blocks. No claim of optimality for this choice of presentation is made. -/
theorem batch_minor (p : ℕ) (a b : ℤ) (r s : ℕ) :
    (Matrix.blockDiagonal (fun _ : Fin r × Fin s => contactMatrix p a b)).det =
      (contactMatrix p a b).det ^ (r*s) := by
  simp [Matrix.det_blockDiagonal]

/-- Calibration at the rational place. Working over the rational base here is
legitimate: the placed minor is integral rational even though the residue
address that selects its columns is obtained over the larger field. -/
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

/-- The same scalar block, fed into the ASHI comparison, only tests the leaf
energies, not an upper bound on the centered whole-packet contacts. -/
theorem scalar_volume_cancels (C R leaf : ℝ) : (C ≤ R + (C - R + leaf)) ↔ 0 ≤ leaf := by
  constructor <;> intro h <;> linarith

/-- A prefix and an auxiliary marker use two separate diagonal flag directions.
The signal uses the prefix and a rectangular batch of *the same two-column probe*.
The joint reference keeps both flag directions but releases the delayed columns. -/
@[reducible] def signalMinor (p : ℕ) (a b : ℤ) (r s m : ℕ) : ℤ :=
  (p : ℤ) ^ m * (contactMatrix p a b).det ^ (r * s)

@[reducible] def neutralMinor (p h : ℕ) : ℤ := (p : ℤ) ^ h

@[reducible] def jointMinor (p m h : ℕ) : ℤ := (p : ℤ) ^ m * neutralMinor p h

theorem minor_substitution {p : ℕ} [hp : Fact p.Prime] (a b : Fin p) (r s m h : ℕ) :
    colength p (signalMinor p a.val b.val r s m) = m + (if a = b then r * s else 0) ∧
    colength p (neutralMinor p h) = h ∧ colength p (jointMinor p m h) = m + h := by
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hc := (contact_det_pos (p := p) hp.out.pos (a.val : ℤ) (b.val : ℤ)).ne'
  refine ⟨?_, colength_prime_pow h, ?_⟩
  · unfold signalMinor
    rw [colength_mul (pow_ne_zero _ h0) (pow_ne_zero _ hc), colength_prime_pow,
      colength_pow, contact_colength]
    split_ifs <;> simp
  · unfold jointMinor neutralMinor
    rw [colength_mul (pow_ne_zero _ h0) (pow_ne_zero _ h0), colength_prime_pow, colength_prime_pow]

theorem minor_signed {p : ℕ} [Fact p.Prime] (a b : Fin p) (r s m h : ℕ) :
    (colength p (signalMinor p a.val b.val r s m) : ℝ) +
      colength p (neutralMinor p h) - colength p (jointMinor p m h) =
      if a = b then (r : ℝ) * s else 0 := by
  obtain ⟨hs, hn, hj⟩ := minor_substitution a b r s m h
  rw [hs, hn, hj]
  split_ifs <;> push_cast <;> ring

/-- Alternating contraction of two rows of a Kronecker tensor. Both entries
of the kernel are in the same site, not independently chosen marginal taps. -/
theorem alternating_contraction {K : Type} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    (∑ ij : Fin 2 × Fin 2, tmul (A 0) (A 1) ij *
      (if ij = (0,1) then (1 : K) else if ij = (1,0) then -1 else 0)) = A.det := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, tmul, Matrix.det_fin_two, sub_eq_add_neg]

/-- Signed loss in one warm sample, for actual positive contracted integers. -/
def determinantLoss {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} {v : OaiFinPlace ℚ} (P : OaiSample H i t v) (z : ℤ) (hz : 0 < z) : ℝ :=
  finWeight v * (coldRead H i (contracted z hz.ne') -
    P.price.real (Layout.unit Plane) (fun _ : Unit => i (z : ℚ)))

theorem determinantLoss_eq {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} {v : OaiFinPlace ℚ} (P : OaiSample H i t v) (z : ℤ) (hz : 0 < z) :
    determinantLoss P z hz = t * (colength (rationalPrime v).val z : ℝ) * Real.log (rationalPrime v).val := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = z := ⟨z.natAbs, Int.natAbs_of_nonneg hz.le⟩
  have hn : n ≠ 0 := by exact_mod_cast hz.ne'
  simpa only [determinantLoss, Int.cast_natCast] using weighted_contracted_loss P n hn

theorem signed_determinantLoss {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    {t : ℝ} {v : OaiFinPlace ℚ} (P : OaiSample H i t v)
    {p : ℕ} [hp : Fact p.Prime] (hv : (rationalPrime v).val = p) (a b : Fin p) (r s m h : ℕ) :
    determinantLoss P (signalMinor p a.val b.val r s m)
      (mul_pos (pow_pos (Nat.cast_pos.mpr hp.out.pos) _) (pow_pos (contact_det_pos hp.out.pos _ _) _)) +
    determinantLoss P (neutralMinor p h) (pow_pos (Nat.cast_pos.mpr hp.out.pos) _) -
    determinantLoss P (jointMinor p m h)
      (mul_pos (pow_pos (Nat.cast_pos.mpr hp.out.pos) _) (pow_pos (Nat.cast_pos.mpr hp.out.pos) _))
      = t * Real.log p * (if a = b then (r : ℝ) * s else 0) := by
  simp only [determinantLoss_eq, hv]
  have hsig := congrArg (fun x : ℝ => t * Real.log p * x) (minor_signed a b r s m h)
  convert hsig using 1
  ring

/-- Exact matching of a *single* pushed power, before taking columns or ranks. -/
theorem residue_push {G R K : Type} [Group G] [Monoid K] (act : G → R → R)
    (red : R → K) (c : G) (p : ℕ)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (hunit : ∀ x, act 1 x = x)
    (hF : ∀ x, red (act c x) = red x ^ p) (k : ℕ) (x : R) :
    red (act (c⁻¹ ^ k) x) ^ (p ^ k) = red x := by
  have hiter : ∀ (j : ℕ) (y : R), red (act (c ^ j) y) = red y ^ (p ^ j) := by
    intro j
    induction j with
    | zero => simp [hunit]
    | succ j ih =>
      intro y
      rw [pow_succ', hmul, hF, ih, ← pow_mul, pow_succ]
  rw [← hiter, ← hmul, inv_pow, mul_inv_cancel, hunit]

/-- Index-free finite comparator. `collision` can include many panels and both delays. -/
structure CorrelationReads (ι : Type) where
  signal : ι → ℝ
  neutral : ι → ℝ
  joint : ι → ℝ
  mask : ι → ℝ
  marker : ι → ℝ
  collision : ι → ℝ
  err : ι → ℝ
  signal_ge : ∀ i, collision i + mask i ≤ signal i + err i
  neutral_ge : ∀ i, marker i ≤ neutral i + err i
  joint_le : ∀ i, joint i ≤ mask i + marker i + err i

namespace CorrelationReads

variable {ι : Type}

def net (P : CorrelationReads ι) (i : ι) : ℝ := P.signal i + P.neutral i - P.joint i

def bill (P : CorrelationReads ι) (s : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ s, w i * P.net i

theorem local_le (P : CorrelationReads ι) (i : ι) : P.collision i ≤ P.net i + 3 * P.err i := by
  unfold net
  linarith [P.signal_ge i, P.neutral_ge i, P.joint_le i]

theorem sum_le (P : CorrelationReads ι) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * P.collision i) ≤ P.bill s w + 3 * ∑ i ∈ s, w i * P.err i := by
  unfold bill
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => by
    simpa only [mul_add, mul_left_comm (w i) 3] using mul_le_mul_of_nonneg_left (P.local_le i) (hw i hi)

end CorrelationReads

/-- No fitted prices: the three reads are colengths of the indicated minors. -/
def panelReads {ι : Type} {p : ℕ} [Fact p.Prime] (a b : ι → Fin p) (r s m h : ι → ℕ) :
    CorrelationReads ι where
  signal i := colength p (signalMinor p (a i).val (b i).val (r i) (s i) (m i))
  neutral i := colength p (neutralMinor p (h i))
  joint i := colength p (jointMinor p (m i) (h i))
  mask i := m i
  marker i := h i
  collision i := if a i = b i then (r i : ℝ) * s i else 0
  err _ := 0
  signal_ge i := by
    have hh := (minor_substitution (a i) (b i) (r i) (s i) (m i) (h i)).1
    rw [hh, add_zero]
    split_ifs <;> push_cast <;> linarith
  neutral_ge i := by simp [colength_prime_pow, neutralMinor]
  joint_le i := by
    rw [(minor_substitution (a i) (b i) (r i) (s i) (m i) (h i)).2.2]
    push_cast
    simp

theorem panel_net {ι : Type} {p : ℕ} [Fact p.Prime] (a b : ι → Fin p) (r s m h : ι → ℕ) (i : ι) :
    (panelReads a b r s m h).net i = (panelReads a b r s m h).collision i :=
  minor_signed (a i) (b i) (r i) (s i) (m i) (h i)

/-- Common-sample separation. The promoted price system is kept verbatim;
its unary observer can apply an arbitrary statistic to any one marginal. -/
def bits (flip : Bool) (b : Bool) : ℕ := if b != flip then 2 else 0

def scalarView {T Ω : Type} (P : ScalarPriceSystem T Ω) (flip : Bool) :
    ScalarPriceSystem T Ω × ((ℕ → ℝ) → ℝ) :=
  (P, fun f => (f (bits flip false) + f (bits flip true)) / 2)

theorem scalarView_eq {T Ω : Type} (P : ScalarPriceSystem T Ω) : scalarView P false = scalarView P true := by
  refine Prod.ext (by rfl) ?_
  funext f
  simp [scalarView, bits, add_comm]

def bitRead (flip : Bool) : CorrelationReads Bool :=
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  panelReads (p := 7) (fun _ => 0) (fun _ => 0) (bits false) (bits flip) (fun _ => 1) (fun _ => 2)

def centeredBits (B : ℝ) (flip : Bool) : ℝ :=
  B ^ 2 * (((bitRead flip).net false + (bitRead flip).net true) / 2 - 1)

theorem centeredBits_values (B : ℝ) : centeredBits B false = B ^ 2 ∧ centeredBits B true = -B ^ 2 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he (f b : Bool) : (bitRead f).net b = (bits false b : ℝ) * bits f b := by
    unfold bitRead
    rw [panel_net]
    simp [panelReads]
  constructor <;> norm_num [centeredBits, he, bits]

/- Reusable finite version of ASHI's polarized quadratic accounting. -/
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def diagonalEnergy (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (q : V) : ℝ := W q q

def ashiEnergy (A K C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B R : V →ₗ[ℝ] ℝ) (e : ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => A x y + K x y + B x * R y / e - C x y)
    (by intros; simp only [map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [map_add]; ring)
    (by intros; simp only [map_smul, smul_eq_mul]; ring)

def leafCharge {ι : Type} (s : Finset ι) (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : ι → V) (c : ι → ℝ) : ℝ := ∑ i ∈ s, diagonalEnergy W (d i) / c i

/-- Even a single positive leaf is costly in the many equal-share design.
This does not assert positivity for an arbitrary quadratic energy. -/
theorem equal_share_floor {ι : Type} (s : Finset ι) (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : ι → V) {m : ℝ} (hm : 0 ≤ m) {i : ι} (hi : i ∈ s)
    (hpos : ∀ k ∈ s, 0 ≤ diagonalEnergy W (d k)) :
    m * diagonalEnergy W (d i) ≤ leafCharge s W d (fun _ => m⁻¹) := by
  simp only [leafCharge, div_inv_eq_mul, ← Finset.sum_mul]
  rw [mul_comm m]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hpos hi) hm

def dispersion {ι : Type} (s : Finset ι) (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : ι → V) (c : ι → ℝ) (q : V) : ℝ := leafCharge s W d c - diagonalEnergy W q

theorem dispersion_variance {ι : Type} (s : Finset ι) (W : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : ι → V) (c : ι → ℝ) (q : V) (hc : ∀ i ∈ s, c i ≠ 0)
    (hcs : ∑ i ∈ s, c i = 1) (hd : ∑ i ∈ s, d i = q) :
    dispersion s W d c q = ∑ i ∈ s, c i * diagonalEnergy W ((c i)⁻¹ • d i - q) := by
  have hterm i (hi : i ∈ s) :
      c i * diagonalEnergy W ((c i)⁻¹ • d i - q) =
        diagonalEnergy W (d i) / c i - W (d i) q - W q (d i) + c i * diagonalEnergy W q := by
    simp only [diagonalEnergy, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hc i hi]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  have hl : (∑ i ∈ s, W (d i) q) = W q q := by
    rw [← LinearMap.sum_apply, ← map_sum, hd]
  rw [hl, ← map_sum, hd, ← Finset.sum_mul, hcs]
  simp [dispersion, leafCharge, diagonalEnergy]

theorem ashi_volume_identity {ι : Type} (s : Finset ι) (A K C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B R : V →ₗ[ℝ] ℝ) (e : ℝ) (d : ι → V) (c : ι → ℝ) (q : V) :
    C q q - B q * R q / e + leafCharge s (ashiEnergy A K C B R e) d c =
      A q q + K q q + dispersion s (ashiEnergy A K C B R e) d c q := by
  unfold dispersion diagonalEnergy
  change _ = A q q + K q q + (_ - (A q q + K q q + B q * R q / e - C q q))
  ring

/-- Same coefficient-one filler balance as the packed read comparison.
`overhead` is external to the three probe prices and retains its sign. -/
structure PackedReadComparison {ι : Type} (P : CorrelationReads ι) (s : Finset ι)
    (w : ι → ℝ) (E C₁ C₂ Mminus Mzero fill rate splitRate D overhead : ℝ) where
  weight_nonneg : ∀ i ∈ s, 0 ≤ w i
  degree_pos : 0 < E
  mass_nonneg : 0 ≤ Mminus
  fill_balance : E * (rate - splitRate) ≤ fill + Mzero
  recoveryError : ℝ
  splitError : ℝ
  splitRead : ℝ
  recovery : C₁ + C₂ + Mminus * fill / E ≤ (∑ i ∈ s, w i * P.collision i) + recoveryError
  split_ge : splitRate * Mminus ≤ splitRead + splitError
  simultaneous : P.bill s w + splitRead ≤ D + overhead

/-- The upper slack really does contain the leaf/dispersion or other column fee. -/
theorem PackedReadComparison.centered {ι : Type} {P : CorrelationReads ι} {s : Finset ι}
    {w : ι → ℝ} {E C₁ C₂ Mminus Mzero fill rate splitRate D overhead : ℝ}
    (L : PackedReadComparison P s w E C₁ C₂ Mminus Mzero fill rate splitRate D overhead) :
    C₁ + C₂ - Mminus * Mzero / E ≤
      D - rate * Mminus + overhead + L.splitError + L.recoveryError + 3 * ∑ i ∈ s, w i * P.err i := by
  have hf := mul_le_mul_of_nonneg_left ((le_div_iff₀ L.degree_pos).mpr
    (by simpa only [mul_comm E] using L.fill_balance)) L.mass_nonneg
  have hF : (rate - splitRate) * Mminus ≤ Mminus * fill / E + Mminus * Mzero / E := by
    convert hf using 1 <;> ring
  linarith only [hF, L.recovery, L.split_ge, L.simultaneous, P.sum_le s w L.weight_nonneg]

/-- One-shot upper comparison on a genuine exterior product when weights are cleared
by a common denominator. This does not compare the signs via three separate PF tests. -/
theorem one_tensor_budget {A : Type} [Field A] {H : OaiColdPrice A} {i : ℚ →+* A}
    (pf : OaiProductFormulaAt H i) {t : ℝ} (ht : 0 < t) :
    ∃ m : FinAddMean (Samples H i t), ∀ (T : IntegralTensor ℚ) (s : Finset (OaiFinPlace ℚ)),
      (∑ v ∈ s, finWeight v * (coldRead H i T - m (warmRead ht v T))) ≤ t * arch T.coeff :=
  exists_oaiMean pf ht

end

end Shtukas.Stage3b
