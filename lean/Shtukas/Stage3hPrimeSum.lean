module

public import Shtukas.Stage3hBump

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Prime-power sums against the overlap, and their Laplace transforms

`primeSum β K a x = ∑_{p > K prime, j ≥ 1} log p · p^{-j/2} · a(p,j) · H_β(x - j log p)` and
the prime-power Dirichlet series `ppSeries K a s = ∑_{p > K, j ≥ 1} log p · a(p,j) · p^{-js}`.
For `Re z > 1/2` the positive-ray Laplace transform of the prime sum is
`W β z · ppSeries K a (1/2 + z)`; with `a = 1` and `K = 0` the series is `-ζ'/ζ`.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Stage3e (W window ray Lap damp)

/-- The delay `j log p` of the prime power `p ^ j`. -/
def delay (pj : ℕ × ℕ) : ℝ := (pj.2 : ℝ) * Real.log pj.1

/-- The real prime-power sum against the delayed overlap. -/
def primeSum (β : ℝ) (K : ℕ) (a : ℕ → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' pj : ℕ × ℕ, if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then
    Real.log pj.1 * Real.exp (-(delay pj / 2)) * a pj.1 pj.2 * overlap β (x - delay pj) else 0

/-- The prime-power Dirichlet series with coefficients `a`. -/
def ppSeries (K : ℕ) (a : ℕ → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' pj : ℕ × ℕ, if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then
    (Real.log pj.1 : ℂ) * a pj.1 pj.2 * Complex.exp (-(delay pj : ℂ) * s) else 0

section Delay

theorem log_two_gt : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

theorem delay_ge {pj : ℕ × ℕ} (hp : pj.1.Prime) (hj : 1 ≤ pj.2) : Real.log 2 ≤ delay pj := by
  unfold delay
  have h1 : Real.log 2 ≤ Real.log pj.1 :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have h2 : (1 : ℝ) ≤ pj.2 := by exact_mod_cast hj
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

theorem delay_nonneg (pj : ℕ × ℕ) : 0 ≤ delay pj := by
  unfold delay
  rcases Nat.eq_zero_or_pos pj.1 with h | h
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast h))

theorem log_nonneg_nat (n : ℕ) : 0 ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

/-- `p ^ {j/2}` in the shell interface is `exp (j log p / 2)`. -/
theorem log_div_rpow_half {p : ℕ} (hp : 0 < p) (j : ℕ) :
    Real.log p / (p : ℝ) ^ ((j : ℝ) / 2) = Real.log p * Real.exp (-(delay (p, j) / 2)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp), div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  unfold delay; ring

end Delay

/-! ### Summability through the von Mangoldt function -/

section Summable

open ArithmeticFunction

/-- The set of prime powers `p ^ j` with `j ≥ 1`, as index pairs. -/
def ppSet : Set (ℕ × ℕ) := {pj | pj.1.Prime ∧ 1 ≤ pj.2}

/-- `(p, j) ↦ p ^ j` on prime-power pairs. -/
def ppVal (pj : ppSet) : ℕ := pj.1.1 ^ pj.1.2

theorem ppVal_injective : Function.Injective ppVal := by
  rintro ⟨⟨p, j⟩, hp, hj⟩ ⟨⟨q, k⟩, hq, hk⟩ h
  simp only [ppVal] at h
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨rfl, rfl⟩ := Nat.Prime.pow_inj hp hq h
  rfl

theorem ppVal_ne_zero (pj : ppSet) : ppVal pj ≠ 0 :=
  pow_ne_zero _ pj.2.1.ne_zero

theorem vonMangoldt_ppVal (pj : ppSet) : (Λ (ppVal pj) : ℝ) = Real.log pj.1.1 := by
  unfold ppVal
  rw [vonMangoldt_apply_pow (by have := pj.2.2; omega), vonMangoldt_apply_prime pj.2.1]

theorem range_ppVal_supset {n : ℕ} (hn : Λ n ≠ 0) : n ∈ range ppVal := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn)
  exact ⟨⟨(p, k), hp, hk⟩, rfl⟩

theorem natCast_ppVal_rpow (pj : ppSet) (σ : ℝ) :
    ((ppVal pj : ℕ) : ℝ) ^ σ = Real.exp (delay pj.1 * σ) := by
  have hpos : (0 : ℝ) < (ppVal pj : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (ppVal_ne_zero pj)
  rw [Real.rpow_def_of_pos hpos]
  congr 2
  unfold ppVal delay
  rw [Nat.cast_pow, Real.log_pow]

theorem natCast_ppVal_cpow (pj : ppSet) (s : ℂ) :
    ((ppVal pj : ℕ) : ℂ) ^ s = Complex.exp (delay pj.1 * s) := by
  have hne : ((ppVal pj : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ppVal_ne_zero pj
  rw [Complex.cpow_def_of_ne_zero hne]
  congr 1
  have : Complex.log ((ppVal pj : ℕ) : ℂ) = (Real.log ((ppVal pj : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
  rw [this]
  congr 2
  unfold ppVal delay
  rw [Nat.cast_pow, Real.log_pow]

/-- **Summability of the prime-power series** at a real exponent `σ > 1`. -/
theorem summable_pp {σ : ℝ} (hσ : 1 < σ) :
    Summable fun pj : ℕ × ℕ => if pj.1.Prime ∧ 1 ≤ pj.2 then
      Real.log pj.1 * Real.exp (-(delay pj * σ)) else 0 := by
  have hL : Summable fun n => ‖LSeries.term (fun n => (Λ n : ℂ)) σ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_vonMangoldt (by simpa using hσ))
  have hc := hL.comp_injective ppVal_injective
  have e : ((fun n => ‖LSeries.term (fun n => (Λ n : ℂ)) σ n‖) ∘ ppVal) =
      (fun pj : ℕ × ℕ => Real.log pj.1 * Real.exp (-(delay pj * σ))) ∘ Subtype.val := by
    funext pj
    simp only [Function.comp_apply, LSeries.norm_term_eq, ppVal_ne_zero pj, ↓reduceIte,
      Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [natCast_ppVal_rpow, vonMangoldt_ppVal, abs_of_nonneg (log_nonneg_nat _), Real.exp_neg,
      div_eq_mul_inv]
  rw [e, summable_subtype_iff_indicator] at hc
  refine hc.congr fun pj => ?_
  by_cases h : pj.1.Prime ∧ 1 ≤ pj.2
  · rw [indicator_of_mem (show pj ∈ ppSet from h), ite_eq_left h]
  · rw [indicator_of_notMem (show pj ∉ ppSet from h), ite_eq_right h]

/-- Domination of a prime-power family by the summable series. -/
theorem summable_pp_of_le {K : ℕ} {σ : ℝ} (hσ : 1 < σ) {M : ℝ} {f : ℕ × ℕ → ℝ}
    (hf : ∀ pj, pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 →
      |f pj| ≤ M * (Real.log pj.1 * Real.exp (-(delay pj * σ)))) :
    Summable fun pj : ℕ × ℕ => if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then f pj else 0 := by
  refine Summable.of_norm_bounded ((summable_pp hσ).mul_left |M|) fun pj => ?_
  split_ifs with h h'
  · rw [Real.norm_eq_abs]
    refine (hf pj h).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self M)
      (mul_nonneg (log_nonneg_nat _) (Real.exp_pos _).le)
  · exact absurd ⟨h.1, h.2.2⟩ h'
  · simp only [norm_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (log_nonneg_nat _) (Real.exp_pos _).le)
  · simp

theorem summable_ppSeries {K : ℕ} {a : ℕ → ℕ → ℂ} {M : ℝ} (ha : ∀ p j, ‖a p j‖ ≤ M) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun pj : ℕ × ℕ => if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then
      (Real.log pj.1 : ℂ) * a pj.1 pj.2 * Complex.exp (-(delay pj : ℂ) * s) else 0 := by
  refine Summable.of_norm_bounded ((summable_pp hs).mul_left |M|) fun pj => ?_
  split_ifs with h h'
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs,
      abs_of_nonneg (log_nonneg_nat _)]
    have : (-(delay pj : ℂ) * s).re = -(delay pj * s.re) := by simp [Complex.mul_re]
    rw [this]
    have hM := (ha pj.1 pj.2).trans (le_abs_self M)
    calc Real.log pj.1 * ‖a pj.1 pj.2‖ * Real.exp (-(delay pj * s.re))
        ≤ Real.log pj.1 * |M| * Real.exp (-(delay pj * s.re)) := by
          gcongr
      _ = _ := by ring
  · exact absurd ⟨h.1, h.2.2⟩ h'
  · simp only [norm_zero]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (log_nonneg_nat _) (Real.exp_pos _).le)
  · simp

/-- **The rational identification.** With all primes and unit coefficients, the
prime-power series is the logarithmic derivative `-ζ'/ζ` on `Re s > 1`. -/
theorem ppSeries_zero_one {s : ℂ} (hs : 1 < s.re) :
    ppSeries 0 (fun _ _ => 1) s = -deriv riemannZeta s / riemannZeta s := by
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries]
  let F : ℕ → ℂ := LSeries.term (fun n => (Λ n : ℂ)) s
  have hsupp : Function.support F ⊆ range ppVal := by
    intro n hn
    by_contra hr
    apply hn
    simp only [F, LSeries.term_def]
    split_ifs with h0
    · rfl
    · have : Λ n = 0 := by_contra fun h => hr (range_ppVal_supset h)
      simp [this]
  have h1 : ∑' c : ppSet, F (ppVal c) =
      ∑' pj : ℕ × ℕ, ppSet.indicator (fun pj => F (pj.1 ^ pj.2)) pj :=
    tsum_subtype ppSet (fun pj : ℕ × ℕ => F (pj.1 ^ pj.2))
  rw [← ppVal_injective.tsum_eq hsupp, h1]
  unfold ppSeries
  refine tsum_congr fun pj => ?_
  by_cases h : pj.1.Prime ∧ 1 ≤ pj.2
  · have h' : pj.1.Prime ∧ 0 < pj.1 ∧ 1 ≤ pj.2 := ⟨h.1, h.1.pos, h.2⟩
    rw [indicator_of_mem (show pj ∈ ppSet from h)]
    simp only [h', and_self, ↓reduceIte, F]
    have hv := vonMangoldt_ppVal ⟨pj, h⟩
    have hc := natCast_ppVal_cpow ⟨pj, h⟩ s
    have hz : pj.1 ^ pj.2 ≠ 0 := ppVal_ne_zero ⟨pj, h⟩
    rw [LSeries.term_def]
    simp only [hz, ↓reduceIte]
    rw [show pj.1 ^ pj.2 = ppVal ⟨pj, h⟩ from rfl, hc, hv, mul_one, div_eq_mul_inv,
      ← Complex.exp_neg]
    congr 2
    ring
  · have h' : ¬ (pj.1.Prime ∧ 0 < pj.1 ∧ 1 ≤ pj.2) := fun h' => h ⟨h'.1, h'.2.2⟩
    rw [indicator_of_notMem (show pj ∉ ppSet from h)]
    simp only [h', ↓reduceIte]

end Summable

/-! ### The small primes -/

section Small

/-- The omitted Euler terms of `-ζ'/ζ` at the primes `p ≤ K`. -/
def smallPrimes (K : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime,
    (Real.log p : ℂ) * (Complex.exp (-(Real.log p : ℂ) * s) /
      (1 - Complex.exp (-(Real.log p : ℂ) * s)))

theorem norm_exp_log_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.exp (-(Real.log p : ℂ) * s)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, neg_lt_zero]
  positivity

theorem smallPrimes_analyticAt (K : ℕ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (smallPrimes K) s := by
  unfold smallPrimes
  refine Finset.analyticAt_fun_sum _ fun p hp => ?_
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  refine analyticAt_const.mul (AnalyticAt.div (by fun_prop) (by fun_prop) ?_)
  intro h
  have := norm_exp_log_lt_one hp' hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

theorem tsum_geometric_tail {u : ℂ} (hu : ‖u‖ < 1) :
    ∑' j : ℕ, (if 1 ≤ j then u ^ j else 0) = u / (1 - u) := by
  have hsum : Summable fun j : ℕ => if 1 ≤ j then u ^ j else 0 :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg u) hu) fun j => by
      split_ifs <;> simp [norm_pow]
  rw [hsum.tsum_eq_zero_add]
  simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add, le_add_iff_nonneg_left,
    zero_le, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hu, div_eq_mul_inv, mul_comm]

/-- **Small-prime split** of the unit-coefficient series. -/
theorem ppSeries_one_split (K : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ppSeries 0 (fun _ _ => 1) s = ppSeries K (fun _ _ => 1) s + smallPrimes K s := by
  let F : ℕ × ℕ → ℂ := fun pj => (Real.log pj.1 : ℂ) * 1 * Complex.exp (-(delay pj : ℂ) * s)
  have hb : ∀ p j : ℕ, ‖(fun _ _ => (1 : ℂ)) p j‖ ≤ 1 := fun _ _ => by simp
  have hg := summable_ppSeries (K := K) hb hs
  have hsmall : Summable fun pj : ℕ × ℕ =>
      if pj.1.Prime ∧ pj.1 ≤ K ∧ 1 ≤ pj.2 then F pj else 0 := by
    refine Summable.of_norm_bounded (summable_ppSeries (K := 0) hb hs).norm fun pj => ?_
    by_cases h : pj.1.Prime ∧ pj.1 ≤ K ∧ 1 ≤ pj.2
    · have h' : pj.1.Prime ∧ 0 < pj.1 ∧ 1 ≤ pj.2 := ⟨h.1, h.1.pos, h.2.2⟩
      simp only [h, h', and_self, ↓reduceIte, F, le_refl]
    · simp only [h, ↓reduceIte, norm_zero]
      exact norm_nonneg _
  have hsplit : ppSeries 0 (fun _ _ => 1) s =
      ∑' pj : ℕ × ℕ, ((if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then F pj else 0) +
        (if pj.1.Prime ∧ pj.1 ≤ K ∧ 1 ≤ pj.2 then F pj else 0)) := by
    unfold ppSeries
    refine tsum_congr fun pj => ?_
    by_cases hp : pj.1.Prime
    · by_cases hK : K < pj.1
      · simp [hp, hK, hp.pos, F, not_le.mpr hK]
      · simp [hp, hK, hp.pos, F, not_lt.mp hK]
    · simp [hp]
  rw [hsplit, hg.tsum_add hsmall]
  congr 1
  rw [hsmall.tsum_prod]
  rw [tsum_eq_sum (s := Finset.range (K + 1))]
  · unfold smallPrimes
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpK : p ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    split_ifs with hprime
    · have hu := norm_exp_log_lt_one hprime (by linarith : 0 < s.re)
      rw [← tsum_geometric_tail hu, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      by_cases hj : 1 ≤ j
      · simp only [hprime, hpK, hj, and_self, ↓reduceIte, F, mul_one, delay]
        congr 1
        rw [← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      · simp [hj]
    · refine (tsum_congr fun j => ?_).trans tsum_zero
      simp [hprime]
  · intro p hp
    have hpK : K < p := by
      rw [Finset.mem_range, not_lt] at hp; omega
    refine (tsum_congr fun j => ?_).trans tsum_zero
    simp [not_le.mpr hpK]

/-- `-ζ'/ζ = ppSeries K 1 + smallPrimes K` on `Re s > 1`. -/
theorem neg_logDeriv_zeta_eq (K : ℕ) {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s = ppSeries K (fun _ _ => 1) s + smallPrimes K s := by
  rw [← ppSeries_zero_one hs, ppSeries_one_split K hs]

end Small

/-! ### The prime sum: finiteness, measurability, Laplace transform -/

section PrimeSum

variable {β : ℝ} {K : ℕ}

/-- The summand of `primeSum`. -/
def psTerm (β : ℝ) (K : ℕ) (a : ℕ → ℕ → ℝ) (pj : ℕ × ℕ) (x : ℝ) : ℝ :=
  if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then
    Real.log pj.1 * Real.exp (-(delay pj / 2)) * a pj.1 pj.2 * overlap β (x - delay pj) else 0

theorem primeSum_eq (β : ℝ) (K : ℕ) (a : ℕ → ℕ → ℝ) (x : ℝ) :
    primeSum β K a x = ∑' pj, psTerm β K a pj x := rfl

theorem psTerm_eq_zero_of_far (hβ : 0 < β) (a : ℕ → ℕ → ℝ) {pj : ℕ × ℕ} {x : ℝ}
    (h : x + β ≤ delay pj) : psTerm β K a pj x = 0 := by
  unfold psTerm
  split_ifs
  · rw [overlap_zero_of_le_neg hβ (by linarith), mul_zero]
  · rfl

/-- At a fixed point only finitely many prime powers contribute. -/
theorem psTerm_support (hβ : 0 < β) (a : ℕ → ℕ → ℝ) (x : ℝ) :
    ∀ pj ∉ Finset.range (⌈Real.exp (x + β)⌉₊ + 1) ×ˢ Finset.range (⌈(x + β) / Real.log 2⌉₊ + 1),
      psTerm β K a pj x = 0 := by
  intro pj hpj
  by_cases hc : pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2
  · refine psTerm_eq_zero_of_far hβ a ?_
    by_contra hlt
    push Not at hlt
    apply hpj
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd := delay_ge hc.1 hc.2.2
    have hlogp : Real.log pj.1 ≤ delay pj := by
      unfold delay
      have : (1 : ℝ) ≤ pj.2 := by exact_mod_cast hc.2.2
      nlinarith [log_nonneg_nat pj.1]
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · have hp : (pj.1 : ℝ) < Real.exp (x + β) := by
        rw [← Real.log_lt_iff_lt_exp (by exact_mod_cast hc.1.pos)]; linarith
      have := Nat.le_ceil (Real.exp (x + β))
      have : (pj.1 : ℝ) < ⌈Real.exp (x + β)⌉₊ + 1 := by linarith
      exact_mod_cast this
    · have hj : (pj.2 : ℝ) * Real.log 2 ≤ delay pj := by
        unfold delay
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by exact_mod_cast hc.1.two_le)) (Nat.cast_nonneg _)
      have hj' : (pj.2 : ℝ) ≤ (x + β) / Real.log 2 := by
        rw [le_div_iff₀ hl2]; linarith
      have := Nat.le_ceil ((x + β) / Real.log 2)
      have : (pj.2 : ℝ) < ⌈(x + β) / Real.log 2⌉₊ + 1 := by linarith
      exact_mod_cast this
  · unfold psTerm; rw [ite_eq_right hc]

theorem summable_psTerm (hβ : 0 < β) (a : ℕ → ℕ → ℝ) (x : ℝ) :
    Summable fun pj => psTerm β K a pj x :=
  summable_of_ne_finset_zero (psTerm_support hβ a x)

/-- The prime sum in the nested form of the shell interface. -/
theorem primeSum_eq_nested (hβ : 0 < β) (a : ℕ → ℕ → ℝ) (x : ℝ) :
    primeSum β K a x = ∑' p : ℕ, if p.Prime ∧ K < p then
      ∑' j : ℕ, if 1 ≤ j then
        (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
          (a p j * overlap β (x - (j : ℝ) * Real.log (p : ℝ)))
      else 0
    else 0 := by
  rw [primeSum_eq, (summable_psTerm hβ a x).tsum_prod]
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · refine tsum_congr fun j => ?_
    by_cases hj : 1 ≤ j
    · simp only [psTerm, hp, hj, and_self, ↓reduceIte]
      rw [log_div_rpow_half hp.1.pos]
      unfold delay
      ring
    · simp [psTerm, hj]
  · refine (tsum_congr fun j => ?_).trans tsum_zero
    unfold psTerm
    rw [ite_eq_right fun h => hp ⟨h.1, h.2.1⟩]

theorem measurable_psTerm (a : ℕ → ℕ → ℝ) (pj : ℕ × ℕ) :
    Measurable (psTerm β K a pj) := by
  unfold psTerm
  split_ifs
  · exact measurable_const.mul ((measurable_overlap).comp (measurable_id.sub_const _))
  · exact measurable_const

theorem measurable_primeSum (a : ℕ → ℕ → ℝ) : Measurable (primeSum β K a) :=
  Measurable.tsum fun pj => measurable_psTerm a pj

theorem psTerm_nonneg {a : ℕ → ℕ → ℝ} (ha : ∀ p j, 0 ≤ a p j) (pj : ℕ × ℕ) (x : ℝ) :
    0 ≤ psTerm β K a pj x := by
  unfold psTerm
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (log_nonneg_nat _) (Real.exp_pos _).le) (ha _ _))
      (overlap_nonneg _)
  · rfl

theorem primeSum_nonneg {a : ℕ → ℕ → ℝ} (ha : ∀ p j, 0 ≤ a p j) (x : ℝ) :
    0 ≤ primeSum β K a x :=
  tsum_nonneg fun pj => psTerm_nonneg ha pj x

/-- The prime sum vanishes below the first delay. -/
theorem primeSum_eq_zero_of_lt (hβ : 0 < β) (a : ℕ → ℕ → ℝ) {x : ℝ}
    (hx : x + β ≤ Real.log 2) : primeSum β K a x = 0 := by
  rw [primeSum_eq]
  refine (tsum_congr fun pj => ?_).trans tsum_zero
  by_cases hc : pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2
  · exact psTerm_eq_zero_of_far hβ a (hx.trans (delay_ge hc.1 hc.2.2))
  · unfold psTerm; rw [ite_eq_right hc]

/-- Linearity in the coefficients (finite sums). -/
theorem sum_primeSum (hβ : 0 < β) {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℕ → ℝ) (x : ℝ) :
    ∑ i ∈ s, primeSum β K (a i) x = primeSum β K (fun p j => ∑ i ∈ s, a i p j) x := by
  simp only [primeSum_eq]
  rw [← Summable.tsum_finsetSum fun i _ => summable_psTerm hβ (a i) x]
  refine tsum_congr fun pj => ?_
  unfold psTerm
  split_ifs
  · rw [← Finset.sum_mul, ← Finset.mul_sum]
  · simp

theorem integral_norm_psTerm (hβ : 0 < β) (hβ2 : β ≤ Real.log 2) (a : ℕ → ℕ → ℝ)
    (pj : ℕ × ℕ) (z : ℂ) :
    ∫ x, ‖((psTerm β K a pj x : ℝ) : ℂ) * Complex.exp (-z * x)‖ ∂ray =
      if pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2 then
        |Real.log pj.1 * Real.exp (-(delay pj / 2)) * a pj.1 pj.2| *
          (Real.exp (-z.re * delay pj) * (W β z.re).re) else 0 := by
  unfold psTerm
  split_ifs with hc
  · have hd : β ≤ delay pj := hβ2.trans (delay_ge hc.1 hc.2.2)
    rw [← integral_overlap_shift_real hβ hd, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [Complex.ofReal_mul, mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_overlap_shift]
  · simp

theorem integrable_psTerm (hβ : 0 < β) (a : ℕ → ℕ → ℝ) (pj : ℕ × ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => ((psTerm β K a pj x : ℝ) : ℂ) * Complex.exp (-z * x)) ray := by
  unfold psTerm
  split_ifs
  · refine ((integrable_overlap_shift hβ (delay pj) z (μ := ray)).const_mul
      ((Real.log pj.1 : ℂ) * ((Real.exp (-(delay pj / 2)) : ℝ) : ℂ) * (a pj.1 pj.2 : ℂ))).congr
      (ae_of_all _ fun x => ?_)
    simp only
    push_cast
    ring
  · simp

theorem summable_integral_norm_psTerm (hβ : 0 < β) (hβ2 : β ≤ Real.log 2) {a : ℕ → ℕ → ℝ}
    {M : ℝ} (ha : ∀ p j, |a p j| ≤ M) {z : ℂ} (hz : 1 / 2 < z.re) :
    Summable fun pj => ∫ x, ‖((psTerm β K a pj x : ℝ) : ℂ) * Complex.exp (-z * x)‖ ∂ray := by
  simp_rw [integral_norm_psTerm hβ hβ2]
  refine summable_pp_of_le (σ := 1 / 2 + z.re) (M := M * (W β z.re).re) (by linarith)
    fun pj hc => ?_
  have hW : 0 ≤ (W β z.re).re := by
    have h := integral_overlap_shift_real hβ (le_refl β) z.re
    have hpos : 0 ≤ ∫ x, overlap β (x - β) * Real.exp (-z.re * x) ∂ray :=
      integral_nonneg fun x => mul_nonneg (overlap_nonneg _) (Real.exp_pos _).le
    rw [h] at hpos
    exact nonneg_of_mul_nonneg_right (by linarith) (Real.exp_pos _)
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hW)),
    abs_mul, abs_mul, abs_of_nonneg (log_nonneg_nat _), abs_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-(delay pj / 2)) * Real.exp (-z.re * delay pj) =
      Real.exp (-(delay pj * (1 / 2 + z.re))) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.log pj.1 * Real.exp (-(delay pj / 2)) * |a pj.1 pj.2| *
        (Real.exp (-z.re * delay pj) * (W β z.re).re)
      = |a pj.1 pj.2| * (W β z.re).re * (Real.log pj.1 *
          (Real.exp (-(delay pj / 2)) * Real.exp (-z.re * delay pj))) := by ring
    _ ≤ M * (W β z.re).re * (Real.log pj.1 *
          (Real.exp (-(delay pj / 2)) * Real.exp (-z.re * delay pj))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha _ _) hW) ?_
        exact mul_nonneg (log_nonneg_nat _) (by positivity)
    _ = _ := by rw [hexp]

/-- **Laplace transform of the prime sum** on `Re z > 1/2`. -/
theorem Lap_primeSum (hβ : 0 < β) (hβ2 : β ≤ Real.log 2) {a : ℕ → ℕ → ℝ} {M : ℝ}
    (ha : ∀ p j, |a p j| ≤ M) {z : ℂ} (hz : 1 / 2 < z.re) :
    Lap (primeSum β K a) z = W β z * ppSeries K (fun p j => (a p j : ℂ)) (1 / 2 + z) := by
  unfold Lap
  have e1 : (fun x : ℝ => ((primeSum β K a x : ℝ) : ℂ) * Complex.exp (-z * x)) =
      fun x => ∑' pj, ((psTerm β K a pj x : ℝ) : ℂ) * Complex.exp (-z * x) := by
    funext x
    rw [primeSum_eq, Complex.ofReal_tsum, tsum_mul_right]
  rw [e1, ← integral_tsum_of_summable_integral_norm (fun pj => integrable_psTerm hβ a pj z)
    (summable_integral_norm_psTerm hβ hβ2 ha hz), ppSeries, ← tsum_mul_left]
  refine tsum_congr fun pj => ?_
  unfold psTerm
  split_ifs with hc
  · have hd : β ≤ delay pj := hβ2.trans (delay_ge hc.1 hc.2.2)
    simp only [Complex.ofReal_mul, mul_assoc]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_overlap_shift hβ hd]
    rw [Complex.ofReal_exp]
    have : Complex.exp (↑(-(delay pj / 2))) * (Complex.exp (-z * ↑(delay pj)) * W β z) =
        W β z * Complex.exp (-↑(delay pj) * (1 / 2 + z)) := by
      rw [← mul_assoc, ← Complex.exp_add, mul_comm]
      congr 2
      push_cast; ring
    linear_combination ((Real.log pj.1 : ℂ) * (a pj.1 pj.2 : ℂ)) * this
  · simp

/-- Absolute convergence of the damped Laplace integral on `Re > 1/2`. -/
theorem integrable_tsum_real {ι : Type*} [Countable ι] {μ : Measure ℝ} {f : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ x, ‖f i x‖ ∂μ) : Integrable (fun x => ∑' i, f i x) μ := by
  refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
  have hpt (x : ℝ) : ‖∑' i, f i x‖ₑ ≤ ∑' i, ‖f i x‖ₑ := by
    by_cases hx : Summable fun i => ‖f i x‖
    · rw [← ofReal_norm, show (fun i => ‖f i x‖ₑ) = fun i => ENNReal.ofReal ‖f i x‖ from
        funext fun i => (ofReal_norm _).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hx]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hx)
    · have : ¬ Summable fun i => f i x := fun h => hx h.norm
      rw [tsum_eq_zero_of_not_summable this, ESeminormedAddMonoid.eNorm_zero]
      exact bot_le
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖∑' i, f i x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ := lintegral_mono hpt
    _ = ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ := lintegral_tsum fun i => (hm i).eNorm.aemeasurable
    _ = ∑' i, ENNReal.ofReal (∫ x, ‖f i x‖ ∂μ) := by
        refine tsum_congr fun i => ?_
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hi i)]
    _ = ENNReal.ofReal (∑' i, ∫ x, ‖f i x‖ ∂μ) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

theorem integrable_damp_primeSum (hβ : 0 < β) (hβ2 : β ≤ Real.log 2) {a : ℕ → ℕ → ℝ} {M : ℝ}
    (ha : ∀ p j, |a p j| ≤ M) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Integrable (damp (primeSum β K a) σ) ray := by
  have e1 : damp (primeSum β K a) σ = fun x => ∑' pj, psTerm β K a pj x * Real.exp (-σ * x) := by
    funext x
    rw [Shtukas.Stage3e.damp, primeSum_eq, tsum_mul_right]
  rw [e1]
  refine integrable_tsum_real (fun pj => (measurable_psTerm a pj).mul (by fun_prop))
    (fun pj => ?_) ?_
  · have h := integrable_psTerm (K := K) hβ a pj σ
    refine h.re.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [show -(σ : ℂ) * (x : ℂ) = ((-σ * x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul]
    rfl
  · have h := summable_integral_norm_psTerm (K := K) hβ hβ2 ha (z := (σ : ℂ)) (by simpa using hσ)
    refine h.congr fun pj => integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [show -(σ : ℂ) * (x : ℂ) = ((-σ * x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.norm_real]

/-- Linearity of the series in its coefficients (finite sums), on `Re s > 1`. -/
theorem sum_ppSeries {ι : Type*} (t : Finset ι) (χ : ι → ℂ) {a : ι → ℕ → ℕ → ℂ} {M : ℝ}
    (ha : ∀ i p j, ‖a i p j‖ ≤ M) {s : ℂ} (hs : 1 < s.re) :
    ∑ i ∈ t, χ i * ppSeries K (a i) s = ppSeries K (fun p j => ∑ i ∈ t, χ i * a i p j) s := by
  unfold ppSeries
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => (summable_ppSeries (ha i) hs).mul_left (χ i)]
  refine tsum_congr fun pj => ?_
  split_ifs
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp

end PrimeSum

end Shtukas.Stage3h
