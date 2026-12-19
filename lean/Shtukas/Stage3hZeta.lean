module

public import Shtukas.Stage3hLandau

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Riemann hypothesis from the backward-shell bound

The Laplace sum `∑_c 𝓛 q_c` is holomorphic on `Re z > 0` (Section 6) and equals
`W(z) (-ζ'/ζ(1/2 + z) - (small primes)) - B₀/(z - 1/2)` on the Euler half-plane. Stage 3e
`continuation_pole_free` then excludes zeros of `ζ` from `1/2 < Re s < 1`; the functional
equation of `riemannZeta` (Mathlib `riemannZeta_one_sub`) reflects this to the rest of the
critical strip and identifies the zeros with `Re s ≤ 0` as the trivial zeros.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Tier1
open Shtukas.Stage3e (W window ray Lap damp Qsum centered)

/-! ### Nonvanishing of the multiplier on the Euler half-plane -/

section Window

theorem window_ne_of_re_neg {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : z.re < 0) :
    window β z ≠ 0 := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [Shtukas.Stage3e.window_formula β hn]
  refine div_ne_zero (sub_ne_zero.mpr ?_) hn
  intro h
  have : 1 < ‖Complex.exp (-z * β)‖ := by
    rw [Complex.norm_exp, Real.one_lt_exp_iff, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re, Complex.neg_re]
    exact mul_pos (neg_pos.mpr hz) hb
  rw [← h, norm_one] at this; exact lt_irrefl _ this

theorem W_ne_zero_of_half_lt {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : 1 / 2 < z.re) : W β z ≠ 0 :=
  mul_ne_zero (Shtukas.Stage3e.window_ne hb (by simp; linarith))
    (window_ne_of_re_neg hb (by simp; linarith))

end Window

/-! ### Meromorphy of `ζ` and of logarithmic derivatives -/

section Mero

theorem analyticAt_riemannZeta {s : ℂ} (h : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  DifferentiableOn.analyticAt (s := {1}ᶜ)
    (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds h)

theorem meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  by_cases h : s = 1
  · subst h
    have hm : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹ * riemannZeta₁ s) 1 :=
      ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
        (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
    refine hm.congr ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (riemannZeta_eq_inv_sub_mul hz).symm
  · exact (analyticAt_riemannZeta h).meromorphicAt

theorem meromorphicOn_riemannZeta : MeromorphicOn riemannZeta univ :=
  fun s _ => meromorphicAt_riemannZeta s

/-- The shifted negative logarithmic derivative `w ↦ -f'(w + 1/2)/f(w + 1/2)`. -/
def shiftedNegLogDeriv (f : ℂ → ℂ) (w : ℂ) : ℂ := -logDeriv f (w + 1 / 2)

theorem meromorphicAt_shiftedNegLogDeriv {f : ℂ → ℂ} {w : ℂ}
    (hf : MeromorphicAt f (w + 1 / 2)) : MeromorphicAt (shiftedNegLogDeriv f) w := by
  have h1 : MeromorphicAt (logDeriv f) (w + 1 / 2) := by
    have : logDeriv f = deriv f / f := funext fun x => logDeriv_apply f x
    rw [this]; exact hf.deriv.div hf
  have h2 := (h1.comp_analyticAt (g := fun w : ℂ => w + 1 / 2)
    (analyticAt_id.add analyticAt_const)).neg
  exact h2

theorem meromorphicOrderAt_shiftedNegLogDeriv (f : ℂ → ℂ) (w : ℂ) :
    meromorphicOrderAt (shiftedNegLogDeriv f) w = meromorphicOrderAt (logDeriv f) (w + 1 / 2) := by
  have : shiftedNegLogDeriv f = -(logDeriv f ∘ fun w => w + 1 / 2) := rfl
  rw [this, ← meromorphicOrderAt_neg, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]

/-- A nonnegative order of the logarithmic derivative forces order zero. -/
theorem order_eq_zero_of_logDeriv {f : ℂ → ℂ} {s : ℂ} (hne : meromorphicOrderAt f s ≠ ⊤)
    (h : 0 ≤ meromorphicOrderAt (logDeriv f) s) : meromorphicOrderAt f s = 0 := by
  by_contra h0
  rw [meromorphicOrderAt_logDeriv_eq_neg_one h0 hne] at h
  exact absurd h (by decide)

/-- An analytic function with nonzero value has order zero. -/
theorem order_eq_zero_of_analytic {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s) :
    meromorphicOrderAt f s = 0 ↔ f s ≠ 0 :=
  hf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff

theorem riemannZeta_order_ne_top (s : ℂ) : meromorphicOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : meromorphicOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [(order_eq_zero_of_analytic (analyticAt_riemannZeta (by norm_num))).mpr
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
    simp
  exact meromorphicOn_riemannZeta.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 2) (mem_univ s) h2

end Mero

/-! ### The zeta location -/

section Location

variable {G : Type} [Group G] [Fintype G] {β : ℝ} (S : ShellUpper G β)
  (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
include S hβ hβ2

theorem ShellUpper.Qsum_one {z : ℂ} (hz : 1 / 2 < z.re) :
    Qsum (fun _ => (1 : ℂ)) (qfun β S.K S.sh) z =
      W β z * ppSeries S.K (fun _ _ => 1) (1 / 2 + z) - (B0 β : ℂ) * (1 / (z - 1 / 2)) := by
  rw [S.Qsum_q hβ hβ2 _ hz, ppSeries_congr (b := fun _ _ => 1) (fun p j hp hK _ => by
    simp only [one_mul]
    rw [← Complex.ofReal_sum, sum_powerMassRe, S.mass_one p hp hK, Complex.ofReal_one])]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp

/-- **No zeros of `ζ` in `1/2 < Re s < 1`** (Stage 3e `continuation_pole_free`). -/
theorem ShellUpper.riemannZeta_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1) :
    riemannZeta s ≠ 0 := by
  set z := s - 1 / 2 with hzdef
  have hz : 0 < z.re := by simp [z]; linarith
  have hz' : z.re < 1 / 2 := by simp [z]; linarith
  have hzs : z + 1 / 2 = s := by simp [z]
  let A : ℂ → ℂ := fun w => W β w * smallPrimes S.K (1 / 2 + w) + (B0 β : ℂ) * (1 / (w - 1 / 2))
  have hmA : MeromorphicOn A {w | 0 < w.re} := by
    intro w hw
    have h1 : AnalyticAt ℂ (fun w => W β w * smallPrimes S.K (1 / 2 + w)) w :=
      ((Shtukas.Stage3e.W_entire β).analyticAt w).mul
        ((smallPrimes_analyticAt S.K (show 0 < (1 / 2 + w).re by
          simp; linarith [show 0 < w.re from hw])).comp (by fun_prop))
    exact h1.meromorphicAt.add (analyticAt_const.meromorphicAt.mul
      (analyticAt_const.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt))
  have hmD : MeromorphicOn (shiftedNegLogDeriv riemannZeta) {w | 0 < w.re} :=
    fun w _ => meromorphicAt_shiftedNegLogDeriv (meromorphicAt_riemannZeta _)
  have hne : z - 1 / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have haA : AnalyticAt ℂ A z := by
    refine (((Shtukas.Stage3e.W_entire β).analyticAt z).mul
      ((smallPrimes_analyticAt S.K (show 0 < (1 / 2 + z).re by simp; linarith)).comp
        (by fun_prop))).add (analyticAt_const.mul (analyticAt_const.div
          (analyticAt_id.sub analyticAt_const) hne))
  have he : shiftedNegLogDeriv riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)]
      fun w => (Qsum (fun _ => (1 : ℂ)) (qfun β S.K S.sh) w + A w) / W β w := by
    have hopen : {w : ℂ | 1 / 2 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hopen] with w hw
    have hw' : 1 / 2 < w.re := hw
    have hs1 : 1 < (1 / 2 + w).re := by simp; linarith
    rw [S.Qsum_one hβ hβ2 hw']
    have hW := W_ne_zero_of_half_lt hβ hw'
    have hζ := neg_logDeriv_zeta_eq S.K hs1
    simp only [shiftedNegLogDeriv, logDeriv_apply, A]
    rw [show w + 1 / 2 = 1 / 2 + w by ring, ← neg_div, hζ]
    field_simp
    ring
  have hord := Shtukas.Stage3e.continuation_pole_free (χ := fun _ : G => (1 : ℂ))
    (fun c => measurable_qfun β S.K S.sh c) (fun c v hv => S.integrable_damp_q_pos hβ hβ2 c hv)
    hβ hmD hmA (p := 1) (by norm_num) he hz hz' haA
  rw [meromorphicOrderAt_shiftedNegLogDeriv, hzs] at hord
  have h0 := order_eq_zero_of_logDeriv (riemannZeta_order_ne_top s) hord
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs'
  exact (order_eq_zero_of_analytic (analyticAt_riemannZeta hs1)).mp h0

end Location

/-! ### The functional equation and the Riemann hypothesis -/

section RH

/-- **The Riemann hypothesis from the strip `1/2 < Re s < 1`** via the functional equation. -/
theorem riemannHypothesis_of_strip
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases h0 : 0 < s.re
    · have hn : ∀ n : ℕ, s ≠ -(n : ℂ) := by
        intro n hn; rw [hn] at h0; simp at h0; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hfe := riemannZeta_one_sub hn hs1
      rw [hs, mul_zero] at hfe
      exact h (1 - s) (by simp; linarith) (by simp; linarith) hfe
    · push Not at h0
      have hs' : 1 ≤ (1 - s).re := by simp; linarith
      have hs0 : s ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hs; norm_num at hs
      have hn : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
        intro n hn
        have := congrArg Complex.re hn
        simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hfe := riemannZeta_one_sub hn (by intro h1; apply hs0; linear_combination -h1)
      rw [sub_sub_cancel, hs] at hfe
      have hG : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
      have hP : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; push Not
        intro h; exfalso
        have : (2 : ℂ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        exact this h
      have hZ := riemannZeta_ne_zero_of_one_le_re hs'
      have hcos : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
        have := hfe.symm
        simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hP, hG, hZ, or_false] at this
        exact this
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsk : s = -2 * (k : ℂ) := by
        have h2 : (Real.pi : ℂ) * (1 - s) = (2 * k + 1) * Real.pi := by
          linear_combination 2 * hk
        have h3 : (Real.pi : ℂ) * (s + 2 * k) = 0 := by linear_combination -h2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hpi
        · linear_combination h4
      have hkre : s.re = -2 * k := by rw [hsk]; simp
      have hk0 : 0 ≤ k := by
        have : (-2 * k : ℝ) ≤ 0 := hkre ▸ h0
        exact_mod_cast (show (0 : ℝ) ≤ k by linarith)
      have hk1 : 1 ≤ k := by
        rcases eq_or_lt_of_le hk0 with h | h
        · exfalso; apply hs0; rw [hsk, ← h]; simp
        · exact h
      apply htriv
      refine ⟨(k - 1).toNat, ?_⟩
      rw [hsk]
      have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by linarith)
      have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
        have := congrArg (fun m : ℤ => (m : ℂ)) this
        simpa using this
      rw [hc]; ring
  · by_cases h1 : s.re < 1
    · exact h s hgt h1 hs
    · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) hs

/-- **`RiemannHypothesis` from the shell data of any finite group.** -/
theorem riemannHypothesis_of_shellUpper {G : Type} [Group G] [Fintype G] {β : ℝ}
    (S : ShellUpper G β) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) : RiemannHypothesis :=
  riemannHypothesis_of_strip fun _ hs hs' => S.riemannZeta_ne_zero hβ hβ2 hs hs'

/-- **`RiemannHypothesis` from the backward-shell bound of any Galois number field.** -/
theorem riemannHypothesis_of_shell_field (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hS : BackwardShellBound L) : RiemannHypothesis :=
  riemannHypothesis_of_shellUpper (shellUpper_of_shell hS (β := 1 / 8) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

/-- **`RiemannHypothesis` from `BackwardShellBound ℚ`.** -/
theorem riemannHypothesis_of_shell (hS : BackwardShellBound ℚ) : RiemannHypothesis :=
  riemannHypothesis_of_shell_field ℚ hS

end RH

end Shtukas.Stage3h
