module

public import Mathlib

@[expose] public section

/-!
# Front B — Orders of real gamma factors

Provenance: `order_inverseGammaR` follows raw `w772169` (`P/M02924.lean:13`); `order_from_completion` is raw `w074658` (`P/M02924.lean:88`) without its unused extra hypothesis; `gammaCorrection_on_right` is raw `w758852` (`P/M02924.lean:148`).
Several proofs are de-obfuscated transcriptions of the Alpöge archive proofs cited above.
-/

/-! Reciprocal real gamma factors, and the entire correction at the origin. -/

open Complex
open scoped BigOperators Classical

namespace Shtukas.FrontB

/-- Use the reciprocal of the real local gamma factor, entire also at its pole lattice. -/
noncomputable def inverseGammaR (shift s : ℂ) : ℂ := (Gammaℝ (s + shift))⁻¹

theorem differentiable_inverseGammaR (shift : ℂ) : Differentiable ℂ (inverseGammaR shift) :=
  differentiable_Gammaℝ_inv.comp (differentiable_id.add_const shift)

private theorem inverseGammaR_step (s : ℂ) :
    (Gammaℝ s)⁻¹ = s / (2 * (Real.pi : ℂ)) * (Gammaℝ (s + 2))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs, Gammaℝ_def, Gamma_zero]
  · have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h : s / (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ)) / s) = 1 := by field_simp
    rw [Gammaℝ_add_two hs, div_div, mul_div_assoc, mul_inv, inv_div]
    linear_combination (-(Gammaℝ s)⁻¹) * h

private theorem inverseGammaR_steps (n : ℕ) (s : ℂ) :
    (Gammaℝ s)⁻¹ = (∏ j ∈ Finset.range (n + 1), (s + 2 * (j : ℂ)) / (2 * (Real.pi : ℂ))) *
      (Gammaℝ (s + 2 * ((n : ℂ) + 1)))⁻¹ := by
  induction n with
  | zero => simpa using inverseGammaR_step s
  | succ n ih =>
    rw [ih, inverseGammaR_step (s + 2 * ((n : ℂ) + 1)), Finset.prod_range_succ _ (n + 1)]
    have e : s + 2 * ((n : ℂ) + 1) + 2 = s + 2 * (((n + 1 : ℕ) : ℂ) + 1) := by
      push_cast
      ring
    rw [e]
    push_cast
    ring

/-- Each zero of the reciprocal gamma factor is simple, and there are no other zeros. -/
theorem order_inverseGammaR (shift z : ℂ) :
    analyticOrderAt (inverseGammaR shift) z =
      (if ∃ n : ℕ, z + shift = -(2 * (n : ℂ)) then 1 else 0) := by
  classical
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hP : Differentiable ℂ
        (fun w : ℂ => ∏ j ∈ Finset.range n, (w + shift + 2 * (j : ℂ)) / (2 * (Real.pi : ℂ))) := by
      fun_prop
    have hQ := differentiable_inverseGammaR (shift + 2 * ((n : ℂ) + 1))
    rw [← Nat.cast_one, ((differentiable_inverseGammaR shift).analyticAt z).analyticOrderAt_eq_natCast]
    refine ⟨fun w => (∏ j ∈ Finset.range n, (w + shift + 2 * (j : ℂ)) / (2 * (Real.pi : ℂ))) *
      (1 / (2 * (Real.pi : ℂ))) * inverseGammaR (shift + 2 * ((n : ℂ) + 1)) w,
      ((hP.mul_const _).mul hQ).analyticAt z, ?_, ?_⟩
    · have hz : z + (shift + 2 * ((n : ℂ) + 1)) = 2 := by linear_combination hn
      refine mul_ne_zero (mul_ne_zero ?_ (one_div_ne_zero h2π)) ?_
      · rw [Finset.prod_ne_zero_iff]
        intro j hj
        refine div_ne_zero ?_ h2π
        have hne : (j : ℂ) ≠ n := by exact_mod_cast (Finset.mem_range.mp hj).ne
        intro h0
        exact hne (by linear_combination h0 / 2 - hn / 2)
      · unfold inverseGammaR
        rw [hz]
        exact inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (by norm_num))
    · refine Filter.Eventually.of_forall fun w => ?_
      simp only [inverseGammaR, smul_eq_mul, pow_one]
      rw [inverseGammaR_steps n (w + shift), Finset.prod_range_succ]
      have e : w + shift + 2 * ((n : ℂ) + 1) = w + (shift + 2 * ((n : ℂ) + 1)) := by ring
      rw [e]
      have hz : z = -(2 * (n : ℂ)) - shift := by linear_combination hn
      rw [hz]
      ring
  · exact analyticOrderAt_eq_zero.2 (Or.inr (inv_ne_zero fun h0 => h (Gammaℝ_eq_zero_iff.mp h0)))

/-- Off the zero set of the completed factor, the order of the uncompleted factor is given
by two parity indicators, with the origin correction **subtracted**. -/
theorem order_from_completion (F Ξ : ℂ → ℂ) (e a b : ℕ) (hF : Differentiable ℂ F)
    (hΞ : Differentiable ℂ Ξ)
    (hCompletion : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
    (z : ℂ) (hz : Ξ z ≠ 0) :
    (analyticOrderNatAt F z : ℤ) =
      (if ∃ n : ℕ, z = -(2 * n : ℂ) then (a : ℤ) else 0) +
      (if ∃ n : ℕ, z = -(2 * n + 1 : ℂ) then (b : ℤ) else 0) -
      (if z = 0 then (e : ℤ) else 0) := by
  classical
  have hR := differentiable_inverseGammaR 0
  have hR' := differentiable_inverseGammaR 1
  have hId : Differentiable ℂ (fun s : ℂ => s) := differentiable_id
  have hleft := hΞ.mul ((hR.pow a).mul (hR'.pow b))
  have hright := (hId.pow e).mul hF
  have heq : Ξ * (inverseGammaR 0 ^ a * inverseGammaR 1 ^ b) = (fun s : ℂ => s) ^ e * F := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 1)
      (fun x _ => hleft.analyticAt x) (fun x _ => hright.analyticAt x) ?_
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with s hs
    have hs' : 0 < s.re := hs
    have h1 := Gammaℝ_ne_zero_of_re_pos hs'
    have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    simp only [Pi.mul_apply, Pi.pow_apply, inverseGammaR, add_zero]
    rw [hCompletion s hs', inv_pow, inv_pow]
    field_simp
  have hΞz : analyticOrderAt Ξ z = 0 := analyticOrderAt_eq_zero.2 (Or.inr hz)
  have hEven : analyticOrderAt (inverseGammaR 0) z =
      if ∃ n : ℕ, z = -(2 * n : ℂ) then 1 else 0 := by
    simpa only [add_zero] using order_inverseGammaR 0 z
  have hOdd : analyticOrderAt (inverseGammaR 1) z =
      if ∃ n : ℕ, z = -(2 * n + 1 : ℂ) then 1 else 0 := by
    rw [order_inverseGammaR, show (∃ n : ℕ, z + 1 = -(2 * n : ℂ)) ↔
      (∃ n : ℕ, z = -(2 * n + 1 : ℂ)) from
        exists_congr fun n => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩]
  have hAtId : analyticOrderAt (fun s : ℂ => s) z = if z = 0 then 1 else 0 := by
    split_ifs with hz0
    · subst hz0
      exact analyticOrderAt_id
    · exact analyticOrderAt_eq_zero.2 (Or.inr hz0)
  have h := analyticOrderAt_mul (hΞ.analyticAt z) (((hR.pow a).mul (hR'.pow b)).analyticAt z)
  rw [analyticOrderAt_mul ((hR.pow a).analyticAt z) ((hR'.pow b).analyticAt z),
    analyticOrderAt_pow (hR.analyticAt z), analyticOrderAt_pow (hR'.analyticAt z), hΞz, zero_add,
    heq, analyticOrderAt_mul ((hId.pow e).analyticAt z) (hF.analyticAt z),
    analyticOrderAt_pow (hId.analyticAt z), hEven, hOdd, hAtId] at h
  have hfin : analyticOrderAt F z ≠ ⊤ := by
    intro htop
    rw [htop] at h
    split_ifs at h <;> simp at h <;> exact absurd h.symm (by simp)
  rw [← Nat.cast_analyticOrderNatAt hfin] at h
  split_ifs at h ⊢ <;> simp at h <;> (try norm_cast at h) <;> omega

/-- Entire correction for the signed completed product when the `+1` eigenspace contains
all invariant vectors. It is written without division by `s`. -/
noncomputable def gammaCorrection (m a b : ℕ) (s : ℂ) : ℂ :=
  inverseGammaR 0 s ^ (a - m) * (inverseGammaR 2 s / (2 * (Real.pi : ℂ))) ^ m *
    inverseGammaR 1 s ^ b

theorem differentiable_gammaCorrection (m a b : ℕ) :
    Differentiable ℂ (gammaCorrection m a b) :=
  (((differentiable_inverseGammaR 0).pow (a - m)).mul
    (((differentiable_inverseGammaR 2).div_const _).pow m)).mul
      ((differentiable_inverseGammaR 1).pow b)

theorem gammaCorrection_on_right {m a b : ℕ} (hm : m ≤ a) {s : ℂ} (hs : 0 < s.re) :
    gammaCorrection m a b s = (s ^ m * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b)⁻¹ ∧
      gammaCorrection m a b s ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have step : inverseGammaR 2 s / (2 * (Real.pi : ℂ)) = (s * Gammaℝ s)⁻¹ := by
    rw [inverseGammaR, Gammaℝ_add_two hs0]
    field_simp
  have heq : gammaCorrection m a b s = (s ^ m * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b)⁻¹ := by
    rw [gammaCorrection, step]
    simp only [inverseGammaR, add_zero, mul_inv, mul_pow, ← inv_pow]
    calc
      _ = s⁻¹ ^ m * ((s.Gammaℝ)⁻¹ ^ (a - m) * (s.Gammaℝ)⁻¹ ^ m) *
          ((s + 1).Gammaℝ)⁻¹ ^ b := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [heq]
  exact ⟨rfl, inv_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ h1))
    (pow_ne_zero _ h2))⟩

end Shtukas.FrontB
