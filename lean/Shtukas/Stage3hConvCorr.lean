module

public import Shtukas.Stage3hConvProfile
public import Shtukas.Stage3hLandau

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The exact centered read of the convolved profile

For label weights `g τ` supported in `[0, Y]`, the prime-power correlation minus the uniform
baseline of the convolved profile is
`∫∫_{u' < u} ∑_{c,τ} g_τ(u) g_{cτ}(u') J_c(u - u') du du'`.
Only the forward prime delays contribute; the baseline contributes both orders.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Tier1
open Shtukas.Stage3e (harm G₀ ray centered)

/-! ### Integrability on boxes -/

section Boxes

/-- The square `[0, Y]²`. -/
def box (Y : ℝ) : Set (ℝ × ℝ) := Icc 0 Y ×ˢ Icc 0 Y

theorem measurableSet_box (Y : ℝ) : MeasurableSet (box Y) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem volume_box_ne_top (Y : ℝ) : (volume : Measure (ℝ × ℝ)) (box Y) ≠ ⊤ := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

theorem integrable_of_abs_le_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {Y C : ℝ}
    (h : ∀ z, |f z| ≤ (box Y).indicator (fun _ => C) z) : Integrable f :=
  integrable_of_abs_le_indicator hf.aestronglyMeasurable (measurableSet_box Y)
    (volume_box_ne_top Y) h

end Boxes

/-! ### The finite form of the prime sum -/

section Finite

/-- The coefficient `log p / p^{j/2}` restricted to primes `p > K` and `j ≥ 1`. -/
def coef (K p j : ℕ) : ℝ :=
  if p.Prime ∧ K < p ∧ 1 ≤ j then Real.log p / (p : ℝ) ^ ((j : ℝ) / 2) else 0

theorem abs_coef_le (K p j : ℕ) : |coef K p j| ≤ Real.log p := by
  unfold coef
  split_ifs with h
  · rw [abs_of_nonneg (div_nonneg (log_nonneg_nat p) (by positivity))]
    exact div_le_self (log_nonneg_nat p)
      (Real.one_le_rpow (by exact_mod_cast h.1.one_lt.le) (by positivity))
  · simp [log_nonneg_nat]

theorem primeSum_eq_finite {β : ℝ} (hβ : 0 < β) (K : ℕ) (a : ℕ → ℕ → ℝ) {x : ℝ} {P J : ℕ}
    (hP : x + β ≤ Real.log P) (hJ : x + β ≤ J * Real.log 2) :
    primeSum β K a x = ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range J,
      coef K p j * (a p j * overlap β (x - j * Real.log p)) := by
  rw [primeSum_eq, tsum_eq_sum (s := Finset.range P ×ˢ Finset.range J), Finset.sum_product]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    unfold psTerm coef
    split_ifs with h
    · rw [log_div_rpow_half h.1.pos]; unfold delay; ring
    · ring
  · intro pj hpj
    by_cases hc : pj.1.Prime ∧ K < pj.1 ∧ 1 ≤ pj.2
    · refine psTerm_eq_zero_of_far hβ a ?_
      rw [Finset.mem_product, not_and_or, Finset.mem_range, Finset.mem_range, not_lt, not_lt]
        at hpj
      have hlogp : Real.log pj.1 ≤ delay pj := by
        unfold delay
        have : (1 : ℝ) ≤ pj.2 := by exact_mod_cast hc.2.2
        nlinarith [log_nonneg_nat pj.1]
      rcases hpj with h | h
      · have : Real.log P ≤ Real.log pj.1 := by
          rcases Nat.eq_zero_or_pos P with h0 | h0
          · rw [h0]; simp [log_nonneg_nat]
          · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)
        linarith
      · have : (J : ℝ) * Real.log 2 ≤ delay pj := by
          unfold delay
          exact mul_le_mul (by exact_mod_cast h)
            (Real.log_le_log (by norm_num) (by exact_mod_cast hc.1.two_le))
            (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
        linarith
    · unfold psTerm; rw [ite_eq_right hc]

/-- A bound for the prime sum on `x ≤ X` from its finite form. -/
theorem abs_primeSum_le {β : ℝ} (hβ : 0 < β) (K : ℕ) {a : ℕ → ℕ → ℝ}
    (ha : ∀ p j, |a p j| ≤ 1) {x : ℝ} {P J : ℕ}
    (hP : x + β ≤ Real.log P) (hJ : x + β ≤ J * Real.log 2) :
    |primeSum β K a x| ≤ ∑ p ∈ Finset.range P, ∑ _j ∈ Finset.range J, Real.log p := by
  rw [primeSum_eq_finite hβ K a hP hJ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := abs_coef_le K p j
  have h2 := ha p j
  have h3 : |overlap β (x - j * Real.log p)| ≤ 1 := by
    rw [abs_of_nonneg (overlap_nonneg _)]; exact overlap_le_one _
  have h4 : |a p j| * |overlap β (x - j * Real.log p)| ≤ 1 := by
    nlinarith [abs_nonneg (a p j), abs_nonneg (overlap β (x - j * Real.log p))]
  nlinarith [abs_nonneg (coef K p j), abs_nonneg (a p j * overlap β (x - j * Real.log p)),
    abs_mul (a p j) (overlap β (x - j * Real.log p))]

end Finite

/-! ### Pairwise correlation of convolved profiles -/

section Pairwise

variable {G : Type} [Group G] [Fintype G] {β Y ε : ℝ} {g : G → ℝ → ℝ}
  (hg : ∀ τ, ConvAdmissible Y ε (g τ)) (hε : 0 ≤ ε) (hβ1 : β < 1)
include hg hε

omit [Group G] [Fintype G] in
theorem abs_gg_le (τ σ : G) (z : ℝ × ℝ) :
    |g τ z.1 * g σ z.2| ≤ (box Y).indicator (fun _ => (4 : ℝ)) z := by
  by_cases hz : z ∈ box Y
  · rw [indicator_of_mem hz, abs_mul]
    have h1 := (hg τ).abs_le hε z.1
    have h2 := (hg σ).abs_le hε z.2
    rw [indicator_of_mem hz.1] at h1
    rw [indicator_of_mem hz.2] at h2
    nlinarith [abs_nonneg (g τ z.1), abs_nonneg (g σ z.2)]
  · rw [indicator_of_notMem hz]
    simp only [box, mem_prod, not_and_or] at hz
    rcases hz with h | h
    · rw [(hg τ).supp _ h]; simp
    · rw [(hg σ).supp _ h]; simp

omit [Group G] [Fintype G] in
/-- Integrability of `g_τ(z₁) g_σ(z₂) h(z)` for `h` bounded on the box. -/
theorem integrable_gg (τ σ : G) {h : ℝ × ℝ → ℝ} (hm : Measurable h) {M : ℝ}
    (hb : ∀ z ∈ box Y, |h z| ≤ M) : Integrable fun z : ℝ × ℝ => g τ z.1 * g σ z.2 * h z := by
  refine integrable_of_abs_le_box (Y := Y) (C := 4 * M)
    ((((hg τ).meas.comp measurable_fst).mul ((hg σ).meas.comp measurable_snd)).mul hm) fun z => ?_
  have h1 := abs_gg_le hg hε τ σ z
  by_cases hz : z ∈ box Y
  · rw [indicator_of_mem hz] at h1 ⊢
    rw [abs_mul]
    exact mul_le_mul h1 (hb z hz) (abs_nonneg _) (by norm_num)
  · rw [indicator_of_notMem hz] at h1 ⊢
    rw [abs_mul]
    have : |g τ z.1 * g σ z.2| = 0 := le_antisymm h1 (abs_nonneg _)
    rw [this, zero_mul]

omit [Group G] [Fintype G] in
include hβ1 in
/-- **Pairwise correlation.** -/
theorem corr_convF (τ σ : G) (v : ℝ) :
    ∫ t, convF β Y (g τ) t * convF β Y (g σ) (t + v) =
      ∫ z : ℝ × ℝ, g τ z.1 * g σ z.2 * overlap β (v + z.2 - z.1) := by
  have h1 : ∀ t, convF β Y (g τ) t * convF β Y (g σ) (t + v) =
      ∫ z : ℝ × ℝ, (bump β (t - Y + z.1) * g τ z.1) * (bump β (t + v - Y + z.2) * g σ z.2) := by
    intro t
    unfold convF
    rw [Measure.volume_eq_prod]
    exact (integral_prod_mul (fun u => bump β (t - Y + u) * g τ u)
      (fun u => bump β (t + v - Y + u) * g σ u)).symm
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (t : ℝ) (z : ℝ × ℝ) =>
      (bump β (t - Y + z.1) * g τ z.1) * (bump β (t + v - Y + z.2) * g σ z.2))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    refine integrable_of_abs_le_indicator (s := Icc 0 (Y + 1) ×ˢ box Y) (C := 4)
      ?_ (measurableSet_Icc.prod (measurableSet_box Y)) ?_ fun w => ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [Function.uncurry_def]
      refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
      · exact measurable_bump.comp ((measurable_fst.sub_const Y).add
          (measurable_fst.comp measurable_snd))
      · exact (hg τ).meas.comp (measurable_fst.comp measurable_snd)
      · exact measurable_bump.comp (((measurable_fst.add_const v).sub_const Y).add
          (measurable_snd.comp measurable_snd))
      · exact (hg σ).meas.comp (measurable_snd.comp measurable_snd)
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (volume_box_ne_top Y)
    · simp only [Function.uncurry_def]
      have hgg := abs_gg_le hg hε τ σ w.2
      by_cases hw : w ∈ Icc 0 (Y + 1) ×ˢ box Y
      · rw [indicator_of_mem hw]
        rw [indicator_of_mem hw.2] at hgg
        have e : (bump β (w.1 - Y + w.2.1) * g τ w.2.1) * (bump β (w.1 + v - Y + w.2.2) * g σ w.2.2)
            = (bump β (w.1 - Y + w.2.1) * bump β (w.1 + v - Y + w.2.2)) *
              (g τ w.2.1 * g σ w.2.2) := by ring
        rw [e, abs_mul]
        have hb : |bump β (w.1 - Y + w.2.1) * bump β (w.1 + v - Y + w.2.2)| ≤ 1 := by
          rw [abs_mul]
          nlinarith [abs_bump_le' (β := β) (w.1 - Y + w.2.1), abs_bump_le' (β := β) (w.1 + v - Y + w.2.2),
            abs_nonneg (bump β (w.1 - Y + w.2.1)), abs_nonneg (bump β (w.1 + v - Y + w.2.2))]
        nlinarith [abs_nonneg (bump β (w.1 - Y + w.2.1) * bump β (w.1 + v - Y + w.2.2)),
          abs_nonneg (g τ w.2.1 * g σ w.2.2)]
      · rw [indicator_of_notMem hw]
        rw [mem_prod, not_and_or] at hw
        rcases hw with h | h
        · by_cases hz : w.2 ∈ box Y
          · have hb0 : bump β (w.1 - Y + w.2.1) = 0 := bump_of_not_mem fun hm => h
              ⟨by linarith [hm.1, hz.1.2], by linarith [hm.2, hz.1.1]⟩
            rw [hb0]; simp
          · rw [indicator_of_notMem hz] at hgg
            have : g τ w.2.1 * g σ w.2.2 = 0 := abs_nonpos_iff.mp hgg
            have e : (bump β (w.1 - Y + w.2.1) * g τ w.2.1) *
                (bump β (w.1 + v - Y + w.2.2) * g σ w.2.2) =
                (bump β (w.1 - Y + w.2.1) * bump β (w.1 + v - Y + w.2.2)) *
                  (g τ w.2.1 * g σ w.2.2) := by ring
            rw [e, this]; simp
        · rw [indicator_of_notMem h] at hgg
          have : g τ w.2.1 * g σ w.2.2 = 0 := abs_nonpos_iff.mp hgg
          have e : (bump β (w.1 - Y + w.2.1) * g τ w.2.1) *
              (bump β (w.1 + v - Y + w.2.2) * g σ w.2.2) =
              (bump β (w.1 - Y + w.2.1) * bump β (w.1 + v - Y + w.2.2)) *
                (g τ w.2.1 * g σ w.2.2) := by ring
          rw [e, this]; simp
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : ∀ t, (bump β (t - Y + z.1) * g τ z.1) * (bump β (t + v - Y + z.2) * g σ z.2) =
      (g τ z.1 * g σ z.2) * (bump β (t + (z.1 - Y)) *
        bump β (t + (z.1 - Y) + (v + z.2 - z.1))) := by
    intro t
    rw [show t - Y + z.1 = t + (z.1 - Y) by ring,
      show t + v - Y + z.2 = t + (z.1 - Y) + (v + z.2 - z.1) by ring]
    ring
  simp only [e]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun t => bump β t * bump β (t + (v + z.2 - z.1))) (z.1 - Y)]
  rfl

end Pairwise

/-! ### The prime-power correlation of the convolved profile -/

section Corr

/-- Window sizes for the finite forms. -/
def Pw (Y : ℝ) : ℕ := ⌈Real.exp (Y + 2)⌉₊

/-- Window sizes for the finite forms. -/
def Jw (Y : ℝ) : ℕ := ⌈(Y + 2) / Real.log 2⌉₊

theorem log_Pw (Y : ℝ) : Y + 2 ≤ Real.log (Pw Y) := by
  rw [← Real.log_exp (Y + 2)]
  exact Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)

theorem Jw_spec (Y : ℝ) : Y + 2 ≤ Jw Y * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Nat.le_ceil ((Y + 2) / Real.log 2)
  rwa [div_le_iff₀ hl] at h

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {β Y ε : ℝ} {g : G → ℝ → ℝ}
  (hg : ∀ τ, ConvAdmissible Y ε (g τ)) (hε : 0 ≤ ε) (hβ : 0 < β) (hβ1 : β < 1)

include hg hε hβ hβ1 in
/-- **The correlation of the convolved profile** as a double integral against the prime sums. -/
theorem primePowerCorr_convF (sh : ℕ → G → ℝ) (K : ℕ) :
    primePowerCorr sh K (fun τ => convF β Y (g τ)) =
      ∫ z : ℝ × ℝ, ∑ c, ∑ τ, g τ z.1 * g (c * τ) z.2 *
        primeSum β K (fun p j => powerMassRe sh p j c) (z.1 - z.2) := by
  have hsupp : ∀ τ t, t ∉ Ioc (-1 : ℝ) (Y + 1) → convF β Y (g τ) t = 0 := fun τ t ht =>
    convF_eq_zero (hg τ) fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have hP : Real.exp (Y + 1 - -1) ≤ (Pw Y : ℝ) := by
    rw [show Y + 1 - -1 = Y + 2 by ring]; exact Nat.le_ceil _
  have hJ : Y + 1 - -1 ≤ (Jw Y : ℝ) * Real.log 2 := by
    rw [show Y + 1 - -1 = Y + 2 by ring]; exact Jw_spec Y
  rw [primePowerCorr_eq_finset hsupp hP hJ]
  simp_rw [corr_convF hg hε hβ1]
  have hf : ∀ (p j : ℕ) (c τ : G), Integrable fun z : ℝ × ℝ =>
      g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) := fun p j c τ =>
    integrable_gg hg hε τ (c * τ) (h := fun z => overlap β (j * Real.log p + z.2 - z.1))
      (measurable_overlap.comp (by fun_prop)) (M := 1)
      (fun z _ => by rw [abs_of_nonneg (overlap_nonneg _)]; exact overlap_le_one _)
  have hτ : ∀ (p j : ℕ) (c : G), Integrable fun z : ℝ × ℝ =>
      ∑ τ, g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) :=
    fun p j c => integrable_finsetSum _ fun τ _ => hf p j c τ
  have hc : ∀ p j : ℕ, Integrable fun z : ℝ × ℝ =>
      ∑ c, powerMassRe sh p j c *
        ∑ τ, g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) :=
    fun p j => integrable_finsetSum _ fun c _ => (hτ p j c).const_mul _
  have hj : ∀ p : ℕ, Integrable fun z : ℝ × ℝ => ∑ j ∈ Finset.range (Jw Y), coef K p j *
      ∑ c, powerMassRe sh p j c *
        ∑ τ, g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) :=
    fun p => integrable_finsetSum _ fun j _ => (hc p j).const_mul _
  have hpt : ∀ z : ℝ × ℝ, ∑ c, ∑ τ, g τ z.1 * g (c * τ) z.2 *
      primeSum β K (fun p j => powerMassRe sh p j c) (z.1 - z.2) =
      ∑ p ∈ Finset.range (Pw Y), ∑ j ∈ Finset.range (Jw Y), coef K p j *
        ∑ c, powerMassRe sh p j c *
          ∑ τ, g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) := by
    intro z
    by_cases hz : z ∈ box Y
    · have hx1 : z.1 - z.2 + β ≤ Real.log (Pw Y) := by
        linarith [log_Pw Y, hz.1.2, hz.2.1]
      have hx2 : z.1 - z.2 + β ≤ (Jw Y : ℝ) * Real.log 2 := by
        linarith [Jw_spec Y, hz.1.2, hz.2.1]
      simp_rw [primeSum_eq_finite hβ K _ hx1 hx2, Finset.mul_sum]
      have e : ∀ (p j : ℕ), overlap β (z.1 - z.2 - j * Real.log p) =
          overlap β (j * Real.log p + z.2 - z.1) := fun p j => by
        rw [← overlap_neg]; congr 1; ring
      simp_rw [e]
      refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
      refine (Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans ?_
      refine Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm.trans ?_
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun τ _ => ?_
      ring
    · have h0 : ∀ τ σ : G, g τ z.1 * g σ z.2 = 0 := fun τ σ => by
        have := abs_gg_le hg hε τ σ z
        rw [indicator_of_notMem hz] at this
        exact abs_nonpos_iff.mp this
      simp [h0]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun p _ => hj p]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun j _ => (hc p j).const_mul _]
  split_ifs with hp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun c _ => (hτ p j c).const_mul _]
    have hint : ∀ c, ∫ z : ℝ × ℝ, powerMassRe sh p j c *
        ∑ τ, g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) =
        powerMassRe sh p j c *
          ∑ τ, ∫ z : ℝ × ℝ, g τ z.1 * g (c * τ) z.2 * overlap β (j * Real.log p + z.2 - z.1) :=
      fun c => by rw [integral_const_mul, integral_finsetSum _ fun τ _ => hf p j c τ]
    simp_rw [hint]
    split_ifs with hj'
    · unfold coef; rw [ite_eq_left ⟨hp.1, hp.2, hj'⟩]
    · unfold coef; rw [ite_eq_right fun h => hj' h.2.2, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold coef
    rw [ite_eq_right fun h => hp ⟨h.1, h.2.1⟩]
    simp

end Corr

/-! ### Symmetrization on the square -/

section Symm

/-- The diagonal of the plane is null. -/
theorem ae_fst_ne_snd : ∀ᵐ z : ℝ × ℝ, z.1 ≠ z.2 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h : ∀ x : ℝ, (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = {x} := fun x => by
    ext y; simp [eq_comm]
  simp [h]

theorem integrable_ff {f : ℝ → ℝ} (hf : Measurable f) {Y B : ℝ}
    (hfB : ∀ u, |f u| ≤ (Icc 0 Y).indicator (fun _ => B) u) {h : ℝ × ℝ → ℝ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ z ∈ box Y, |h z| ≤ M) :
    Integrable fun z : ℝ × ℝ => f z.1 * f z.2 * h z := by
  refine integrable_of_abs_le_box (((hf.comp measurable_fst).mul (hf.comp measurable_snd)).mul hh)
    (Y := Y) (C := B * B * M) fun z => ?_
  by_cases hz : z ∈ box Y
  · rw [indicator_of_mem hz, abs_mul, abs_mul]
    have h1 := hfB z.1
    have h2 := hfB z.2
    rw [indicator_of_mem hz.1] at h1
    rw [indicator_of_mem hz.2] at h2
    have hB : 0 ≤ B := (abs_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hB) (hM z hz) (abs_nonneg _)
      (mul_nonneg hB hB)
  · rw [indicator_of_notMem hz]
    simp only [box, mem_prod, not_and_or] at hz
    rcases hz with h | h
    · have h1 := hfB z.1
      rw [indicator_of_notMem h] at h1
      rw [abs_nonpos_iff.mp h1]; simp
    · have h2 := hfB z.2
      rw [indicator_of_notMem h] at h2
      rw [abs_nonpos_iff.mp h2]; simp

/-- **Symmetrization.** For a product weight `f(z₁) f(z₂)`, a kernel in `z₁ - z₂` may be
replaced by its even part on the forward region `z₂ < z₁`. -/
theorem integral_sym {f : ℝ → ℝ} (hf : Measurable f) {Y B : ℝ}
    (hfB : ∀ u, |f u| ≤ (Icc 0 Y).indicator (fun _ => B) u) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ x ∈ Icc (-Y) Y, |φ x| ≤ M) :
    ∫ z : ℝ × ℝ, f z.1 * f z.2 * φ (z.1 - z.2) =
      ∫ z : ℝ × ℝ, f z.1 * f z.2 *
        (if z.2 < z.1 then φ (z.1 - z.2) + φ (z.2 - z.1) else 0) := by
  have hbox : ∀ z ∈ box Y, z.1 - z.2 ∈ Icc (-Y) Y ∧ z.2 - z.1 ∈ Icc (-Y) Y := fun z hz =>
    ⟨⟨by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩,
     ⟨by linarith [hz.1.2, hz.2.1], by linarith [hz.1.1, hz.2.2]⟩⟩
  have hm1 : Measurable fun z : ℝ × ℝ => φ (z.1 - z.2) :=
    hφ.comp (measurable_fst.sub measurable_snd)
  have hm2 : Measurable fun z : ℝ × ℝ => φ (z.2 - z.1) :=
    hφ.comp (measurable_snd.sub measurable_fst)
  have hlt : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have hgt : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} := measurableSet_lt measurable_fst measurable_snd
  have iA : Integrable fun z : ℝ × ℝ => f z.1 * f z.2 * (if z.2 < z.1 then φ (z.1 - z.2) else 0) :=
    integrable_ff hf hfB (Measurable.ite hlt hm1 measurable_const) (M := M) fun z hz => by
      split_ifs
      · exact hM _ (hbox z hz).1
      · rw [abs_zero]; exact (abs_nonneg _).trans (hM _ (hbox z hz).1)
  have iA' : Integrable fun z : ℝ × ℝ => f z.1 * f z.2 *
      (if z.2 < z.1 then φ (z.2 - z.1) else 0) :=
    integrable_ff hf hfB (Measurable.ite hlt hm2 measurable_const) (M := M) fun z hz => by
      split_ifs
      · exact hM _ (hbox z hz).2
      · rw [abs_zero]; exact (abs_nonneg _).trans (hM _ (hbox z hz).1)
  have iB : Integrable fun z : ℝ × ℝ => f z.1 * f z.2 * (if z.1 < z.2 then φ (z.1 - z.2) else 0) :=
    integrable_ff hf hfB (Measurable.ite hgt hm1 measurable_const) (M := M) fun z hz => by
      split_ifs
      · exact hM _ (hbox z hz).1
      · rw [abs_zero]; exact (abs_nonneg _).trans (hM _ (hbox z hz).1)
  have hsplit : ∫ z : ℝ × ℝ, f z.1 * f z.2 * φ (z.1 - z.2) =
      ∫ z : ℝ × ℝ, (f z.1 * f z.2 * (if z.2 < z.1 then φ (z.1 - z.2) else 0) +
        f z.1 * f z.2 * (if z.1 < z.2 then φ (z.1 - z.2) else 0)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_fst_ne_snd] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
  have hswap := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun z : ℝ × ℝ => f z.1 * f z.2 * (if z.2 < z.1 then φ (z.2 - z.1) else 0))
  simp only [Prod.fst_swap, Prod.snd_swap] at hswap
  rw [← Measure.volume_eq_prod] at hswap
  have hB : ∫ z : ℝ × ℝ, f z.1 * f z.2 * (if z.1 < z.2 then φ (z.1 - z.2) else 0) =
      ∫ z : ℝ × ℝ, f z.1 * f z.2 * (if z.2 < z.1 then φ (z.2 - z.1) else 0) := by
    rw [← hswap]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring
  rw [hsplit, integral_add iA iB, hB, ← integral_add iA iA']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  split_ifs <;> ring

end Symm

/-! ### The uniform baseline of the convolved profile -/

section Baseline

theorem integral_exp_half_mul_bump_shift {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∫ t, Real.exp (t / 2) * bump β (t + a) = Real.exp (-(a / 2)) * β := by
  have e : ∀ t, Real.exp (t / 2) * bump β (t + a) =
      Real.exp (-(a / 2)) * (Real.exp ((t + a) / 2) * bump β (t + a)) := by
    intro t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun t => Real.exp (t / 2) * bump β t) a,
    integral_exp_half_mul_bump hβ]

theorem integral_exp_neg_half_mul_bump_shift {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∫ t, Real.exp (-(t / 2)) * bump β (t + a) = Real.exp (a / 2) * (1 - Real.exp (-β)) := by
  have e : ∀ t, Real.exp (-(t / 2)) * bump β (t + a) =
      Real.exp (a / 2) * (Real.exp (-((t + a) / 2)) * bump β (t + a)) := by
    intro t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun t => Real.exp (-(t / 2)) * bump β t) a,
    integral_exp_neg_half_mul_bump hβ]

variable {β Y ε : ℝ}

theorem ConvAdmissible.integrable_mul' {g : ℝ → ℝ} (hg : ConvAdmissible Y ε g) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ u ∈ Icc 0 Y, |f u| ≤ B) :
    Integrable fun u => g u * f u := by
  refine integrable_of_abs_le_indicator (s := Icc 0 Y) (hg.meas.mul hf).aestronglyMeasurable
    measurableSet_Icc (by simp) (C := 2 * B) fun u => ?_
  by_cases hu : u ∈ Icc 0 Y
  · rw [indicator_of_mem hu, abs_mul]
    have h1 := hg.abs_le hε u
    rw [indicator_of_mem hu] at h1
    exact mul_le_mul h1 (hB u hu) (abs_nonneg _) (by norm_num)
  · rw [indicator_of_notMem hu, hg.supp u hu]; simp

/-- Fubini for a weight against the convolved profile. -/
theorem integral_mul_convF {g : ℝ → ℝ} (hg : ConvAdmissible Y ε g) (hε : 0 ≤ ε) (hβ1 : β < 1)
    {w : ℝ → ℝ} (hw : Measurable w) {B : ℝ} (hB : ∀ t ∈ Icc (-1) (Y + 1), |w t| ≤ B) :
    ∫ t, w t * convF β Y g t = ∫ u, g u * ∫ t, w t * bump β (t - Y + u) := by
  unfold convF
  simp_rw [← integral_const_mul]
  have hint : Integrable (Function.uncurry fun (t u : ℝ) => w t * (bump β (t - Y + u) * g u))
      ((volume : Measure ℝ).prod volume) := by
    refine integrable_of_abs_le_indicator (s := Icc (-1) (Y + 1) ×ˢ Icc 0 Y) (C := B * 2) ?_
      (measurableSet_Icc.prod measurableSet_Icc) ?_ fun w' => ?_
    · refine Measurable.aestronglyMeasurable ?_
      simp only [Function.uncurry_def]
      exact (hw.comp measurable_fst).mul ((measurable_bump.comp
        ((measurable_fst.sub_const Y).add measurable_snd)).mul (hg.meas.comp measurable_snd))
    · rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp) (by simp)
    · simp only [Function.uncurry_def]
      by_cases hw' : w' ∈ Icc (-1) (Y + 1) ×ˢ Icc 0 Y
      · rw [indicator_of_mem hw', abs_mul, abs_mul]
        have h1 := hB _ hw'.1
        have h2 := abs_bump_le' (β := β) (w'.1 - Y + w'.2)
        have h3 := hg.abs_le hε w'.2
        rw [indicator_of_mem hw'.2] at h3
        have hB0 : 0 ≤ B := (abs_nonneg _).trans h1
        calc |w w'.1| * (|bump β (w'.1 - Y + w'.2)| * |g w'.2|) ≤ B * (1 * 2) := by gcongr
          _ = B * 2 := by ring
      · rw [indicator_of_notMem hw']
        rw [mem_prod, not_and_or] at hw'
        rcases hw' with h | h
        · by_cases hu : w'.2 ∈ Icc 0 Y
          · rw [bump_of_not_mem fun hm => h ⟨by linarith [hm.1, hu.2],
              by linarith [hm.2, hu.1]⟩]
            simp
          · rw [hg.supp _ hu]; simp
        · rw [hg.supp _ h]; simp
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  ring

variable {G : Type} [Fintype G] {g : G → ℝ → ℝ}
  (hg : ∀ τ, ConvAdmissible Y ε (g τ)) (hε : 0 ≤ ε) (hβ : 0 < β) (hβ1 : β < 1)
include hg hε hβ hβ1

theorem expMassPlus_convF :
    expMassPlus (fun τ => convF β Y (g τ)) =
      β * Real.exp (Y / 2) * ∫ u, (∑ τ, g τ u) * Real.exp (-(u / 2)) := by
  unfold expMassPlus
  have h : ∀ τ, ∫ t, Real.exp (t / 2) * convF β Y (g τ) t =
      ∫ u, β * Real.exp (Y / 2) * (g τ u * Real.exp (-(u / 2))) := by
    intro τ
    rw [integral_mul_convF (hg τ) hε hβ1 (by fun_prop) (B := Real.exp ((Y + 1) / 2))
      fun t ht => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [ht.2])]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    simp_rw [show ∀ t : ℝ, t - Y + u = t + (u - Y) from fun t => by ring]
    rw [integral_exp_half_mul_bump_shift hβ, show -((u - Y) / 2) = Y / 2 + -(u / 2) by ring,
      Real.exp_add]
    ring
  simp_rw [h]
  rw [← integral_finsetSum _ fun τ _ => ((hg τ).integrable_mul' hε (by fun_prop)
    (B := 1) fun u hu => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hu.1])).const_mul _,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [Finset.sum_mul, Finset.mul_sum]

theorem expMassMinus_convF :
    expMassMinus (fun τ => convF β Y (g τ)) =
      (1 - Real.exp (-β)) * Real.exp (-(Y / 2)) * ∫ u, (∑ τ, g τ u) * Real.exp (u / 2) := by
  unfold expMassMinus
  have h : ∀ τ, ∫ t, Real.exp (-(t / 2)) * convF β Y (g τ) t =
      ∫ u, (1 - Real.exp (-β)) * Real.exp (-(Y / 2)) * (g τ u * Real.exp (u / 2)) := by
    intro τ
    rw [integral_mul_convF (hg τ) hε hβ1 (by fun_prop) (B := Real.exp 1)
      fun t ht => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [ht.1])]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    simp_rw [show ∀ t : ℝ, t - Y + u = t + (u - Y) from fun t => by ring]
    rw [integral_exp_neg_half_mul_bump_shift hβ, show (u - Y) / 2 = -(Y / 2) + u / 2 by ring,
      Real.exp_add]
    ring
  simp_rw [h]
  rw [← integral_finsetSum _ fun τ _ => ((hg τ).integrable_mul' hε (by fun_prop)
    (B := Real.exp (Y / 2)) fun u hu => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [hu.2])).const_mul _,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [Finset.sum_mul, Finset.mul_sum]

omit hβ hβ1 in
theorem abs_sum_g_le (u : ℝ) :
    |∑ τ, g τ u| ≤ (Icc 0 Y).indicator (fun _ => 2 * (Fintype.card G : ℝ)) u := by
  by_cases hu : u ∈ Icc 0 Y
  · rw [indicator_of_mem hu]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ τ, |g τ u| ≤ ∑ _τ : G, (2 : ℝ) := Finset.sum_le_sum fun τ _ => by
          have h := (hg τ).abs_le hε u
          rwa [indicator_of_mem hu] at h
      _ = 2 * (Fintype.card G : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · rw [indicator_of_notMem hu, Finset.sum_eq_zero fun τ _ => (hg τ).supp u hu]; simp

theorem uniformBaseline_convF :
    uniformBaseline (fun τ => convF β Y (g τ)) = B0 β / Fintype.card G *
      ∫ z : ℝ × ℝ, (∑ τ, g τ z.1) * (∑ τ, g τ z.2) * Real.exp (-(z.1 - z.2) / 2) := by
  unfold uniformBaseline
  rw [expMassPlus_convF hg hε hβ hβ1, expMassMinus_convF hg hε hβ hβ1]
  have hprod : ∫ z : ℝ × ℝ, (∑ τ, g τ z.1) * (∑ τ, g τ z.2) * Real.exp (-(z.1 - z.2) / 2) =
      (∫ u, (∑ τ, g τ u) * Real.exp (-(u / 2))) * ∫ u, (∑ τ, g τ u) * Real.exp (u / 2) := by
    rw [Measure.volume_eq_prod, ← integral_prod_mul (fun u => (∑ τ, g τ u) * Real.exp (-(u / 2)))
      (fun u => (∑ τ, g τ u) * Real.exp (u / 2))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [show -(z.1 - z.2) / 2 = -(z.1 / 2) + z.2 / 2 by ring, Real.exp_add]
    ring
  rw [hprod]
  have hY : Real.exp (Y / 2) * Real.exp (-(Y / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold B0
  linear_combination (β * (1 - Real.exp (-β)) *
    (∫ u, (∑ τ, g τ u) * Real.exp (-(u / 2))) * (∫ u, (∑ τ, g τ u) * Real.exp (u / 2)) /
      (Fintype.card G : ℝ)) * hY

end Baseline

/-! ### The exact centered read -/

section Centered

variable {G : Type} [Group G] [Fintype G]

/-- The forward part `1_{x > 0} J_c(x)` of the centered profile. -/
def Jpos (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (c : G) (x : ℝ) : ℝ :=
  if 0 < x then Jfun β K sh c x else 0

theorem measurable_Jpos (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (c : G) :
    Measurable (Jpos β K sh c) :=
  Measurable.ite measurableSet_Ioi (measurable_Jfun β K sh c) measurable_const

/-- Reindexing `σ = c τ`. -/
theorem sum_sum_mul_right (f h : G → ℝ) :
    ∑ c, ∑ τ, f τ * h (c * τ) = (∑ τ, f τ) * ∑ σ, h σ := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight τ) h

variable [DecidableEq G] {β Y ε : ℝ} {g : G → ℝ → ℝ}
  (hg : ∀ τ, ConvAdmissible Y ε (g τ)) (hε : 0 ≤ ε) (hβ : 0 < β) (hβ1 : β < 1)
include hg hε hβ hβ1

/-- **The exact centered read** of the convolved profile. -/
theorem corr_sub_baseline_convF (sh : ℕ → G → ℝ) (K : ℕ)
    (hsh : ∀ p j c, |powerMassRe sh p j c| ≤ 1) (hβ2 : β ≤ 1 / 2) :
    primePowerCorr sh K (fun τ => convF β Y (g τ)) -
        uniformBaseline (fun τ => convF β Y (g τ)) =
      ∫ z : ℝ × ℝ, ∑ c, ∑ τ, g τ z.1 * g (c * τ) z.2 * Jpos β K sh c (z.1 - z.2) := by
  have hGm : Measurable fun u => ∑ τ, g τ u := Finset.measurable_sum _ fun τ _ => (hg τ).meas
  have hsym : ∫ z : ℝ × ℝ, (∑ τ, g τ z.1) * (∑ τ, g τ z.2) * Real.exp (-(z.1 - z.2) / 2) =
      ∫ z : ℝ × ℝ, (∑ τ, g τ z.1) * (∑ τ, g τ z.2) * (if z.2 < z.1 then
        Real.exp (-(z.1 - z.2) / 2) + Real.exp (-(z.2 - z.1) / 2) else 0) :=
    integral_sym hGm (abs_sum_g_le hg hε) (φ := fun x => Real.exp (-x / 2)) (by fun_prop)
      (M := Real.exp (Y / 2)) fun x hx => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by linarith [hx.1])
  rw [primePowerCorr_convF hg hε hβ hβ1, uniformBaseline_convF hg hε hβ hβ1, hsym]
  have hbox : ∀ z ∈ box Y, z.1 - z.2 + β ≤ Real.log (Pw Y) ∧
      z.1 - z.2 + β ≤ (Jw Y : ℝ) * Real.log 2 := fun z hz =>
    ⟨by linarith [log_Pw Y, hz.1.2, hz.2.1], by linarith [Jw_spec Y, hz.1.2, hz.2.1]⟩
  have i1 : Integrable fun z : ℝ × ℝ => ∑ c, ∑ τ, g τ z.1 * g (c * τ) z.2 *
      primeSum β K (fun p j => powerMassRe sh p j c) (z.1 - z.2) :=
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun τ _ =>
      integrable_gg hg hε τ (c * τ) ((measurable_primeSum _).comp
        (measurable_fst.sub measurable_snd)) fun z hz =>
        abs_primeSum_le hβ K (fun p j => hsh p j c) (hbox z hz).1 (hbox z hz).2
  have i2 : Integrable fun z : ℝ × ℝ => B0 β / Fintype.card G *
      ((∑ τ, g τ z.1) * (∑ τ, g τ z.2) * (if z.2 < z.1 then
        Real.exp (-(z.1 - z.2) / 2) + Real.exp (-(z.2 - z.1) / 2) else 0)) := by
    refine Integrable.const_mul (integrable_ff hGm (abs_sum_g_le hg hε)
      (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop)
        measurable_const) (M := 2 * Real.exp (Y / 2)) fun z hz => ?_) _
    have e1 : Real.exp (-(z.1 - z.2) / 2) ≤ Real.exp (Y / 2) :=
      Real.exp_le_exp.mpr (by linarith [hz.1.1, hz.2.2])
    have e2 : Real.exp (-(z.2 - z.1) / 2) ≤ Real.exp (Y / 2) :=
      Real.exp_le_exp.mpr (by linarith [hz.1.2, hz.2.1])
    split_ifs
    · rw [abs_of_pos (by positivity)]; linarith
    · rw [abs_zero]; positivity
  rw [← integral_const_mul, ← integral_sub i1 i2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  have key : ∀ T : ℝ, ∑ c, ∑ τ, g τ z.1 * g (c * τ) z.2 * T =
      (∑ τ, g τ z.1) * (∑ τ, g τ z.2) * T := fun T => by
    rw [← sum_sum_mul_right (fun τ => g τ z.1) (fun σ => g σ z.2), Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  by_cases h : z.2 < z.1
  · have hx : 0 < z.1 - z.2 := sub_pos.mpr h
    have e : ∀ c, Jpos β K sh c (z.1 - z.2) =
        primeSum β K (fun p j => powerMassRe sh p j c) (z.1 - z.2) -
          (B0 β / Fintype.card G * Real.exp ((z.1 - z.2) / 2) +
            B0 β / Fintype.card G * Real.exp (-(z.1 - z.2) / 2)) := fun c => by
      unfold Jpos Jfun centered qfun
      rw [ite_eq_left hx]; ring
    simp_rw [e, mul_sub, Finset.sum_sub_distrib]
    rw [key, ite_eq_left h, show -(z.2 - z.1) / 2 = (z.1 - z.2) / 2 by ring]
    ring
  · have hx : z.1 - z.2 + β ≤ Real.log 2 := by
      linarith [not_lt.mp h, log_two_gt]
    have e : ∀ c, Jpos β K sh c (z.1 - z.2) = 0 := fun c => by
      unfold Jpos; rw [ite_eq_right fun h' => h (sub_pos.mp h')]
    simp_rw [e, primeSum_eq_zero_of_lt hβ _ hx]
    rw [ite_eq_right h]
    simp

end Centered

end Shtukas.Stage3h
