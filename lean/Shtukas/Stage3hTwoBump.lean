module

public import Shtukas.Stage3hPrimeSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The two-bump shell profile

A bump `b₀` on label `1` at `0` and a bump `b₀` on label `c₀` at `x ≥ 0` form an admissible
`ShellProfile`. Its prime-power correlation is the delayed prime sum at `x`, its baseline is
`(B₀/N)(2 + e^{x/2} + e^{-x/2})` with `B₀ = β(1 - e^{-β})`, and its shell majorant is `O(1 + x)`.
The backward-shell bound therefore gives `q_{c₀}(x) ≤ C₂ (1 + x)` (Section 6).
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Tier1

/-! ### Variation lemmas -/

section Variation

theorem eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t => f t + g t) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, ⟨u, hu, hus⟩⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

theorem eVariationOn_sub_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t => f t - g t) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, ⟨u, hu, hus⟩⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sub_eq_add_neg, sub_eq_add_neg, ← edist_neg_neg (g (u (i + 1))) (g (u i))]
        exact edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-- A monotone function with values in `[a, b]` has variation at most `b - a`. -/
theorem eVariationOn_le_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ}
    (ha : ∀ t, a ≤ f t) (hb : ∀ t, f t ≤ b) (s : Set ℝ) :
    eVariationOn f s ≤ ENNReal.ofReal (b - a) := by
  refine iSup_le fun ⟨n, ⟨u, hu, _⟩⟩ => ?_
  have hd : ∀ i, 0 ≤ f (u (i + 1)) - f (u i) := fun i =>
    sub_nonneg.mpr (hf (hu (Nat.le_succ i)))
  have he : ∀ i, edist (f (u (i + 1))) (f (u i)) = ENNReal.ofReal (f (u (i + 1)) - f (u i)) :=
    fun i => by rw [edist_dist, Real.dist_eq, abs_of_nonneg (hd i)]
  simp only [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hd i), Finset.sum_range_sub (fun i => f (u i))]
  exact ENNReal.ofReal_le_ofReal (by linarith [ha (u 0), hb (u n)])

theorem eVariationOn_ite_le (P : Prop) [Decidable P] (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t => if P then f t else 0) s ≤ eVariationOn f s := by
  by_cases h : P
  · simp only [h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    rw [eVariationOn.constant_on (by
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩; rfl)]
    exact zero_le

end Variation

/-! ### The bump: right continuity and variation -/

section BumpVar

variable {β : ℝ}

/-- The monotone part `1_{[0,∞)}`. -/
def stepUp : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun _ => 1

/-- The monotone part removed from `stepUp` to obtain `b₀`. -/
def bumpTail (β : ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < β then 1 - Real.exp (-(t / 2)) else 1

theorem monotone_stepUp : Monotone stepUp := by
  intro a b hab
  unfold stepUp
  by_cases ha : a ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem ha, indicator_of_mem (show b ∈ Ici (0 : ℝ) from le_trans ha hab)]
  · rw [indicator_of_notMem ha]
    exact indicator_nonneg (fun _ _ => zero_le_one) b

theorem monotone_bumpTail (β : ℝ) : Monotone (bumpTail β) := by
  intro a b hab
  have e1 : Real.exp (-(b / 2)) ≤ Real.exp (-(a / 2)) := Real.exp_le_exp.mpr (by linarith)
  have e2 := Real.exp_pos (-(a / 2))
  unfold bumpTail
  rcases lt_or_ge b 0 with hb0 | hb0
  · have ha0 : a < 0 := lt_of_le_of_lt hab hb0
    simp [ha0, hb0]
  · have e3 : Real.exp (-(b / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    split_ifs <;> linarith

theorem stepUp_mem (t : ℝ) : 0 ≤ stepUp t ∧ stepUp t ≤ 1 := by
  unfold stepUp
  by_cases h : t ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem h]; norm_num
  · rw [indicator_of_notMem h]; norm_num

theorem bumpTail_mem (β t : ℝ) : 0 ≤ bumpTail β t ∧ bumpTail β t ≤ 1 := by
  unfold bumpTail
  have e := Real.exp_pos (-(t / 2))
  split_ifs with h0 h1
  · norm_num
  · have : Real.exp (-(t / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith
  · norm_num

theorem bump_eq_sub (t : ℝ) : bump β t = stepUp t - bumpTail β t := by
  unfold stepUp bumpTail
  by_cases h0 : t < 0
  · rw [bump_of_not_mem (fun h => by linarith [h.1]),
      indicator_of_notMem (show t ∉ Ici (0 : ℝ) from fun h => by linarith [mem_Ici.mp h])]
    simp [h0]
  · have h0' : t ∈ Ici (0 : ℝ) := not_lt.mp h0
    by_cases h1 : t < β
    · rw [bump_of_mem ⟨not_lt.mp h0, h1⟩, indicator_of_mem h0']
      simp [h0, h1]
    · rw [bump_of_not_mem (fun h => h1 h.2), indicator_of_mem h0']
      simp [h0, h1]

/-- The variation of a translate of `b₀` is at most `2`. -/
theorem eVariationOn_bump_shift (x : ℝ) (s : Set ℝ) :
    eVariationOn (fun t => bump β (t - x)) s ≤ ENNReal.ofReal 2 := by
  have h : (fun t => bump β (t - x)) = fun t => stepUp (t - x) - bumpTail β (t - x) :=
    funext fun t => bump_eq_sub (t - x)
  rw [h]
  refine (eVariationOn_sub_le _ _ s).trans ?_
  have h1 : eVariationOn (fun t => stepUp (t - x)) s ≤ ENNReal.ofReal (1 - 0) :=
    eVariationOn_le_of_monotone (fun a b hab => monotone_stepUp (by linarith))
      (fun t => (stepUp_mem _).1) (fun t => (stepUp_mem _).2) s
  have h2 : eVariationOn (fun t => bumpTail β (t - x)) s ≤ ENNReal.ofReal (1 - 0) :=
    eVariationOn_le_of_monotone (fun a b hab => monotone_bumpTail β (by linarith))
      (fun t => (bumpTail_mem β _).1) (fun t => (bumpTail_mem β _).2) s
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem continuousWithinAt_bump (t : ℝ) : ContinuousWithinAt (bump β) (Ici t) t := by
  rcases lt_or_ge t 0 with h0 | h0
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (bump_of_not_mem fun h => by linarith [h.1])
    filter_upwards [Ico_mem_nhdsGE h0] with s hs
    exact bump_of_not_mem fun h => by linarith [h.1, hs.2]
  · rcases lt_or_ge t β with h1 | h1
    · refine ((Real.continuous_exp.comp (continuous_id.div_const 2).neg).continuousWithinAt
        (s := Ici t) (x := t)).congr_of_eventuallyEq ?_ (bump_of_mem ⟨h0, h1⟩)
      filter_upwards [Ico_mem_nhdsGE h1] with s hs
      exact bump_of_mem ⟨le_trans h0 hs.1, hs.2⟩
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (bump_of_not_mem fun h => by linarith [h.2])
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact bump_of_not_mem fun h => by linarith [h.2, mem_Ici.mp hs]

theorem continuousWithinAt_bump_shift (x t : ℝ) :
    ContinuousWithinAt (fun s => bump β (s - x)) (Ici t) t := by
  have h : ContinuousWithinAt (fun s : ℝ => s - x) (Ici t) t :=
    (continuous_id.sub continuous_const).continuousWithinAt
  exact ContinuousWithinAt.comp (f := fun s : ℝ => s - x) (x := t)
    (continuousWithinAt_bump (β := β) (t - x)) h
    (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)

theorem bump_mul_far {w : ℝ} (hw : β ≤ w) (s : ℝ) : bump β s * bump β (s + w) = 0 := by
  by_cases hs : s ∈ Ico 0 β
  · rw [bump_of_not_mem (t := s + w) (fun h => by linarith [h.2, hs.1]), mul_zero]
  · rw [bump_of_not_mem hs, zero_mul]

theorem integral_exp_half_mul_bump (hβ : 0 < β) :
    ∫ t, Real.exp (t / 2) * bump β t = β := by
  have h : (fun t => Real.exp (t / 2) * bump β t) = (Ico 0 β).indicator fun _ => (1 : ℝ) := by
    funext t
    by_cases ht : t ∈ Ico 0 β
    · rw [bump_of_mem ht, indicator_of_mem ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [bump_of_not_mem ht, indicator_of_notMem ht, mul_zero]
  rw [h, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le hβ.le]
  simp

theorem integral_exp_neg_half_mul_bump (hβ : 0 < β) :
    ∫ t, Real.exp (-(t / 2)) * bump β t = 1 - Real.exp (-β) := by
  have h : (fun t => Real.exp (-(t / 2)) * bump β t) =
      (Ico 0 β).indicator fun t => Real.exp (-t) := by
    funext t
    by_cases ht : t ∈ Ico 0 β
    · rw [bump_of_mem ht, indicator_of_mem ht, ← Real.exp_add]; ring_nf
    · rw [bump_of_not_mem ht, indicator_of_notMem ht, mul_zero]
  rw [h, integral_indicator measurableSet_Ico, integral_Ico_exp_neg hβ.le]

theorem integrable_exp_half_mul_bump : Integrable fun t => Real.exp (t / 2) * bump β t := by
  have h : (fun t => Real.exp (t / 2) * bump β t) = (Ico 0 β).indicator fun _ => (1 : ℝ) := by
    funext t
    by_cases ht : t ∈ Ico 0 β
    · rw [bump_of_mem ht, indicator_of_mem ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [bump_of_not_mem ht, indicator_of_notMem ht, mul_zero]
  rw [h]
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

theorem integrable_exp_neg_half_mul_bump :
    Integrable fun t => Real.exp (-(t / 2)) * bump β t := by
  refine Integrable.mono' (integrable_exp_half_mul_bump (β := β))
    ((Real.continuous_exp.comp (continuous_id.div_const 2).neg).measurable.mul
      measurable_bump).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (bump_nonneg t))]
  by_cases ht : t ∈ Ico 0 β
  · rw [bump_of_mem ht]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.1]))
      (Real.exp_pos _).le
  · rw [bump_of_not_mem ht]; simp

end BumpVar

/-! ### The profile -/

section Profile

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The two-bump profile: `b₀` on label `1` at `0` and `b₀` on label `c₀` at `x`. -/
def twoBump (β x : ℝ) (c₀ : G) (τ : G) (t : ℝ) : ℝ :=
  (if τ = 1 then bump β t else 0) + (if τ = c₀ then bump β (t - x) else 0)

/-- The shell majorant of the two-bump profile. -/
def twoBumpA (x : ℝ) (ℓ : ℕ) : ℝ := if ℓ = 0 ∨ ⌊x⌋₊ ≤ ℓ then 6 else 0

variable {β x : ℝ}

omit [Fintype G] in
theorem twoBump_nonneg (c₀ τ : G) (t : ℝ) : 0 ≤ twoBump β x c₀ τ t := by
  unfold twoBump
  have h1 := bump_nonneg (β := β) t
  have h2 := bump_nonneg (β := β) (t - x)
  split_ifs <;> linarith

omit [Fintype G] in
theorem twoBump_le_two (c₀ τ : G) (t : ℝ) : twoBump β x c₀ τ t ≤ 2 := by
  unfold twoBump
  have h1 := bump_le_one (β := β) t
  have h2 := bump_le_one (β := β) (t - x)
  split_ifs <;> linarith

omit [Fintype G] in
theorem twoBump_eq_zero (c₀ τ : G) {t : ℝ}
    (h1 : t ∉ Ico 0 β) (h2 : t - x ∉ Ico 0 β) : twoBump β x c₀ τ t = 0 := by
  unfold twoBump
  rw [bump_of_not_mem h1, bump_of_not_mem h2]
  simp

/-- The two-bump profile as an admissible shell profile with `T = x + β`. -/
def twoBumpProfile (hβ : 0 < β) (hβ1 : β < 1) (hx : 0 ≤ x) (c₀ : G) :
    ShellProfile (G := G) (x + β) (⌊x⌋₊ + 2) where
  F := twoBump β x c₀
  A := twoBumpA x
  nonneg := twoBump_nonneg c₀
  support := by
    intro τ t ht
    have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    refine twoBump_eq_zero c₀ τ (fun h => ht ⟨?_, ?_⟩) (fun h => ht ⟨?_, ?_⟩)
    · push_cast; linarith [h.1]
    · linarith [h.2]
    · push_cast; linarith [h.1]
    · linarith [h.2]
  measurable := fun τ => by
    unfold twoBump
    refine Measurable.add ?_ ?_
    · split_ifs
      · exact measurable_bump
      · exact measurable_const
    · split_ifs
      · exact measurable_bump.comp (measurable_id.sub_const x)
      · exact measurable_const
  right_cont := fun τ t _ => by
    unfold twoBump
    refine ContinuousWithinAt.add ?_ ?_
    · split_ifs
      · exact continuousWithinAt_bump t
      · exact continuousWithinAt_const
    · split_ifs
      · exact continuousWithinAt_bump_shift x t
      · exact continuousWithinAt_const
  A_nonneg := fun ℓ => by unfold twoBumpA; split_ifs <;> norm_num
  shell_bound := by
    intro τ ℓ hℓ
    by_cases hA : ℓ = 0 ∨ ⌊x⌋₊ ≤ ℓ
    · have hA6 : twoBumpA x ℓ = 6 := by unfold twoBumpA; exact ite_eq_left hA
      rw [hA6]
      refine ⟨fun t _ => by linarith [twoBump_le_two (β := β) (x := x) c₀ τ t], 4, by norm_num,
        ?_, fun t _ => by linarith [twoBump_le_two (β := β) (x := x) c₀ τ t]⟩
      unfold twoBump
      refine (eVariationOn_add_le _ _ _).trans ?_
      have e0 := eVariationOn_bump_shift (β := β) 0 (Ioc (x + β - ℓ - 1) (x + β - ℓ))
      simp only [sub_zero] at e0
      have e1 := (eVariationOn_ite_le (τ = 1) (bump β) (Ioc (x + β - ℓ - 1) (x + β - ℓ))).trans e0
      have e2 := (eVariationOn_ite_le (τ = c₀) (fun t => bump β (t - x))
        (Ioc (x + β - ℓ - 1) (x + β - ℓ))).trans
        (eVariationOn_bump_shift (β := β) x (Ioc (x + β - ℓ - 1) (x + β - ℓ)))
      refine (add_le_add e1 e2).trans ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · have hA0 : twoBumpA x ℓ = 0 := by unfold twoBumpA; exact ite_eq_right hA
      push Not at hA
      have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA.1
      have hℓn : (ℓ : ℝ) + 1 ≤ x := by
        have h1 : ℓ + 1 ≤ ⌊x⌋₊ := hA.2
        have h2 : ((ℓ + 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr h1).trans (Nat.floor_le hx)
        push_cast at h2; exact h2
      have hz : ∀ t ∈ Ioc (x + β - ℓ - 1) (x + β - ℓ), twoBump β x c₀ τ t = 0 := by
        intro t ht
        refine twoBump_eq_zero c₀ τ (fun h => ?_) (fun h => ?_)
        · linarith [h.2, ht.1]
        · linarith [h.1, ht.2]
      rw [hA0]
      refine ⟨fun t ht => (hz t ht).le, 0, le_rfl, ?_, fun t ht => by rw [hz t ht]; norm_num⟩
      rw [eVariationOn.constant_on]
      · exact zero_le
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [hz a ha, hz b hb]

theorem twoBumpProfile_F (hβ : 0 < β) (hβ1 : β < 1) (hx : 0 ≤ x) (c₀ : G) :
    (twoBumpProfile (G := G) hβ hβ1 hx c₀).F = twoBump β x c₀ := rfl

theorem twoBumpProfile_A (hβ : 0 < β) (hβ1 : β < 1) (hx : 0 ≤ x) (c₀ : G) :
    (twoBumpProfile (G := G) hβ hβ1 hx c₀).A = twoBumpA x := rfl

/-- The shell majorant of the two-bump profile is `O(1 + x)`. -/
theorem twoBumpA_sum (hx : 0 ≤ x) :
    ∑ ℓ ∈ Finset.range (⌊x⌋₊ + 2), (1 + (ℓ : ℝ)) * (twoBumpA x ℓ) ^ 2 ≤ 144 * (1 + x) := by
  set n := ⌊x⌋₊ with hn
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ ℓ ∈ Finset.range n, (1 + (ℓ : ℝ)) * (twoBumpA x ℓ) ^ 2 ≤ 36 := by
    calc ∑ ℓ ∈ Finset.range n, (1 + (ℓ : ℝ)) * (twoBumpA x ℓ) ^ 2
        ≤ ∑ ℓ ∈ Finset.range n, (if ℓ = 0 then (36 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          rw [Finset.mem_range] at hℓ
          unfold twoBumpA
          by_cases h0 : ℓ = 0
          · subst h0; norm_num
          · rw [ite_eq_right (show ¬(ℓ = 0 ∨ ⌊x⌋₊ ≤ ℓ) by omega), ite_eq_right h0]; norm_num
      _ ≤ 36 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  have hA1 : twoBumpA x n = 6 := by unfold twoBumpA; exact ite_eq_left (Or.inr le_rfl)
  have hA2 : twoBumpA x (n + 1) = 6 := by unfold twoBumpA; exact ite_eq_left (Or.inr (by omega))
  rw [hA1, hA2]
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
  push_cast
  nlinarith

end Profile

/-! ### Correlation and baseline of the two-bump profile -/

section Correlation

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {β x : ℝ}

omit [Fintype G] in
theorem twoBump_mul {v : ℝ} (hv : β ≤ v) (hx : 0 ≤ x) (c₀ c τ : G) (t : ℝ) :
    twoBump β x c₀ τ t * twoBump β x c₀ (c * τ) (t + v) =
      if τ = 1 ∧ c * τ = c₀ then bump β t * bump β (t + (v - x)) else 0 := by
  have z1 : bump β t * bump β (t + v) = 0 := bump_mul_far hv t
  have z2 : bump β (t - x) * bump β (t + v) = 0 := by
    have := bump_mul_far (β := β) (show β ≤ v + x by linarith) (t - x)
    rwa [show t - x + (v + x) = t + v by ring] at this
  have z3 : bump β (t - x) * bump β (t + v - x) = 0 := by
    have := bump_mul_far (β := β) hv (t - x)
    rwa [show t - x + v = t + v - x by ring] at this
  have e : t + (v - x) = t + v - x := by ring
  unfold twoBump
  rw [e]
  simp only [add_mul, mul_add, ite_zero_mul_ite_zero, z1, z2, z3, ite_self, add_zero, zero_add]

omit [Fintype G] in
theorem integral_twoBump_mul {v : ℝ} (hv : β ≤ v) (hx : 0 ≤ x) (c₀ c τ : G) :
    ∫ t, twoBump β x c₀ τ t * twoBump β x c₀ (c * τ) (t + v) =
      if τ = 1 ∧ c * τ = c₀ then overlap β (x - v) else 0 := by
  simp_rw [twoBump_mul hv hx c₀ c τ]
  split_ifs
  · rw [← overlap_neg, neg_sub]; rfl
  · exact integral_zero ℝ ℝ

theorem sum_integral_twoBump_mul {v : ℝ} (hv : β ≤ v) (hx : 0 ≤ x) (c₀ c : G) :
    ∑ τ : G, ∫ t, twoBump β x c₀ τ t * twoBump β x c₀ (c * τ) (t + v) =
      if c = c₀ then overlap β (x - v) else 0 := by
  simp_rw [integral_twoBump_mul hv hx c₀ c]
  rw [Finset.sum_eq_single (1 : G)]
  · simp
  · intro τ _ hτ; exact ite_eq_right fun h => hτ h.1
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The correlation of the two-bump profile is the delayed prime sum.** -/
theorem primePowerCorr_twoBump (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) (hx : 0 ≤ x)
    (sh : ℕ → G → ℝ) (K : ℕ) (c₀ : G) :
    primePowerCorr sh K (twoBump β x c₀) = primeSum β K (fun p j => powerMassRe sh p j c₀) x := by
  rw [primeSum_eq_nested hβ]
  unfold primePowerCorr
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · refine tsum_congr fun j => ?_
    split_ifs with hj
    · congr 1
      have hv : β ≤ (j : ℝ) * Real.log p := by
        have := delay_ge (pj := (p, j)) hp.1 hj
        unfold delay at this
        linarith [log_two_gt]
      simp_rw [sum_integral_twoBump_mul hv hx c₀, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    · rfl
  · rfl

theorem sum_integral_twoBump (c₀ : G) (w : ℝ → ℝ)
    (h1 : Integrable fun t => w t * bump β t) (h2 : Integrable fun t => w t * bump β (t - x)) :
    ∑ τ : G, ∫ t, w t * twoBump β x c₀ τ t =
      (∫ t, w t * bump β t) + ∫ t, w t * bump β (t - x) := by
  have k1 : ∀ (P : Prop) [Decidable P] (f : ℝ → ℝ),
      (∫ t, w t * (if P then f t else 0)) = if P then ∫ t, w t * f t else 0 := by
    intro P _ f
    by_cases hP : P <;> simp [hP]
  have k2 : ∀ (P : Prop) [Decidable P] (f : ℝ → ℝ), Integrable (fun t => w t * f t) →
      Integrable fun t => w t * (if P then f t else 0) := by
    intro P _ f hf
    by_cases hP : P <;> simp [hP, hf]
  have hτ : ∀ τ : G, ∫ t, w t * twoBump β x c₀ τ t =
      (if τ = 1 then ∫ t, w t * bump β t else 0) +
        (if τ = c₀ then ∫ t, w t * bump β (t - x) else 0) := by
    intro τ
    unfold twoBump
    simp_rw [mul_add]
    rw [integral_add (k2 _ _ h1) (k2 _ (fun t => bump β (t - x)) h2), k1, k1]
  simp_rw [hτ]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem expMassPlus_twoBump (hβ : 0 < β) (c₀ : G) :
    expMassPlus (twoBump β x c₀) = β * (1 + Real.exp (x / 2)) := by
  have h2 : (fun t => Real.exp (t / 2) * bump β (t - x)) =
      fun t => Real.exp (x / 2) * (Real.exp ((t - x) / 2) * bump β (t - x)) := by
    funext t
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  unfold expMassPlus
  rw [sum_integral_twoBump c₀ _ integrable_exp_half_mul_bump
    (by rw [h2]; exact (integrable_exp_half_mul_bump.comp_sub_right x).const_mul _), h2,
    integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (t / 2) * bump β t) x,
    integral_exp_half_mul_bump hβ]
  ring

theorem expMassMinus_twoBump (hβ : 0 < β) (c₀ : G) :
    expMassMinus (twoBump β x c₀) = (1 - Real.exp (-β)) * (1 + Real.exp (-(x / 2))) := by
  have h2 : (fun t => Real.exp (-(t / 2)) * bump β (t - x)) =
      fun t => Real.exp (-(x / 2)) * (Real.exp (-((t - x) / 2)) * bump β (t - x)) := by
    funext t
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  unfold expMassMinus
  rw [sum_integral_twoBump c₀ _ integrable_exp_neg_half_mul_bump
    (by rw [h2]; exact (integrable_exp_neg_half_mul_bump.comp_sub_right x).const_mul _), h2,
    integral_const_mul,
    integral_sub_right_eq_self (fun t => Real.exp (-(t / 2)) * bump β t) x,
    integral_exp_neg_half_mul_bump hβ]
  ring

/-- **The uniform baseline of the two-bump profile.** -/
theorem uniformBaseline_twoBump (hβ : 0 < β) (c₀ : G) :
    uniformBaseline (twoBump β x c₀) =
      β * (1 - Real.exp (-β)) / Fintype.card G *
        (2 + Real.exp (x / 2) + Real.exp (-(x / 2))) := by
  unfold uniformBaseline
  have : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [expMassPlus_twoBump hβ, expMassMinus_twoBump hβ, div_mul_eq_mul_div]
  congr 1
  linear_combination (β * (1 - Real.exp (-β))) * this

end Correlation

/-! ### The one-sided bound `q_c(x) ≤ C₂ (1 + x)` -/

section Bound

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The shell bound applied to the two-bump profiles: for every label `c₀` and `x ≥ 0`,
`S_{c₀}(x) - (B₀/N) e^{x/2} ≤ C₂ (1 + x)` with `C₂ = 144 C + 3`. -/
theorem twoBump_bound {sh : ℕ → G → ℝ} {K : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (T : ℝ) (Lmax : ℕ) (P : ShellProfile (G := G) T Lmax),
      primePowerCorr sh K P.F - uniformBaseline P.F ≤
        C * ∑ ℓ ∈ Finset.range Lmax, (1 + (ℓ : ℝ)) * (P.A ℓ) ^ 2)
    {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) (c₀ : G) {x : ℝ} (hx : 0 ≤ x) :
    primeSum β K (fun p j => powerMassRe sh p j c₀) x -
        β * (1 - Real.exp (-β)) / Fintype.card G * Real.exp (x / 2) ≤
      (144 * C + 3) * (1 + x) := by
  have h := hS _ _ (twoBumpProfile (G := G) hβ (by linarith) hx c₀)
  rw [twoBumpProfile_F, twoBumpProfile_A, primePowerCorr_twoBump hβ hβ2 hx,
    uniformBaseline_twoBump hβ] at h
  have hA := twoBumpA_sum hx
  have hN : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hB0 : 0 ≤ β * (1 - Real.exp (-β)) := mul_nonneg hβ.le
    (by linarith [Real.exp_le_one_iff.mpr (show -β ≤ 0 by linarith)])
  have hB1 : β * (1 - Real.exp (-β)) ≤ 1 := by
    have : 1 - Real.exp (-β) ≤ 1 := by linarith [Real.exp_pos (-β)]
    nlinarith
  have hB : β * (1 - Real.exp (-β)) / Fintype.card G ≤ 1 :=
    (div_le_one (by linarith)).mpr (hB1.trans hN)
  have hB' : 0 ≤ β * (1 - Real.exp (-β)) / Fintype.card G := div_nonneg hB0 (by linarith)
  have he : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he0 := Real.exp_pos (-(x / 2))
  have h1 : C * ∑ ℓ ∈ Finset.range (⌊x⌋₊ + 2), (1 + (ℓ : ℝ)) * (twoBumpA x ℓ) ^ 2 ≤
      C * (144 * (1 + x)) := mul_le_mul_of_nonneg_left hA hC
  nlinarith [mul_le_mul_of_nonneg_left (show 2 + Real.exp (-(x / 2)) ≤ 3 by linarith) hB']

end Bound

end Shtukas.Stage3h
