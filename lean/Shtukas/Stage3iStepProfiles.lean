module

public import Shtukas.Stage3iProfileSpace

@[expose] public section

/-!
# Finite step profiles

The comparison of Section 4.2 is stated for finite step profiles supported in a compact
subinterval of `(0, ∞)`, with endpoints immaterial. In log-frequency these are, on every label,
the finite linear combinations of indicators of bounded intervals `[a, b)`: the span
`stepFns`. Marked intervals, the lifted carry `D_X(e^t)` (a finite combination of floor
functions below the cutoff), lifts and finite linear combinations are step profiles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset

noncomputable section

/-- The indicator of `[a, b)`. -/
def ico (a b : ℝ) : ℝ → ℝ := (Ico a b).indicator fun _ => (1 : ℝ)

/-- Step functions: finite linear combinations of indicators of bounded intervals `[a, b)`. -/
def stepFns : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range fun ab : ℝ × ℝ => ico ab.1 ab.2)

theorem ico_mem (a b : ℝ) : ico a b ∈ stepFns := Submodule.subset_span ⟨(a, b), rfl⟩

section Step

variable {G : Type*}

/-- Labelled step profiles: a step function on every label. -/
def IsStep (f : G → ℝ → ℝ) : Prop := ∀ g, f g ∈ stepFns

theorem IsStep.zero : IsStep (0 : G → ℝ → ℝ) := fun _ => zero_mem _

theorem IsStep.add {f f' : G → ℝ → ℝ} (hf : IsStep f) (hf' : IsStep f') : IsStep (f + f') :=
  fun g => add_mem (hf g) (hf' g)

theorem IsStep.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : IsStep f) : IsStep (c • f) :=
  fun g => Submodule.smul_mem _ c (hf g)

theorem IsStep.sub {f f' : G → ℝ → ℝ} (hf : IsStep f) (hf' : IsStep f') : IsStep (f - f') :=
  fun g => sub_mem (hf g) (hf' g)

theorem IsStep.sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ → ℝ} (hf : ∀ i ∈ s, IsStep (f i)) :
    IsStep (∑ i ∈ s, f i) := fun g => by
  rw [Finset.sum_apply]
  exact Submodule.sum_mem _ fun i hi => hf i hi g

theorem IsStep.lift {G' : Type*} (res : G → G') {f : G' → ℝ → ℝ} (hf : IsStep f) :
    IsStep (liftProf res f) := fun g => hf (res g)

theorem intervalProf_step (g₀ : G) (t₀ β : ℝ) : IsStep (intervalProf g₀ t₀ β) := fun g => by
  classical
  by_cases hg : g = g₀
  · have : intervalProf g₀ t₀ β g = ico t₀ (t₀ + β) := by
      funext t; simp [intervalProf, hg, ico]
    rw [this]; exact ico_mem _ _
  · have : intervalProf g₀ t₀ β g = 0 := by
      funext t; simp [intervalProf, hg]
    rw [this]; exact zero_mem _

end Step

section Carry

/-- Below the cutoff, `⌊a e^t⌋` is the number of `k ≥ 1` with `log (k/a) ≤ t`. -/
theorem floor_exp_step {a : ℝ} (ha : 0 < a) (X : ℝ) :
    (fun t => if Real.exp t < X then ((⌊a * Real.exp t⌋ : ℤ) : ℝ) else 0) ∈ stepFns := by
  have key : (fun t => if Real.exp t < X then ((⌊a * Real.exp t⌋ : ℤ) : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 1 ⌊a * X⌋₊, ico (Real.log (k / a)) (Real.log X) := by
    funext t
    rw [Finset.sum_apply]
    by_cases hX : 0 < X
    · split_ifs with h
      · have hy : 0 ≤ a * Real.exp t := (mul_pos ha (Real.exp_pos t)).le
        have htX : t < Real.log X := (Real.lt_log_iff_exp_lt hX).mpr h
        have hterm : ∀ k ∈ Finset.Icc 1 ⌊a * X⌋₊,
            ico (Real.log (k / a)) (Real.log X) t =
              if (k : ℝ) ≤ a * Real.exp t then 1 else 0 := by
          intro k hk
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hka : 0 < (k : ℝ) / a := div_pos (by linarith) ha
          have hiff : Real.log (k / a) ≤ t ↔ (k : ℝ) ≤ a * Real.exp t := by
            rw [Real.log_le_iff_le_exp hka, div_le_iff₀ ha, mul_comm]
          by_cases hle : (k : ℝ) ≤ a * Real.exp t
          · simp [ico, hle, hiff.mpr hle, htX]
          · simp [ico, hle, mt hiff.mp hle]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
        have hfl : ⌊a * Real.exp t⌋₊ ≤ ⌊a * X⌋₊ :=
          Nat.floor_le_floor (mul_le_mul_of_nonneg_left h.le ha.le)
        have hset : (Finset.Icc 1 ⌊a * X⌋₊).filter (fun k : ℕ => (k : ℝ) ≤ a * Real.exp t) =
            Finset.Icc 1 ⌊a * Real.exp t⌋₊ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, Nat.le_floor h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, h2.trans hfl⟩, (Nat.le_floor_iff hy).mp h2⟩
        rw [hset, Nat.card_Icc, Nat.add_sub_cancel, ← Int.natCast_floor_eq_floor hy]
        push_cast; rfl
      · refine (Finset.sum_eq_zero fun k _ => ?_).symm
        have : ¬ t < Real.log X := fun h' => h ((Real.lt_log_iff_exp_lt hX).mp h')
        simp [ico, this]
    · have h0 : ⌊a * X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
      have hn : ¬ Real.exp t < X := fun h => hX ((Real.exp_pos t).trans h)
      simp [h0, hn]
  rw [key]
  exact Submodule.sum_mem _ fun k _ => ico_mem _ _

/-- The rational carry `D_X(e^t)` is a step function. -/
theorem carryQ_step {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) (X : ℝ) : carryQ A β X ∈ stepFns := by
  have hU : 0 < Stage3e.slopeU A β := div_pos (Real.exp_pos _) hA
  have hV : 0 < Stage3e.slopeV A β := Stage3e.slopeV_pos hA hβ
  have e : carryQ A β X =
      (fun t => if Real.exp t < X then
          ((⌊(Stage3e.slopeU A β + Stage3e.slopeV A β) * Real.exp t⌋ : ℤ) : ℝ) else 0) -
        (fun t => if Real.exp t < X then ((⌊Stage3e.slopeU A β * Real.exp t⌋ : ℤ) : ℝ) else 0) -
        (fun t => if Real.exp t < X then ((⌊Stage3e.slopeV A β * Real.exp t⌋ : ℤ) : ℝ) else 0) := by
    funext t
    simp only [carryQ, Stage3e.D_X, Stage3e.D_inf, Pi.sub_apply]
    split_ifs <;> push_cast <;> ring
  rw [e]
  exact sub_mem (sub_mem (floor_exp_step (add_pos hU hV) X) (floor_exp_step hU X))
    (floor_exp_step hV X)

theorem carryProf_step {G : Type*} {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) (X : ℝ) :
    IsStep (carryProf (G := G) A β X) := fun _ => carryQ_step hA hβ X

end Carry

end

end Shtukas.Stage3i
