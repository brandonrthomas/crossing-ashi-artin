module

public import Mathlib

@[expose] public section

/-!
# Alpöge Dec 2026 — Stage 1 interface: the 4-party crossing-tensor lower bound

Clean, human-named, *faithful* restatement of `project-11/src/P/M32970.lean` (namespace `w357961`).
`project-11/src/P/M32970.lean` (lines 11-81) and `project-zeros/src/P/M32970.lean` (lines 11-82) are
declaration-identical (not byte-identical; `project-zeros` has a 1-line shift in lines 36-82).

Scope: interface specification and basic closure properties (`ApproxBy.mono`, `scale_pow_two`,
`HalfCrossingLowerBound.toCrossingLowerBound`); does not prove `CrossingLowerBound`.

| human name | obfuscated id | raw location (project-11) |
|---|---|---|
| `crossingTensor` | `w747749` | `P/M32970.lean:11-12` |
| `CycleContraction` | `w737099` | `P/M32970.lean:14-18` |
| `CycleContraction.eval` | `w737099.v080867` | `P/M32970.lean:20-22` |
| `ApproxBy` | `w746401` | `P/M32970.lean:24-26` |
| `CrossingLowerBound` | `w026558` | `P/M32970.lean:28-30` |
| `HalfCrossingLowerBound` | `w856709` | `P/M32970.lean:32-34` |
| `ApproxBy.scale_pow_two` | `w746401.w765033` | `P/M32970.lean:36-62` |
| `ApproxBy.mono` | `w746401.mono` | `P/M32970.lean:64-66` |
| `HalfCrossingLowerBound.toCrossingLowerBound` | `w856709.v905047` | `P/M32970.lean:68-81` |

All proofs below are written from scratch (Lean 4.37 / current Mathlib); no raw proof text is reused.
-/

open Filter

namespace Shtukas.AlpogeCore.Stage1

/-- `w747749` : the crossing identity tensor `T_N(x₀,x₁,x₂,x₃) = 1[x₀ = x₂ ∧ x₁ = x₃]` on `(Fin 2^N)^4`. -/
def crossingTensor (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

/-- `w737099` : one 4-cycle contraction.  The cycle is `0 – 1 – 2 – 3 – 0`; the bonds `01` and `23` carry
`2^p` values, the bonds `12` and `30` carry `2^(N-p)` values, there are **no** diagonal bonds `02`, `13`.
`table v x a b ∈ {-1,0,1}`: for party `v` with input `x`, `a` is its `p`-bond index, `b` its `(N-p)`-bond index. -/
structure CycleContraction (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

/-- `w737099.v080867` : value `2^{-h} Σ_{i01,i23,i30,i12} A₀(x₀,i01,i30) A₁(x₁,i01,i12) A₂(x₂,i23,i12) A₃(x₃,i23,i30)`.
(Raw bound-variable names: `w951961 = i01`, `i₂₃ = i23`, `w081904 = i30`, `w499664 = i12`.) -/
noncomputable def CycleContraction.eval {N : ℕ} (t : CycleContraction N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ i01, ∑ i23, ∑ i30, ∑ i12, (t.table 0 (x 0) i01 i30 : ℝ) * (t.table 1 (x 1) i01 i12 : ℝ) *
    (t.table 2 (x 2) i23 i12 : ℝ) * (t.table 3 (x 3) i23 i30 : ℝ)) / 2 ^ t.h

/-- `w746401 N J θ acc` : `θ·T_N` is approximated **modulo ℤ** to accuracy `acc` by a sum of `J` contractions. -/
def ApproxBy (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → CycleContraction N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * crossingTensor N x - ∑ j, (t j).eval x - Z x| ≤ acc

/-- `w026558` (**Stage 1 target**): `∃ δ > 0, ∃ C : ℕ`, for infinitely many `N`, no `J ≤ 2^{δN}` contractions
approximate `2^{-CN}·T_N` modulo `ℤ` within `2^{-2CN}`.  (Note `2 ^ (δ * N)` is a real power.) -/
def CrossingLowerBound : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ ApproxBy N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

/-- `w856709` : the "half" version: `½·T_N` is not approximable modulo `ℤ` within `2^{-CN}`. -/
def HalfCrossingLowerBound : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ ApproxBy N J (1 / 2) (1 / 2 ^ (C * N))

namespace CycleContraction

/-- integer numerator of a contraction value. -/
def num {N : ℕ} (t : CycleContraction N) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  ∑ i01, ∑ i23, ∑ i30, ∑ i12, ((t.table 0 (x 0) i01 i30 : ℤ) * (t.table 1 (x 1) i01 i12 : ℤ) *
    (t.table 2 (x 2) i23 i12 : ℤ) * (t.table 3 (x 3) i23 i30 : ℤ))

theorem eval_eq_num {N : ℕ} (t : CycleContraction N) (x : Fin 4 → Fin (2 ^ N)) :
    t.eval x = (t.num x : ℝ) / 2 ^ t.h := by
  simp [eval, num]

/-- lowering the dyadic exponent `h` by `k` multiplies the value by `2^k` up to an integer. -/
theorem exists_int_scale {N : ℕ} (t : CycleContraction N) (k : ℕ) (x : Fin 4 → Fin (2 ^ N)) :
    ∃ n : ℤ, (2 : ℝ) ^ k * t.eval x = ({ t with h := t.h - k } : CycleContraction N).eval x + n := by
  have e1 : ({ t with h := t.h - k } : CycleContraction N).eval x = (t.num x : ℝ) / 2 ^ (t.h - k) := by
    simpa [num] using eval_eq_num ({ t with h := t.h - k } : CycleContraction N) x
  rw [e1, eval_eq_num]
  rcases le_total k t.h with hk | hk
  · refine ⟨0, ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd, Nat.add_sub_cancel_left, pow_add]
    field_simp
    simp
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨(2 ^ d - 1) * t.num x, ?_⟩
    rw [Nat.sub_eq_zero_of_le hk, hd, pow_add]
    push_cast
    field_simp
    ring

end CycleContraction

/-- `w746401.mono`. -/
theorem ApproxBy.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc') (H : ApproxBy N J θ acc) :
    ApproxBy N J θ acc' :=
  let ⟨t, Z, hZ⟩ := H
  ⟨t, Z, fun x => (hZ x).trans h⟩

/-- `w746401.w765033` : approximability is stable under multiplying target and accuracy by `2^k`
(same number `J` of contractions). -/
theorem ApproxBy.scale_pow_two {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : ApproxBy N J θ acc) :
    ApproxBy N J (2 ^ k * θ) (2 ^ k * acc) := by
  obtain ⟨t, Z, hZ⟩ := H
  choose n hn using fun j x => (t j).exists_int_scale k x
  refine ⟨fun j => { t j with h := (t j).h - k }, fun x => 2 ^ k * Z x + ∑ j, n j x, fun x => ?_⟩
  have key : (2 : ℝ) ^ k * θ * crossingTensor N x
      - ∑ j, ({ t j with h := (t j).h - k } : CycleContraction N).eval x
      - ((2 ^ k * Z x + ∑ j, n j x : ℤ) : ℝ)
      = 2 ^ k * (θ * crossingTensor N x - ∑ j, (t j).eval x - Z x) := by
    have hs : ∑ j, ({ t j with h := (t j).h - k } : CycleContraction N).eval x
        = ∑ j, ((2 : ℝ) ^ k * (t j).eval x - n j x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hn j x]; ring
    rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    ring
  rw [key, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hZ x) (by positivity)

/-- `w856709.v905047` (**the only Stage-1 fact in `P/M32970`**): the half-version implies the target, with `C ↦ C+1`. -/
theorem HalfCrossingLowerBound.toCrossingLowerBound (H : HalfCrossingLowerBound) : CrossingLowerBound := by
  obtain ⟨δ, C, hδ, H⟩ := H
  refine ⟨δ, C + 1, hδ, (H.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, hN1⟩ J hJ hA
  set k := (C + 1) * N - 1 with hk
  have hk1 : (C + 1) * N = k + 1 := by
    have : 1 ≤ (C + 1) * N := Nat.mul_pos (Nat.succ_pos C) hN1
    omega
  have h2 := hA.scale_pow_two k
  have e1 : (2 : ℝ) ^ k * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by
    rw [hk1, pow_succ]; field_simp
  rw [e1] at h2
  refine hN J hJ (h2.mono ?_)
  -- 2^k / 2^{2(C+1)N} = 2^{-(C+1)N-1} ≤ 2^{-CN}
  have e2 : 2 * (C + 1) * N = k + ((C + 1) * N + 1) := by
    have : 2 * (C + 1) * N = (C + 1) * N + (C + 1) * N := by ring
    omega
  rw [e2, pow_add, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h3 : (2 : ℝ) ^ (C * N) ≤ 2 ^ ((C + 1) * N + 1) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc (2 : ℝ) ^ k * 2 ^ (C * N) ≤ 2 ^ k * 2 ^ ((C + 1) * N + 1) := by gcongr
    _ = _ := by ring

/-! ### Sanity / audit lemmas (not in the upstream archive) -/

/-- With `J = 0` contractions and `Z = T_N`, the target `θ = 1` is matched exactly: so the exponent `C = 0`
can never witness `CrossingLowerBound` (its accuracy is `1`). -/
theorem approxBy_zero_one (N : ℕ) : ApproxBy N 0 1 0 :=
  ⟨Fin.elim0, fun x => crossingTensor N x, fun x => by simp⟩

/-- Any witness of `CrossingLowerBound` has `C ≥ 1` (the `C = 0` instance is refuted for every `N`). -/
theorem CrossingLowerBound.witness_pos {δ : ℝ} {C : ℕ}
    (H : ∃ᶠ N : ℕ in atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
      ¬ ApproxBy N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))) : 1 ≤ C := by
  by_contra hC
  have hC0 : C = 0 := by omega
  subst hC0
  obtain ⟨N, hN⟩ := H.exists
  refine hN 0 (by simp; positivity) ?_
  simpa using (approxBy_zero_one N).mono (show (0 : ℝ) ≤ 1 / 2 ^ (2 * 0 * N) by positivity)

/-- Approximability is monotone in the number of contractions (pad with zero tables). -/
theorem ApproxBy.mono_J {N J J' : ℕ} {θ acc : ℝ} (hJ : J ≤ J') (H : ApproxBy N J θ acc) :
    ApproxBy N J' θ acc := by
  obtain ⟨t, Z, hZ⟩ := H
  let zero : CycleContraction N := ⟨0, Nat.zero_le _, 0, fun _ _ _ _ => 0⟩
  refine ⟨fun j => if h : (j : ℕ) < J then t ⟨j, h⟩ else zero, Z, fun x => ?_⟩
  have hz : zero.eval x = 0 := by simp [CycleContraction.eval, zero]
  let g : ℕ → ℝ := fun i => if h : i < J then (t ⟨i, h⟩).eval x else 0
  have h1 : ∑ j : Fin J', (if h : (j : ℕ) < J then t ⟨j, h⟩ else zero).eval x = ∑ i ∈ Finset.range J', g i := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (j : ℕ) < J <;> simp [g, h, hz]
  have h2 : ∑ j : Fin J, (t j).eval x = ∑ i ∈ Finset.range J, g i := by
    rw [← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have h3 : ∑ i ∈ Finset.Ico J J', g i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [g, not_lt.2 (Finset.mem_Ico.1 hi).1]
  have : ∑ j : Fin J', (if h : (j : ℕ) < J then t ⟨j, h⟩ else zero).eval x = ∑ j : Fin J, (t j).eval x := by
    rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ hJ, h3, add_zero]
  rw [this]; exact hZ x

end Shtukas.AlpogeCore.Stage1

/-! ### Axiom audit -/
