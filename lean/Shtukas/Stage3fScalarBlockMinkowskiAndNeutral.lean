module

public import Shtukas.Stage3fScalarBlockPresentation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3f

open Finset Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

section ShortRows
variable {e : ℕ} [NeZero e]

/-- Closed-cube Minkowski, including equality. The pi space has the real
sup norm, not the Euclidean norm. `cov` measures a fundamental domain. -/
theorem scalar_minkowski (L : AddSubgroup (Fin e → ℝ)) [Countable L] [DiscreteTopology L]
    {F : Set (Fin e → ℝ)} (fund : IsAddFundamentalDomain L F volume)
    {cov : ℝ} (hc : 0 < cov) (hv : volume F = ENNReal.ofReal cov) :
    ∃ χ : L, χ ≠ 0 ∧ ‖(χ : Fin e → ℝ)‖ ≤ cov ^ (1 / (e : ℝ)) := by
  let r := cov ^ (1 / (e : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne e
  have hp : r ^ e = cov := by
    rw [show r = _ from Real.rpow_def_of_pos hc (1 / (e : ℝ)), ← Real.exp_natCast_mul,
      show (e : ℝ) * (Real.log cov * (1 / e)) = Real.log cov by field_simp, Real.exp_log hc]
  let box := Set.Icc (fun _ : Fin e => -r) (fun _ => r)
  have hvol : volume F * 2 ^ Module.finrank ℝ (Fin e → ℝ) ≤ volume box := by
    rw [hv, Module.finrank_pi, Fintype.card_fin, Real.volume_Icc_pi, prod_const, card_univ,
      Fintype.card_fin, show r - -r = r * 2 by ring, ENNReal.ofReal_mul hr.le, mul_pow,
      ← ENNReal.ofReal_pow hr.le, hp]
    norm_num
  have hsym : ∀ x ∈ box, -x ∈ box := by
    intro x hx
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => neg_le.mp (hx.1 i)⟩
  obtain ⟨x,hx,hb⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure fund hsym
    (convex_Icc _ _) isCompact_Icc hvol
  refine ⟨x,hx,(pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_⟩
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hb.1 i,hb.2 i⟩

/-- Unnormalized pole sum: count local degrees, not normalized place weights. -/
def poleSum {ι : Type} (res : Finset ι) (degree order prime : ι → ℕ) : ℝ :=
  ∑ v ∈ res, (degree v : ℝ) * order v * Real.log (prime v)

/-- Every high band, not a subsequence. `K` can pay the complex-pair norm
conversion: e.g. the maximum complex modulus is at most sqrt(2) times the
maximum real coordinate. `base` is the log covolume of the integral lattice. -/
theorem every_high_band {ι : Type} (L : ℝ → AddSubgroup (Fin e → ℝ))
    [∀ s, Countable (L s)] [∀ s, DiscreteTopology (L s)]
    (F : ℝ → Set (Fin e → ℝ)) (cov : ℝ → ℝ) (res : ℝ → Finset ι)
    (degree prime : ι → ℕ) (order : ℝ → ι → ℕ) (base K Δ η : ℝ) (hη : 0 < η)
    (index : ∀ᶠ s in atTop, IsAddFundamentalDomain (L s) (F s) volume ∧
      0 < cov s ∧ volume (F s) = ENNReal.ofReal (cov s) ∧
      Real.log (cov s) = base - poleSum (res s) degree (order s) prime)
    (primes : ∀ᶠ s in atTop, s * e * (Δ - η/2) ≤ poleSum (res s) degree (order s) prime) :
    ∀ᶠ s in atTop, ∃ χ : L s, χ ≠ 0 ∧
      Real.log ‖(χ : Fin e → ℝ)‖ + K ≤ s * (-Δ + η) := by
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e)
  filter_upwards [index, primes, eventually_ge_atTop ((base / e + K) / (η/2))] with s hi hp hs
  obtain ⟨hf,hc,hv,hl⟩ := hi
  obtain ⟨χ,hn,hχ⟩ := scalar_minkowski _ hf hc hv
  refine ⟨χ,hn,?_⟩
  have hn' : (χ : Fin e → ℝ) ≠ 0 := fun h => hn (Subtype.ext h)
  have hb := Real.log_le_log (norm_pos_iff.mpr hn') hχ
  rw [Real.log_rpow hc, hl] at hb
  have hcost := (div_le_iff₀ (show 0 < η/2 by positivity)).mp hs
  have hmain : (1 / (e : ℝ)) * (base - poleSum (res s) degree (order s) prime) ≤
      base / e - s * (Δ - η/2) := by
    field_simp
    linarith
  linarith

/-- Consecutive good log bands suffice for an entire translated period. -/
theorem consecutive_cover {δ x y : ℝ} (hδ : 0 < δ) (n count : ℕ)
    (hx : n * δ ≤ x) (hy : x ≤ y) (hc : y < (n + (count : ℝ)) * δ) :
    ∃ j : ℕ, n ≤ j ∧ j < n + count ∧ j * δ ≤ x ∧ x < (j + (1:ℝ)) * δ := by
  have hp : 0 ≤ x / δ := div_nonneg ((by positivity : 0 ≤ (n : ℝ) * δ).trans hx) hδ.le
  refine ⟨⌊x/δ⌋₊, (Nat.le_floor ((le_div_iff₀ hδ).mpr hx)), ?_,
    (le_div_iff₀ hδ).mp (Nat.floor_le hp), (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)⟩
  apply (Nat.floor_lt hp).mpr
  rw [Nat.cast_add, div_lt_iff₀ hδ]
  exact hy.trans_lt hc
/-- The choice of width and size lowers the depth by Δ up to 3η.
This is the scalar shift in the archimedean supply rule. -/
theorem short_depth {s u ρ Δ K η size : ℝ} (hs : 0 < s) (hu : s ≤ u) (hr : u ≤ ρ*s)
    (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) (hk : K ≤ s*η)
    (hsize : size ≤ s*(-Δ+η)) (hwidth : (1-1/ρ)*Δ ≤ η) :
    (size+K)/u ≤ -Δ+3*η := by
  have hu' := hs.trans_le hu
  have hl : u/ρ ≤ s := (div_le_iff₀ hρ).mpr (by linarith)
  have loss : (u-s)*Δ ≤ u*η := by
    calc
      _ ≤ (u-u/ρ)*Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ
      _ = u*((1-1/ρ)*Δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwidth hu'.le
  apply (div_le_iff₀ hu').mpr
  linarith [mul_le_mul_of_nonneg_right hu hη]

/-- Bound a union of resonant places by a sum of band bills (overlaps are
allowed). The weighted Chebotarev estimate is needed only on one fixed-log-
length band at a time. -/
theorem resonant_union {B V : Type} [DecidableEq V] (bands : Finset B)
    (places : B → Finset V) (p weight : V → ℝ) (m floorP P K L : ℝ)
    (hm : 0 ≤ m) (hf : 0 < floorP) (hK : 0 ≤ K)
    (hp : ∀ v, 1 ≤ p v) (hw : ∀ v, 0 ≤ weight v)
    (count : (bands.card : ℝ) ≤ L * Real.log P)
    (localSum : ∀ b ∈ bands, (∑ v ∈ places b, weight v * (Real.log (p v)/p v)) ≤ K) :
    let z := fun v => m * Real.log (p v) / (p v * floorP)
    (∑ v ∈ bands.biUnion places, weight v * z v) ≤ (m/floorP*K*L) * Real.log P := by
  let cost := fun v => weight v * (Real.log (p v)/p v)
  have hc (v) : 0 ≤ cost v := mul_nonneg (hw v)
    (div_nonneg (Real.log_nonneg (hp v)) (by linarith [hp v]))
  have hu : (∑ v ∈ bands.biUnion places, cost v) ≤ L * Real.log P * K := by
    calc
      _ ≤ ∑ b ∈ bands, ∑ v ∈ places b, cost v := by
        let U := bands.biUnion places
        calc
          _ ≤ ∑ v ∈ U, ∑ b ∈ bands, if v ∈ places b then cost v else 0 := by
            refine sum_le_sum fun v hv => ?_
            obtain ⟨b,hb,hv⟩ := mem_biUnion.mp hv
            exact le_trans (le_of_eq (ite_eq_left hv).symm)
              (single_le_sum (f := fun i => if v ∈ places i then cost v else 0)
                (fun i _ => by split; exact hc _; exact le_rfl) hb)
          _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun b hb => ?_
            rw [← sum_filter]
            have hu : U.filter (fun v => v ∈ places b) = places b := by
              ext v
              exact mem_filter.trans ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨b,hb,h⟩,h⟩⟩
            rw [hu]
      _ ≤ ∑ _b ∈ bands, K := sum_le_sum localSum
      _ = bands.card * K := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count hK
  dsimp only
  have hz (v) : weight v * (m * Real.log (p v) / (p v * floorP)) = m/floorP * cost v := by
    unfold cost; rw [div_mul_eq_div_div]; ring
  simp_rw [hz, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hu (div_nonneg hm hf.le)).trans_eq (by ring)

end ShortRows

section Tile

/-- The product alphabet lower bound and the cone upper bound suffice. -/
theorem tile_squeeze {ω t e M P byCost plusCost : ℝ} (hp : 0 < P) (hm : 0 ≤ M)
    (lo : ω*t*e*Real.log P + byCost ≤ plusCost)
    (hi : plusCost ≤ ω*t*e*Real.log (P+2*M)) :
    byCost ≤ ω*t*e*Real.log (1+2*M/P) := by
  rw [show 1+2*M/P = (P+2*M)/P by field_simp, Real.log_div (by positivity) hp.ne']
  linarith

theorem tile_rate {a M P : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M) (hp : 0 < P) :
    a * Real.log (1+2*M/P) ≤ (a*2*M)/P := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+2*M/P by positivity)
  exact (mul_le_mul_of_nonneg_left h ha).trans_eq (by ring)

theorem tile_limit (a M : ℝ) :
    Tendsto (fun P : ℝ => a * Real.log (1+2*M/P)) atTop (𝓝 0) := by
  have h : Tendsto (fun P : ℝ => 1+2*M/P) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := 2*M)).div_atTop tendsto_id)
  simpa using (h.log one_ne_zero).const_mul a

/-- Sum the actual tile increments, with normalization already in `a`. -/
theorem tile_total {I : Type} [Fintype I] (a M cost : I → ℝ) {P : ℝ}
    (hp : 0 < P) (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ M i)
    (h : ∀ i, cost i ≤ a i * Real.log (1+2*M i/P)) :
    ∑ i, cost i ≤ (∑ i, a i*2*M i)/P := by
  rw [sum_div]
  exact sum_le_sum fun i _ => (h i).trans (tile_rate (ha i) (hm i) hp)

theorem overhead_vanishes (P δ loss : ℕ → ℝ) (K B : ℝ) (hp : Tendsto P atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 ≤ δ n ∧ δ n ≤ K/P n)
    (hl : ∀ᶠ n in atTop, 0 ≤ loss n ∧ loss n ≤ B * Real.log (P n)) :
    Tendsto (fun n => δ n * loss n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => K*B*(Real.log (P n)/P n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hp).const_mul (K*B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [hd,hl] with n d l using mul_nonneg d.1 l.1
  · filter_upwards [hd,hl] with n d l
    exact (mul_le_mul d.2 l.2 l.1 (d.1.trans d.2)).trans_eq (by ring)
end Tile

section Neutral
variable {V : Type}

/-- With the identity scalar frame there is not even a change of row. -/
def scalarTaps {H : Type} (t w : H → ℝ) (row : H → ℝ) :=
  fun h => (row h, t h + w h)

theorem zero_flag {H : Type} (t : H → ℝ) :
    scalarTaps t 0 (fun _ => 1) = (fun h => ((1:ℝ),t h)) := by
  funext h; simp [scalarTaps]

def deficit (S : Finset V) (weight : V → ℝ) (c : ℝ) (w : V → ℝ) :=
  ∑ v ∈ S, weight v * (c - w v)

/-- A witness is required for every tolerance. `P` is allowed to run through
any cofinal sequence of split primes. The final field is the product formula
on the modified test, not on either of the desired final tests. -/
structure Substitution (S : Finset V) (weight : V → ℝ) (c₀ cMinus arch η : ℝ)
    (w₀ : V → ℝ) where
  period : ℕ → ℝ
  high : Tendsto period atTop atTop
  extra : ℕ → Finset V
  starCost : ℕ → ℝ
  starRead : ℕ → V → ℝ
  scaledRead : ℕ → V → ℝ
  scale : ℕ → V → ℝ
  fee : ℕ → ℝ
  fee_zero : Tendsto fee atTop (𝓝 0)
  tileBound : ℝ
  bandBound : ℝ
  recovery : ∀ᶠ n in atTop, 0 ≤ c₀ - starCost n ∧ c₀ - starCost n ≤ tileBound / period n
  bands : ∀ᶠ n in atTop, 0 ≤ ∑ v ∈ extra n, weight v * scale n v ∧
    (∑ v ∈ extra n, weight v * scale n v) ≤ bandBound * Real.log (period n)
  small : ∀ᶠ n in atTop, ∀ v ∈ S, starRead n v ≤ w₀ v
  resonance : ∀ᶠ n in atTop, ∀ v ∈ extra n, scaledRead n v ≤ scale n v * c₀
  recession : ∀ᶠ n in atTop, ∀ v ∈ extra n,
    starRead n v ≤ scaledRead n v + (1 - scale n v) * starCost n
  product : ∀ᶠ n in atTop,
    deficit S weight (starCost n) (starRead n) +
    deficit (extra n) weight (starCost n) (starRead n) ≤
      cMinus + η - starCost n + arch + fee n

/-- First remove the windows at fixed tolerance; only then remove the
inflation of the archimedean depths. -/
theorem neutral_two_tests (S : Finset V) (weight : V → ℝ) (c₀ cMinus arch : ℝ)
    (w₀ : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (systems : ∀ η : ℝ, 0 < η → Nonempty (Substitution S weight c₀ cMinus arch η w₀)) :
    deficit S weight c₀ w₀ ≤ cMinus - c₀ + arch := by
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨T⟩ := systems η hη
  let δ := fun n => c₀ - T.starCost n
  let loss := fun n => ∑ v ∈ T.extra n, weight v * T.scale n v
  have ho : Tendsto (fun n => δ n * loss n) atTop (𝓝 0) :=
    overhead_vanishes T.period δ loss _ _ T.high T.recovery T.bands
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := T.tileBound)).div_atTop T.high)
      (T.recovery.mono fun _ h => h.1) (T.recovery.mono fun _ h => h.2)
  let total := ∑ v ∈ S, weight v
  have hlim : Tendsto (fun n => cMinus - c₀ + arch + η + T.fee n +
      (total + 1)*δ n + δ n * loss n) atTop (𝓝 (cMinus - c₀ + arch + η)) := by
    simpa using (((tendsto_const_nhds (x := cMinus - c₀ + arch + η)).add T.fee_zero).add
      (hd.const_mul (total + 1))).add ho
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [T.product,T.small,T.resonance,T.recession] with n pf small res recede
  have hS : deficit S weight c₀ w₀ ≤ deficit S weight (T.starCost n) (T.starRead n) +
      total * δ n := by
    unfold deficit total
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by unfold δ; linarith [small v hv]) (hw _)
  have hH : -(δ n * loss n) ≤ deficit (T.extra n) weight (T.starCost n) (T.starRead n) := by
    unfold deficit loss
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun v hv => ?_
    have h : -(δ n * T.scale n v) ≤ T.starCost n - T.starRead n v := by
      unfold δ; linarith [res v hv,recede v hv]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (hw v))
  change deficit S weight c₀ w₀ ≤ _
  have hδ : δ n = c₀ - T.starCost n := rfl
  linarith
end Neutral

section Colength

/-! Sort aligned slots by increasing exponent, breaking ties by label.
`same b a` means a common component (at unequal exponents the positive
Frobenius power coset condition). `different b a` is the valuation of the
uniformizer difference for distinct labels of equal exponent. -/
variable {A : Type} [Fintype A] [LinearOrder A]

structure Alignment (A : Type) [LinearOrder A] where
  prime : ℕ
  inertia : ℕ
  exponent : A → ℤ
  sorted : Monotone exponent
  same : A → A → Bool
  different : A → A → ℝ

namespace Alignment
variable (v : Alignment A)

def raw (b a : A) : ℝ := if v.same b a then
  if v.exponent b = v.exponent a then v.different b a else Real.log v.prime / v.inertia
  else 0

def pair (b a : A) : ℝ := if v.same b a then
  (v.prime : ℝ) ^ (-max (v.exponent b) (v.exponent a)) *
    (if v.exponent b = v.exponent a then v.different b a else Real.log v.prime / v.inertia)
  else 0

def contact (u : A → ℕ) : ℝ :=
  ∑ a, ∑ b with b < a, (u a : ℝ) * u b * v.pair b a

/-- B3 pivot evaluation on a product of earlier factors. Factors from the
current slot have already been divided out. Each prior *layer* occurs once. -/
def colength (u : A → ℕ) : ℝ :=
  ∑ a, ∑ _k ∈ range (u a), (v.prime : ℝ) ^ (-v.exponent a) *
    ∑ b with b < a, ∑ _l ∈ range (u b), v.raw b a

theorem colength_contact (u : A → ℕ) : v.colength u = v.contact u := by
  unfold colength contact
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_const, card_range, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have he := v.sorted (mem_filter.mp hb).2.le
  unfold pair raw
  rw [max_eq_right he]
  split <;> ring

/-- Unequal-exponent running total plus the separate (possibly wild)
equal-exponent correction. No distinct label at the same exponent is
silently counted using log p / inertia. -/
theorem running_total (u : A → ℕ) : v.colength u =
    (∑ a, (v.prime : ℝ) ^ (-v.exponent a) * (Real.log v.prime / v.inertia) * u a *
      ∑ b with b < a ∧ v.same b a ∧ v.exponent b < v.exponent a, (u b : ℝ)) +
    (∑ a, ∑ b with b < a ∧ v.same b a ∧ v.exponent b = v.exponent a,
      (v.prime : ℝ) ^ (-v.exponent a) * v.different b a * u a * u b) := by
  rw [v.colength_contact, contact, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b < a
  · have he := v.sorted hb.le
    simp only [pair, max_eq_right he]
    rcases he.eq_or_lt with h | h
    · by_cases hs : v.same b a = true <;> simp [hb, hs, h]; ring
    · by_cases hs : v.same b a = true <;> simp [hb, hs, h, h.ne]; ring
  · simp [hb]
end Alignment

/-- The integral over the base frequency and the normalized finite-place sum
are one finite weighted sum on a common step partition. -/
theorem integrated_colength {X : Type} [Fintype X] (v : X → Alignment A)
    (weight : X → ℝ) (u : X → A → ℕ) :
    (∑ x, weight x * (v x).colength (u x)) = ∑ x, weight x * (v x).contact (u x) := by
  exact sum_congr rfl fun x _ => by rw [Alignment.colength_contact]
end Colength

section Assembly

/-- The three local brackets (prior, exchange, cold). `tap` is the sum
of t_h B_h. The two appearances cancel *before* discarding the errors. -/
theorem small_place {c₀ w₀ cY wY cZ prior tap volume det packet ε : ℝ}
    (hp : prior - ε ≤ cY - wY)
    (he : tap + volume - det - packet - ε ≤ wY - w₀ - cZ)
    (hc : cY - c₀ - cZ ≤ tap + ε) :
    prior + volume - det - packet - 3*ε ≤ c₀ - w₀ := by linarith

/-- Predictor arithmetic for the zero flag in the graph metric. -/
theorem graph_price {H : Type} [Fintype H] (e residual R : ℝ) (Δ width metric : H → ℝ)
    (mass : e * ∑ h, Δ h = R) :
    (∑ h, -Δ h * (e * residual + e * metric h - width h)) =
      -residual * R + ∑ h, Δ h * (width h - e * metric h) := by
  rw [← mass, ← mul_assoc, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- D4--D6 interfaces after averaging in L. A tolerance is taken small first
in the metric approximation H, then in calibration at fixed H. `common`
terms have not been cancelled. Scaled determinants need not be units. -/
structure Calibration (V : Type) (ε R outputVolume packetContact outputRate
    packetRate leafBill normBill : ℝ) where
  places : Finset V
  weight : V → ℝ
  nonneg : ∀ v, 0 ≤ weight v
  samples : ℕ
  positive : 0 < samples
  cost : Fin samples → ℝ
  reduced : Fin samples → ℝ
  markers : Fin samples → ℝ
  read : Fin samples → V → ℝ
  substitution : ∀ i η, 0 < η → Nonempty
    (Substitution places weight (cost i) (reduced i) (markers i) η (read i))
  residual : ℝ
  logPrefix : ℝ
  old : ℝ
  leafContact : ℝ
  graph : ℝ
  determinant : ℝ
  dilation : ℝ
  smallLoss : ℝ
  largeLoss : ℝ
  price : (∑ i, (reduced i - cost i)) / samples ≤
    -(residual - logPrefix)*R + outputRate - graph + ε
  fee : (∑ i, markers i) / samples ≤
    residual * R + leafBill + leafContact + old + ε
  split : smallLoss + largeLoss ≤ (∑ i, deficit places weight (cost i) (read i)) / samples
  overlap : R * logPrefix + leafContact + outputVolume - determinant - packetContact - ε ≤ smallLoss
  oldBands : old - ε ≤ largeLoss
  graphLimit : -graph ≤ dilation * R + ε
  scaledDet : determinant ≤ -dilation * R - packetRate + normBill + ε

theorem Calibration.cancel {V : Type} {ε R out c rate paid leaf norms : ℝ}
    (T : Calibration V ε R out c rate paid leaf norms) :
    out ≤ rate + (c - paid + leaf) + norms + 6*ε := by
  have h := sum_le_sum (s := univ) fun i _ => neutral_two_tests T.places T.weight
    (T.cost i) (T.reduced i) (T.markers i) (T.read i) T.nonneg (T.substitution i)
  have hn := T.split.trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
  rw [sum_add_distrib, add_div] at hn
  linarith only [hn,T.price,T.fee,T.overlap,T.oldBands,T.graphLimit,T.scaledDet]

/-- Dcomparison for scalar unit leading restrictions, standard target metric,
zero flags, and original unit level determinants. The local interface is a
pivot *layer* sum, not the desired comparison. The calibration interface
keeps the PF witnesses, archimedean estimates, overlaps and D6 scaling
errors separate. -/
theorem all_scalar_volume_comparison {V X I H A Place : Type}
    [Fintype X] [Fintype A] [LinearOrder A] [Fintype I] [Fintype H]
    (e : ℝ) (width mass contact : V → ℝ) (packet : I → V) (output : H → V)
    (leaves : I → ℝ) (normBill : ℝ) (v : X → Alignment A) (measure : X → ℝ)
    (orders : H → X → A → ℕ)
    (cells : ∀ h, contact (output h) = ∑ x, measure x * (v x).contact (orders h x))
    (calibrated : ∀ ε : ℝ, 0 < ε → Nonempty (Calibration Place ε
      (∑ i, mass (packet i)) (∑ h, ∑ x, measure x * (v x).colength (orders h x))
      (∑ i, contact (packet i)) (∑ h, width (output h) * mass (output h) / e)
      (∑ i, width (packet i) * mass (packet i) / e) (∑ i, leaves i) normBill)) :
    ScalarComparison e width mass contact packet output leaves normBill := by
  unfold ScalarComparison
  simp only [sum_add_distrib, sum_sub_distrib]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T⟩ := calibrated (ε/6) (by positivity)
  have h := T.cancel
  simp_rw [integrated_colength, ← cells] at h
  linarith

end Assembly
end
end Shtukas.Stage3f
