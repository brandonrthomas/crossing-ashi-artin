module

public import Shtukas.FrontBPrimeCorrelation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Independent cell selection (`P/M34637`). The diagonal is *absent* in the shifted
correlation, not in the mass product. There the exact correction is a same-cell covariance. -/

open MeasureTheory
open scoped BigOperators Classical

namespace Shtukas.FrontB.Phase4

/-- A measurable, uniformly bounded real function (bound not fixed in advance). -/
def BoundedMeas (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ K : ℝ, ∀ u, ‖f u‖ ≤ K

namespace BoundedMeas

theorem const_mul {f : ℝ → ℝ} (hf : BoundedMeas f) (a : ℝ) : BoundedMeas (fun u => a * f u) := by
  obtain ⟨K, hK⟩ := hf.2
  exact ⟨measurable_const.mul hf.1, ‖a‖ * K, fun u => by rw [norm_mul]; gcongr; exact hK u⟩

theorem mul {f g : ℝ → ℝ} (hf : BoundedMeas f) (hg : BoundedMeas g) :
    BoundedMeas (fun u => f u * g u) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨L, hL⟩ := hg.2
  refine ⟨hf.1.mul hg.1, K * L, fun u => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hK u) (hL u) (norm_nonneg _) ((norm_nonneg _).trans (hK u))

theorem shift {f : ℝ → ℝ} (hf : BoundedMeas f) (d : ℝ) : BoundedMeas (fun u => f (u - d)) :=
  ⟨hf.1.comp (measurable_id.sub measurable_const), let ⟨K, hK⟩ := hf.2; ⟨K, fun u => hK (u - d)⟩⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} (hf : ∀ i, BoundedMeas (f i)) :
    BoundedMeas (fun u => ∑ i, f i u) := by
  choose K hK using fun i => (hf i).2
  exact ⟨Finset.measurable_sum _ fun i _ => (hf i).1, ∑ i, K i,
    fun u => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hK i u)⟩

theorem intervalIntegrable {f : ℝ → ℝ} (hf : BoundedMeas f) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable f volume 0 T := by
  obtain ⟨K, hK⟩ := hf.2
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (IntegrableOn.of_bound measure_Icc_lt_top hf.1.aestronglyMeasurable K (Filter.Eventually.of_forall hK))

end BoundedMeas

namespace Cell

variable {C S : Type*} [Fintype C] [Fintype S]

/-- Add the abstention choice, allowing input weights of total mass at most one. -/
noncomputable def withAbstention (w : C → S → ℝ) (c : C) : Option S → ℝ
  | none => 1 - ∑ s, w c s
  | some s => w c s

omit [Fintype C] in
theorem withAbstention_properties (w : C → S → ℝ) (hw : ∀ c s, 0 ≤ w c s)
    (hw' : ∀ c, ∑ s, w c s ≤ 1) :
    (∀ c s, 0 ≤ withAbstention w c s) ∧ (∀ c, ∑ s, withAbstention w c s = 1) := by
  refine ⟨fun c s => ?_, fun c => ?_⟩
  · cases s with
    | none => exact sub_nonneg.mpr (hw' c)
    | some s => exact hw c s
  · rw [Fintype.sum_option]
    simp [withAbstention]

noncomputable def weight (p : C → S → ℝ) (a : C → S) : ℝ := ∏ c, p c (a c)
noncomputable def expectation (p : C → S → ℝ) (X : (C → S) → ℝ) : ℝ := ∑ a, weight p a * X a
noncomputable def mean (p : C → S → ℝ) (X : C → S → ℝ) (c : C) : ℝ := ∑ s, p c s * X c s

private theorem expectation_sum {ι : Type*} [Fintype ι] (p : C → S → ℝ) (X : ι → (C → S) → ℝ) :
    expectation p (fun a => ∑ i, X i a) = ∑ i, expectation p (X i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

private theorem expectation_const_mul (p : C → S → ℝ) (r : ℝ) (X : (C → S) → ℝ) :
    expectation p (fun a => r * X a) = r * expectation p X := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem expectation_add (p : C → S → ℝ) (X Y : (C → S) → ℝ) :
    expectation p (fun a => X a + Y a) = expectation p X + expectation p Y := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

private theorem expectation_integral (p : C → S → ℝ) (T : ℝ) (F : (C → S) → ℝ → ℝ)
    (hF : ∀ a, IntervalIntegrable (F a) volume 0 T) :
    expectation p (fun a => ∫ u in (0 : ℝ)..T, F a u) =
      ∫ u in (0 : ℝ)..T, expectation p (fun a => F a u) := by
  unfold expectation
  simp_rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun a _ => (hF a).const_mul _).symm

private theorem expectation_factor (p : C → S → ℝ) (f : C → S → ℝ) :
    expectation p (fun a => ∏ c, f c (a c)) = ∏ c, mean p f c := by
  simp only [expectation, weight, mean, ← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using
    Finset.sum_prod_piFinset (Finset.univ : Finset S) (fun c s => p c s * f c s)

private theorem expectation_oneCell (p : C → S → ℝ) (hp : ∀ c, ∑ s, p c s = 1)
    (X : C → S → ℝ) (i : C) : expectation p (fun a => X i (a i)) = mean p X i := by
  let f (c : C) (s : S) := if c = i then X c s else 1
  have he (a : C → S) : (∏ c, f c (a c)) = X i (a i) := by
    simp only [f]
    rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i)]
  simp_rw [← he]
  rw [expectation_factor]
  have hfi : mean p f i = mean p X i := by simp [mean, f]
  rw [← hfi]
  refine Finset.prod_eq_single_of_mem (f := mean p f) i (Finset.mem_univ _) (fun j _ hj => ?_)
  simp [mean, f, hj, hp]

private theorem expectation_twoCells (p : C → S → ℝ) (hp : ∀ c, ∑ s, p c s = 1)
    (X Y : C → S → ℝ) {i j : C} (hij : i ≠ j) :
    expectation p (fun a => X i (a i) * Y j (a j)) = mean p X i * mean p Y j := by
  let f (c : C) (s : S) := (if c = i then X c s else 1) * (if c = j then Y c s else 1)
  have he (a : C → S) : (∏ c, f c (a c)) = X i (a i) * Y j (a j) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [← he]
  rw [expectation_factor]
  have h (c : C) : mean p f c = (if c = i then mean p X c else 1) * (if c = j then mean p Y c else 1) := by
    by_cases hi : c = i
    · subst c; simp [f, mean, hij]
    · by_cases hj : c = j
      · subst c; simp [f, mean, hi]
      · simp [f, mean, hi, hj, hp]
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- Product-of-sums expectation: off-diagonal factors, diagonal covariance. -/
theorem expectation_mixed (p : C → S → ℝ) (hp : ∀ c, ∑ s, p c s = 1) (X Y : C → S → ℝ) :
    expectation p (fun a => (∑ i, X i (a i)) * ∑ j, Y j (a j)) =
      (∑ i, mean p X i) * (∑ j, mean p Y j) +
        ∑ i, (mean p (fun c s => X c s * Y c s) i - mean p X i * mean p Y i) := by
  simp_rw [Finset.sum_mul_sum, expectation_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : C) : expectation p (fun a => X i (a i) * Y j (a j)) =
      mean p X i * mean p Y j + (if j = i then
        mean p (fun c s => X c s * Y c s) i - mean p X i * mean p Y i else 0) := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, add_sub_cancel]
      exact expectation_oneCell p hp (fun c s => X c s * Y c s) i
    · rw [ite_eq_right hj, add_zero]; exact expectation_twoCells p hp X Y (Ne.symm hj)
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {G : Type*} [Group G] [Fintype G]

noncomputable def realization (X : C → S → G → ℝ → ℝ) (a : C → S) (τ : G) (u : ℝ) : ℝ :=
  ∑ c, X c (a c) τ u
noncomputable def expected (p : C → S → ℝ) (X : C → S → G → ℝ → ℝ) (τ : G) (u : ℝ) : ℝ :=
  ∑ c, ∑ s, p c s * X c s τ u

omit [Group G] [Fintype G] in
private theorem shifted_product (p : C → S → ℝ) (hp : ∀ c, ∑ s, p c s = 1)
    (X : C → S → G → ℝ → ℝ) (a Δ : C → ℝ)
    (hX : ∀ c s τ u, X c s τ u ≠ 0 → u ∈ Set.Icc (a c) (a c + Δ c))
    (τ σ : G) (u d : ℝ) (hd : ∀ c, Δ c < d) :
    expectation p (fun b => realization X b τ (u - d) * realization X b σ u) =
      expected p X τ (u - d) * expected p X σ u := by
  have hz (c : C) (s s' : S) : X c s τ (u - d) * X c s' σ u = 0 := by
    by_contra h
    have h1 := (hX c s τ (u - d) (left_ne_zero_of_mul h)).1
    have h2 := (hX c s' σ u (right_ne_zero_of_mul h)).2
    linarith [hd c]
  have hz' (c : C) : (∑ s, p c s * X c s τ (u - d)) * (∑ s, p c s * X c s σ u) = 0 := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => ?_
    linear_combination p c s * p c s' * hz c s s'
  unfold realization expected
  rw [expectation_mixed p hp (fun c s => X c s τ (u - d)) (fun c s => X c s σ u)]
  simp [mean, hz, hz']

/-- Expectation commutes exactly with the shifted prime correlation. Disjointness
of *different* cells is not needed for the identity; it can be used to obtain the
raw bound for each realization. -/
theorem expectation_primeCorrelation (sh : G → ℕ → ℝ) (K₀ : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (p : C → S → ℝ) (hp : ∀ c, ∑ s, p c s = 1) (X : C → S → G → ℝ → ℝ)
    (a Δ : C → ℝ) (hΔ : ∀ c, Δ c < Real.log 2)
    (hX : ∀ c s τ u, X c s τ u ≠ 0 → u ∈ Set.Icc (a c) (a c + Δ c))
    (hb : ∀ c s τ, BoundedMeas (X c s τ)) :
    expectation p (fun b => primeCorrelation sh K₀ T (realization X b)) =
      primeCorrelation sh K₀ T (expected p X) := by
  have hB b τ : BoundedMeas (realization X b τ) := BoundedMeas.sum fun c => hb c (b c) τ
  unfold primeCorrelation dampedCorrelation expectation
  -- Pull the expectation through the finite prime, power and group sums.
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
  have hl : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hD c : Δ c < (j : ℝ) * Real.log q :=
    (hΔ c).trans_le (hl.trans (le_mul_of_one_le_left ((Real.log_pos (by norm_num)).le.trans hl) hj1))
  let d := (j : ℝ) * Real.log q
  let h (b : C → S) (u : ℝ) : ℝ := realization X b τ (u - d) * realization X b (g ^ j * τ) u * Real.exp (-u)
  have hi b : IntervalIntegrable (h b) volume 0 T :=
    ((((hB b τ).shift d).mul (hB b (g ^ j * τ))).intervalIntegrable hT).mul_continuousOn (by fun_prop)
  have he : expectation p (fun b => ∫ u in (0 : ℝ)..T, h b u) =
      ∫ u in (0 : ℝ)..T, expected p X τ (u - d) * expected p X (g ^ j * τ) u * Real.exp (-u) := by
    rw [expectation_integral p T _ hi]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [h, expectation, ← mul_assoc, ← Finset.sum_mul]
    simpa only [expectation, mul_assoc] using
      congrArg (· * Real.exp (-u)) (shifted_product p hp X a Δ hX τ (g ^ j * τ) u _ hD)
  let k := Real.log q * Real.exp (-(0 * (j : ℝ) * Real.log q))
  change (∑ b, weight p b * (k * (sh g q * ∫ u in (0 : ℝ)..T, h b u))) =
    k * (sh g q * ∫ u in (0 : ℝ)..T, expected p X τ (u - d) * expected p X (g ^ j * τ) u * Real.exp (-u))
  rw [← he]
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def rMass (T : ℝ) (r : ℝ → ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ τ, ∫ u in (0 : ℝ)..T, f τ u * r u

omit [Fintype S] [Group G] in
private theorem rMass_realization (T : ℝ) (hT : 0 ≤ T) (r : ℝ → ℝ) (hr : Continuous r)
    (X : C → S → G → ℝ → ℝ) (hb : ∀ c s τ, BoundedMeas (X c s τ)) (b : C → S) :
    rMass T r (realization X b) = ∑ c, rMass T r (X c (b c)) := by
  unfold rMass realization
  simp_rw [Finset.sum_mul, intervalIntegral.integral_finsetSum fun c _ =>
    ((hb c (b c) _).intervalIntegrable hT).mul_continuousOn hr.continuousOn]
  exact Finset.sum_comm

omit [Group G] in
private theorem rMass_expected (T : ℝ) (hT : 0 ≤ T) (r : ℝ → ℝ) (hr : Continuous r)
    (p : C → S → ℝ) (X : C → S → G → ℝ → ℝ) (hb : ∀ c s τ, BoundedMeas (X c s τ)) :
    rMass T r (expected p X) = ∑ c, mean p (fun c s => rMass T r (X c s)) c := by
  have hi c s τ := ((hb c s τ).intervalIntegrable hT).mul_continuousOn hr.continuousOn
  have hj (c : C) (τ : G) :
      IntervalIntegrable (fun u => ∑ s, p c s * (X c s τ u * r u)) volume 0 T := by
    simpa only [Finset.sum_mul, mul_assoc] using
      ((BoundedMeas.sum (fun s => (hb c s τ).const_mul (p c s))).intervalIntegrable hT).mul_continuousOn
        hr.continuousOn
  unfold rMass expected mean
  simp_rw [Finset.sum_mul, mul_assoc,
    intervalIntegral.integral_finsetSum (fun c _ => hj c _),
    intervalIntegral.integral_finsetSum (fun s _ => (hi _ s _).const_mul _),
    intervalIntegral.integral_const_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Group G] in
private theorem rMass_one (T : ℝ) (f : G → ℝ → ℝ) : rMass T (fun _ => 1) f = mass T f := by
  simp [rMass, mass]

/-- Exact average bound. `A_i, B_i` are weighted and unweighted masses, respectively.
The normalized covariance comes with coefficient one, not a loss in `1/|G|`. -/
theorem average_bound (sh : G → ℕ → ℝ) (K₀ : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (p : C → S → ℝ) (hp0 : ∀ c s, 0 ≤ p c s) (hp : ∀ c, ∑ s, p c s = 1)
    (X : C → S → G → ℝ → ℝ) (a Δ : C → ℝ) (hΔ : ∀ c, Δ c < Real.log 2)
    (hX : ∀ c s τ u, X c s τ u ≠ 0 → u ∈ Set.Icc (a c) (a c + Δ c))
    (hb : ∀ c s τ, BoundedMeas (X c s τ)) (err : (C → S) → ℝ)
    (hraw : ∀ b, primeCorrelation sh K₀ T (realization X b) ≤
      trivialMassTerm T (realization X b) + err b) :
    primeCorrelation sh K₀ T (expected p X) ≤ trivialMassTerm T (expected p X) +
      (∑ c, (mean p (fun c s => weightedMass T (X c s) * mass T (X c s)) c -
        mean p (fun c s => weightedMass T (X c s)) c * mean p (fun c s => mass T (X c s)) c)) /
          Fintype.card G + expectation p err := by
  rw [← expectation_primeCorrelation sh K₀ hT p hp X a Δ hΔ hX hb]
  have h : expectation p (fun b => primeCorrelation sh K₀ T (realization X b)) ≤
      expectation p (fun b => trivialMassTerm T (realization X b) + err b) :=
    Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hraw b)
      (show 0 ≤ weight p b from Finset.prod_nonneg fun c _ => hp0 c (b c)))
  rw [expectation_add] at h
  unfold trivialMassTerm at h ⊢
  simp only [div_eq_inv_mul] at h
  rw [expectation_const_mul] at h
  simp_rw [← rMass_one T] at h
  change expectation p _ ≤ (Fintype.card G : ℝ)⁻¹ * expectation p (fun b =>
    rMass T (fun u => Real.exp (-u)) (realization X b) * rMass T (fun _ => 1) (realization X b)) +
    expectation p err at h
  simp_rw [rMass_realization T hT (fun u => Real.exp (-u)) (by fun_prop) X hb,
    rMass_realization T hT (fun _ => 1) continuous_const X hb] at h
  rw [expectation_mixed p hp (fun c s => rMass T (fun u => Real.exp (-u)) (X c s))
    (fun c s => rMass T (fun _ => 1) (X c s))] at h
  simp_rw [← rMass_expected T hT (fun u => Real.exp (-u)) (by fun_prop) p X hb,
    ← rMass_expected T hT (fun _ => 1) continuous_const p X hb, rMass_one] at h
  change expectation p _ ≤ (Fintype.card G : ℝ)⁻¹ *
    (weightedMass T (expected p X) * mass T (expected p X) + _) + expectation p err at h
  simpa only [mul_add, div_eq_inv_mul, rMass, weightedMass, mass] using h

/-- The raw subprobability version, with the nonnegative product of means discarded.
The added one-cell term has coefficient exactly one (inside the normalization by `|G|`). -/
theorem average_bound_subprobability (sh : G → ℕ → ℝ) (K₀ : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (w : C → S → ℝ) (hw : ∀ c s, 0 ≤ w c s) (hw' : ∀ c, ∑ s, w c s ≤ 1)
    (X : C → S → G → ℝ → ℝ) (a Δ : C → ℝ) (hΔ : ∀ c, Δ c < Real.log 2)
    (hX : ∀ c s τ u, X c s τ u ≠ 0 → u ∈ Set.Icc (a c) (a c + Δ c))
    (hb : ∀ c s τ, BoundedMeas (X c s τ)) (hpos : ∀ c s τ u, 0 ≤ X c s τ u)
    (err : (C → Option S) → ℝ)
    (hraw : ∀ b, primeCorrelation sh K₀ T (realization (fun c s => s.elim 0 (X c)) b) ≤
      trivialMassTerm T (realization (fun c s => s.elim 0 (X c)) b) + err b) :
    primeCorrelation sh K₀ T (expected w X) ≤ trivialMassTerm T (expected w X) +
      (∑ c, ∑ s, w c s * (weightedMass T (X c s) * mass T (X c s))) / Fintype.card G +
      expectation (withAbstention w) err := by
  let Y (c : C) (s : Option S) := s.elim 0 (X c)
  have hym c s τ : BoundedMeas (Y c s τ) := by
    cases s with
    | none => exact ⟨measurable_const, 0, by simp [Y]⟩
    | some s => exact hb c s τ
  have hys c s τ u (h : Y c s τ u ≠ 0) : u ∈ Set.Icc (a c) (a c + Δ c) := by
    cases s with
    | none => exact (h rfl).elim
    | some s => exact hX c s τ u h
  have he : expected (withAbstention w) Y = expected w X := by
    funext τ u
    simp [expected, Fintype.sum_option, Y, withAbstention]
  obtain ⟨hp, hp'⟩ := withAbstention_properties w hw hw'
  have h := average_bound sh K₀ hT _ hp hp' Y a Δ hΔ hys hym err hraw
  rw [he] at h
  have hdiag c : mean (withAbstention w) (fun c s => weightedMass T (Y c s) * mass T (Y c s)) c -
      mean (withAbstention w) (fun c s => weightedMass T (Y c s)) c *
        mean (withAbstention w) (fun c s => mass T (Y c s)) c ≤
        ∑ s, w c s * (weightedMass T (X c s) * mass T (X c s)) := by
    rw [show mean (withAbstention w) (fun c s => weightedMass T (Y c s) * mass T (Y c s)) c =
      ∑ s, w c s * (weightedMass T (X c s) * mass T (X c s)) by
        simp [mean, Fintype.sum_option, Y, withAbstention, weightedMass, mass]]
    apply sub_le_self
    apply mul_nonneg
    · apply Finset.sum_nonneg
      intro s _
      apply mul_nonneg (hp c s)
      apply Finset.sum_nonneg
      intro τ _
      apply intervalIntegral.integral_nonneg hT
      intro u _
      cases s with
      | none => simp [Y]
      | some s => exact mul_nonneg (hpos c s τ u) (Real.exp_pos _).le
    · apply Finset.sum_nonneg
      intro s _
      apply mul_nonneg (hp c s)
      apply Finset.sum_nonneg
      intro τ _
      apply intervalIntegral.integral_nonneg hT
      intro u _
      cases s with
      | none => exact le_rfl
      | some s => exact hpos c s τ u
  linarith [div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun c _ => hdiag c)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card G))]

end Cell
end Shtukas.FrontB.Phase4
