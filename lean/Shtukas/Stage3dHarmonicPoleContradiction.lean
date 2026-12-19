module

public import Shtukas.Stage3aMinimalArtinHost
public import Shtukas.Stage3dComplementaryFiltration

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3d

open Finset MeasureTheory Filter Complex
open scoped BigOperators ENNReal Topology
open Shtukas.FrontB Shtukas.FrontB.Phase4 Shtukas.Stage3a

noncomputable section

/-- The factor on the imaginary axis in the Laplace transform of the bump
correlation. The other factor is the complex conjugate of this one. -/
def bumpFactor (β γ : ℝ) : ℂ :=
  (1 - Complex.exp (-((1 / 2 : ℂ) + (γ : ℂ) * I) * (β : ℂ))) / ((1 / 2 : ℂ) + (γ : ℂ) * I)

def bumpMultiplier (β γ : ℝ) : ℝ :=
  ‖1 - Complex.exp (-((1 / 2 : ℂ) + (γ : ℂ) * I) * (β : ℂ))‖ ^ 2 / (1 / 4 + γ ^ 2)

theorem bumpMultiplier_pos {β : ℝ} (hβ : 0 < β) (γ : ℝ) : 0 < bumpMultiplier β γ := by
  unfold bumpMultiplier
  have h : ‖Complex.exp (-((1 / 2 : ℂ) + (γ : ℂ) * I) * (β : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [Complex.mul_re, Complex.mul_im] using (show -(1 / 2 : ℝ) * β < 0 by nlinarith)
  have hn : (1 - Complex.exp (-((1 / 2 : ℂ) + (γ : ℂ) * I) * (β : ℂ))) ≠ 0 := by
    intro hz
    rw [← sub_eq_zero.mp hz, norm_one] at h
    exact (lt_irrefl _ h)
  exact div_pos (pow_pos (norm_pos_iff.mpr hn) _) (by positivity)

theorem bumpFactor_norm_sq (β γ : ℝ) : ‖bumpFactor β γ‖ ^ 2 = bumpMultiplier β γ := by
  unfold bumpFactor bumpMultiplier
  rw [norm_div, div_pow, Complex.sq_norm (((1 / 2 : ℂ) + (γ : ℂ) * I)), Complex.normSq_apply]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem bumpFactor_conj (β γ : ℝ) : bumpFactor β (-γ) = starRingEnd ℂ (bumpFactor β γ) := by
  unfold bumpFactor
  simp only [map_div₀, map_one, map_sub, ← Complex.exp_conj, map_mul, map_neg,
    map_add, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, Complex.conj_ofNat]
  ring_nf

theorem bumpMultiplier_imaginary (β γ : ℝ) :
    bumpFactor β γ * bumpFactor β (-γ) = (bumpMultiplier β γ : ℂ) := by
  rw [bumpFactor_conj, Complex.mul_conj, ← Complex.sq_norm, bumpFactor_norm_sq]

/-- The phase average is valid for arbitrary complex coefficients, at every
height; no reality assumption on the character or the coefficient. -/
theorem two_phase (z w : ℂ) :
    (z.re * w.re + (I * z).re * (I * w).re) / 2 = (z * starRingEnd ℂ w).re / 2 := by
  simp [Complex.mul_re]

theorem earlier_phase_orientation (z w e₁ e₂ : ℂ) :
    ((z * e₁) * starRingEnd ℂ (w * e₂)).re =
      ((starRingEnd ℂ z * w) * (starRingEnd ℂ e₁ * e₂)).re := by
  rw [← Complex.conj_re (((z * e₁) * starRingEnd ℂ (w * e₂)))]
  simp only [map_mul, Complex.conj_conj]
  congr 1
  ring

section Triangle

private def upTriangle : Set (ℝ × ℝ) := {p | p.1 < p.2}
private def downTriangle : Set (ℝ × ℝ) := {p | p.2 < p.1}

private theorem up_measurable : MeasurableSet upTriangle :=
  measurableSet_lt measurable_fst measurable_snd

private theorem down_measurable : MeasurableSet downTriangle :=
  measurableSet_lt measurable_snd measurable_fst

private theorem diagonal_null (ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] :
    (ν.prod ν) (Set.diagonal ℝ) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have hh (x : ℝ) : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
    ext y; simp [Set.diagonal, eq_comm]
  simp [hh]

/-- A genuine measure-theoretic half-square, with the diagonal discarded only
because the measure is atomless. In particular `ν` can be restricted Lebesgue
measure on a finite interval or on the entire positive half-line. -/
theorem half_square (ν : Measure ℝ) [SFinite ν] [NullSingletonClass ν] (f : ℝ → ℝ) (hf : Integrable f ν) :
    (∫ u, ∫ s in Set.Ioi u, f u * f s ∂ν ∂ν) = (∫ u, f u ∂ν) ^ 2 / 2 := by
  let g : ℝ × ℝ → ℝ := fun p => f p.1 * f p.2
  have hg : Integrable g (ν.prod ν) := hf.mul_prod hf
  have hswap : (∫ p in downTriangle, g p ∂(ν.prod ν)) = ∫ p in upTriangle, g p ∂(ν.prod ν) := by
    rw [← integral_indicator down_measurable, ← integral_indicator up_measurable]
    rw [← integral_prod_swap (upTriangle.indicator g)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by
      change downTriangle.indicator g p = upTriangle.indicator g p.swap
      by_cases hp : p ∈ downTriangle
      · have h' : p.swap ∈ upTriangle := hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem h']
        exact mul_comm _ _
      · have h' : p.swap ∉ upTriangle := hp
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem h']
  have he : upTriangle ∪ downTriangle =ᵐ[ν.prod ν] Set.univ := by
    have h : ∀ᵐ p : ℝ × ℝ ∂ν.prod ν, p ∉ Set.diagonal ℝ := by
      rw [ae_iff]
      simp only [not_not]
      exact diagonal_null ν
    filter_upwards [h] with p hp
    have hn : p.1 ≠ p.2 := hp
    exact iff_of_true (lt_or_gt_of_ne hn) (Set.mem_univ p)
  have hd : Disjoint upTriangle downTriangle := Set.disjoint_left.mpr fun _ h₁ h₂ =>
    (show _ < _ from h₁).not_ge (show _ < _ from h₂).le
  have hsplit := setIntegral_union hd down_measurable hg.integrableOn hg.integrableOn
  rw [setIntegral_congr_set he, setIntegral_univ, hswap] at hsplit
  have hp : (∫ p, g p ∂(ν.prod ν)) = (∫ u, f u ∂ν) ^ 2 := by
    simpa only [g, pow_two] using integral_prod_mul (μ := ν) (ν := ν) f f
  have htri : (∫ p in upTriangle, g p ∂(ν.prod ν)) = ∫ u, ∫ s in Set.Ioi u, f u * f s ∂ν ∂ν := by
    rw [← integral_indicator up_measurable,
      integral_prod _ (hg.integrableOn.integrable_indicator up_measurable)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    change (∫ s, upTriangle.indicator g (u, s) ∂ν) = ∫ s in Set.Ioi u, f u * f s ∂ν
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
  linarith

/-- The exact damped harmonic envelope from Stage 3d. -/
def dampedWeight (ε u : ℝ) : ℝ := Real.exp (-ε * u) / (1 + u)

theorem dampedWeight_integrable {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (dampedWeight ε) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0
  refine h.mono' ?_ ?_
  · unfold dampedWeight
    exact (by fun_prop : Measurable (fun u : ℝ => Real.exp (-ε * u) / (1 + u))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hpos : 0 < 1 + u := by linarith [show 0 < u from hu]
    rw [dampedWeight, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ hpos).2 (by nlinarith [Real.exp_pos (-ε * u), show 0 < u from hu])

theorem damped_half_square {ε : ℝ} (hε : 0 < ε) :
    (∫ u in Set.Ioi 0, ∫ s in Set.Ioi u, dampedWeight ε u * dampedWeight ε s) =
      (∫ u in Set.Ioi 0, dampedWeight ε u) ^ 2 / 2 := by
  have h := half_square (volume.restrict (Set.Ioi (0 : ℝ))) (dampedWeight ε) (dampedWeight_integrable hε)
  rw [← h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr]
  exact Set.Ioi_subset_Ioi (show 0 ≤ u from le_of_lt hu)

/-- The same identity in delay coordinates, without a finite-window error. -/
theorem damped_half_square_delay {ε : ℝ} (hε : 0 < ε) :
    (∫ u in Set.Ioi 0, ∫ x in Set.Ioi 0, dampedWeight ε u * dampedWeight ε (u + x)) =
      (∫ u in Set.Ioi 0, dampedWeight ε u) ^ 2 / 2 := by
  rw [← damped_half_square hε]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  let f (s : ℝ) := dampedWeight ε u * dampedWeight ε s
  let E : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft u
  have hp : Measure.map E volume = volume := (measurePreserving_add_left volume u).map_eq
  have he : E ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by
    ext x
    change u < u + x ↔ 0 < x
    constructor <;> intro h <;> linarith
  have h := E.measurableEmbedding.setIntegral_map (μ := volume) f (Set.Ioi u)
  rw [hp, he] at h
  exact h.symm

end Triangle

section Powers

variable {G : Type*} [Group G] [Fintype G]

open Classical in
/-- The power pushforward of the probability mass of a Frobenius class. -/
def powerMass (w : G → ℂ) (j : ℕ) (c : G) : ℂ := ∑ d with d ^ j = c, w d

theorem powerMass_pair (w χ : G → ℂ) (j : ℕ) :
    ∑ c, powerMass w j c * χ c = ∑ d, w d * χ (d ^ j) := by
  classical
  unfold powerMass
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp [eq_comm]

theorem powerMass_trivial (w : G → ℂ) (j : ℕ) (hw : ∑ d, w d = 1) :
    ∑ c, powerMass w j c = 1 := by
  simpa using (powerMass_pair w (fun _ => 1) j).trans (by simpa using hw)

theorem powerMass_character (w χ : G → ℂ) (frob : G) (j : ℕ) (hw : ∑ d, w d = 1)
    (hc : ∀ d, w d ≠ 0 → χ (d ^ j) = χ (frob ^ j)) :
    ∑ c, powerMass w j c * χ c = χ (frob ^ j) := by
  rw [powerMass_pair, ← one_mul (χ (frob ^ j)), ← hw, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : w d = 0
  · simp [hd]
  · rw [hc d hd]

/-- The trivial-character series is literally the unlabeled prime-power
series, termwise. The arithmetic identification is the rational Euler product. -/
theorem trivial_euler_coefficients {ι : Type*} (w : ι → G → ℂ) (power : ι → ℕ) (f : ι → ℂ)
    (h : ∀ i, ∑ d, w i d = 1) :
    (∑' i, (∑ c, powerMass (w i) (power i) c) * f i) = ∑' i, f i := by
  congr 1
  funext i
  rw [powerMass_trivial _ _ (h i), one_mul]

/-- In the promoted class log-derivative model, the trivial-character read
has the rational von Mangoldt coefficient at each good prime power. -/
theorem promoted_trivial_series_term (sh : G → ℕ → ℝ) (s : ℂ) (pj : ℕ × ℕ)
    (h : ∑ c, sh c pj.1 = 1) :
    (∑ c, classSeriesTerm sh c s pj) =
      if pj.1.Prime ∧ 1 ≤ pj.2 then (Real.log pj.1 : ℂ) *
        (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) else 0 := by
  classical
  let w (d : G) : ℂ := sh d pj.1
  have hw : ∑ d, w d = 1 := by
    dsimp [w]
    exact_mod_cast h
  have he (c : G) : ((∑ d with d ^ pj.2 = c, sh d pj.1 : ℝ) : ℂ) = powerMass w pj.2 c := by
    simp [powerMass, w]
  unfold classSeriesTerm
  split_ifs
  · simp only [Complex.ofReal_mul, he]
    rw [← sum_mul, ← mul_sum, powerMass_trivial _ _ hw, mul_one]
  · simp

/-- Time reflection together with group inversion yields right translation.
The class average turns right translation back into left translation. -/
theorem class_right_to_left (w : G → ℝ) (h : ∀ t c, w (t * c * t⁻¹) = w c)
    (j : ℕ) (F : G → G → ℝ) :
    ∑ t, ∑ c, w c * F t (t * c ^ j) = ∑ t, ∑ c, w c * F t (c ^ j * t) := by
  refine sum_congr rfl fun t _ => ?_
  refine Fintype.sum_equiv ((MulAut.conj t).toEquiv) _ _ fun c => ?_
  change w c * F t (t * c ^ j) = w (t * c * t⁻¹) * F t (((MulAut.conj t) c) ^ j * t)
  rw [h, ← map_pow]
  simp [MulAut.conj_apply, mul_assoc]

end Powers

section Reflection

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
/-- Reverse time and invert labels together. Reversing time alone would
replace the power class by its inverse. -/
def reflectedProfile (T : ℝ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun t u => F t⁻¹ (T - u)

private theorem overlap_interval_translation {f₁ f₂ : ℝ → ℝ} {d T : ℝ}
    (hd : 0 ≤ d) (hT : 0 ≤ T)
    (h₁ : ∀ x ∉ Set.Icc 0 T, f₁ x = 0) (h₂ : ∀ x ∉ Set.Icc 0 T, f₂ x = 0) :
    (∫ x in d..T+d, f₁ (x-d) * f₂ x) = ∫ x in (0 : ℝ)..T, f₁ (x-d) * f₂ x := by
  let f (x : ℝ) := f₁ (x-d) * f₂ x
  have h (x : ℝ) (hx : d ≤ x ∧ x ≤ T → False) : f x = 0 := by
    by_cases hh : d ≤ x
    · exact mul_eq_zero_of_right _ (h₂ x (fun hm => hx ⟨hh, hm.2⟩))
    · exact mul_eq_zero_of_left (h₁ (x-d) (fun hm => hh (by linarith [hm.1]))) _
  change (∫ x in d..T+d, f x) = ∫ x in (0 : ℝ)..T, f x
  rw [intervalIntegral.integral_of_le (show d ≤ T+d by linarith), intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have h₃ : ∀ x ∉ Set.Icc d (T+d), f x = 0 := fun x hx =>
    h x (fun hx' => hx ⟨hx'.1, by linarith [hx'.2]⟩)
  have h₄ : ∀ x ∉ Set.Icc 0 T, f x = 0 := fun x hx =>
    h x (fun hx' => hx ⟨hd.trans hx'.1, hx'.2⟩)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₃, setIntegral_eq_integral_of_forall_compl_eq_zero h₄]

/-- Exact delay reversal at fixed `c`, before applying the central weights. -/
theorem reflected_delay {T d : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (c : G) (F : G → ℝ → ℝ)
    (hs : ∀ t u, u ∉ Set.Icc 0 T → F t u = 0) :
    delayedForm T d c (reflectedProfile T F) (reflectedProfile T F) =
      ∑ t : G, ∫ v in (0 : ℝ)..T, F t (v-d) * F (t*c) v := by
  unfold delayedForm
  refine Fintype.sum_equiv ((Equiv.mulLeft c).trans (Equiv.inv G)) _ _ fun t => ?_
  change (∫ u in (0 : ℝ)..T, F t⁻¹ (T-(u-d)) * F (c*t)⁻¹ (T-u)) =
    ∫ v in (0 : ℝ)..T, F (c*t)⁻¹ (v-d) * F ((c*t)⁻¹*c) v
  have hp : (c*t)⁻¹*c = t⁻¹ := by group
  rw [hp]
  let f (v : ℝ) := F (c*t)⁻¹ (v-d) * F t⁻¹ v
  calc
    _ = ∫ u in (0 : ℝ)..T, f (T+d-u) := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [f]
      rw [show T+d-u-d = T-u by ring, show T+d-u = T-(u-d) by ring, mul_comm]
    _ = ∫ u in d..T+d, f u := by
      rw [intervalIntegral.integral_comp_sub_left]
      rw [show T+d-T = d by ring, sub_zero]
    _ = _ := overlap_interval_translation hd hT (hs _) (hs _)

theorem reflected_central_delay {T d : ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T) (w : G → ℝ)
    (hc : ∀ t c, w (t * c * t⁻¹) = w c) (j : ℕ) (F : G → ℝ → ℝ)
    (hs : ∀ t u, u ∉ Set.Icc 0 T → F t u = 0) :
    ∑ c : G, w c * delayedForm T d (c^j) (reflectedProfile T F) (reflectedProfile T F) =
      ∑ c : G, w c * delayedForm T d (c^j) F F := by
  have h (c : G) := reflected_delay hd hT (c^j) F hs
  simp_rw [h]
  conv_rhs => unfold delayedForm
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact class_right_to_left w hc j (fun a b => ∫ v in (0 : ℝ)..T, F a (v-d) * F b v)

private theorem corr_unweight (T d : ℝ) (c : G) (F : G → ℝ → ℝ) :
    (∑ τ : G, ∫ u in (0 : ℝ)..T,
      primeProfile F τ (u-d) * primeProfile F (c*τ) u * Real.exp (-u)) =
      Real.exp (-d/2) * delayedForm T d c F F := by
  unfold delayedForm
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [primeProfile]
  have he : Real.exp ((u-d)/2) * Real.exp (u/2) * Real.exp (-u) = Real.exp (-d/2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [← he]
  ring

/-- Reflection invariance for the exact promoted prime sum, all powers. -/
theorem reflected_primeCorrelation {T : ℝ} (hT : 0 ≤ T) (sh : G → ℕ → ℝ) (K : ℕ)
    (hc : ∀ t c p, sh (t * c * t⁻¹) p = sh c p) (F : G → ℝ → ℝ)
    (hs : ∀ t u, u ∉ Set.Icc 0 T → F t u = 0) :
    primeCorrelation sh K T (primeProfile (reflectedProfile T F)) =
      primeCorrelation sh K T (primeProfile F) := by
  unfold primeCorrelation dampedCorrelation
  refine sum_congr rfl fun p hp => sum_congr rfl fun j _ => ?_
  have hp' := (mem_filter.mp hp).2.1
  have hd : 0 ≤ (j : ℝ) * Real.log p := mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
  simp_rw [corr_unweight]
  congr 1
  simp_rw [mul_left_comm (sh _ _) (Real.exp _), ← mul_sum]
  rw [reflected_central_delay hd hT (fun c => sh c p) (fun t c => hc t c p) j F hs]

private def expMoment (T a : ℝ) (F : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, Real.exp (a*u) * F τ u

private theorem expMoment_reflect (T a : ℝ) (F : G → ℝ → ℝ) :
    expMoment T a (reflectedProfile T F) = Real.exp (a*T) * expMoment T (-a) F := by
  unfold expMoment
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun τ => ?_
  rw [← intervalIntegral.integral_const_mul]
  let f (v : ℝ) := Real.exp (a*T) * (Real.exp (-a*v) * F τ⁻¹ v)
  change (∫ u in (0 : ℝ)..T, Real.exp (a*u) * F τ⁻¹ (T-u)) = ∫ u in (0 : ℝ)..T, f u
  calc
    _ = ∫ u in (0 : ℝ)..T, f (T-u) := by
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [f]
      rw [← mul_assoc, ← Real.exp_add, show a*T+-a*(T-u)=a*u by ring]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

omit [Group G] in
private theorem mass_moment (T : ℝ) (F : G → ℝ → ℝ) :
    mass T (primeProfile F) = expMoment T (1/2) F := by
  unfold mass expMoment
  refine sum_congr rfl fun τ _ => intervalIntegral.integral_congr fun u _ => ?_
  rw [primeProfile, show u / 2 = 1 / 2 * u by ring]

omit [Group G] in
private theorem weighted_moment (T : ℝ) (F : G → ℝ → ℝ) :
    weightedMass T (primeProfile F) = expMoment T (-(1/2)) F := by
  unfold weightedMass expMoment
  refine sum_congr rfl fun τ _ => intervalIntegral.integral_congr fun u _ => ?_
  rw [primeProfile, mul_right_comm, ← Real.exp_add, show u/2 + -u = -(1/2)*u by ring]

/-- The two real moments swap, with reciprocal exponential factors. -/
theorem reflected_trivialMass (T : ℝ) (F : G → ℝ → ℝ) :
    trivialMassTerm T (primeProfile (reflectedProfile T F)) = trivialMassTerm T (primeProfile F) := by
  simp only [trivialMassTerm, weighted_moment, mass_moment, expMoment_reflect, neg_neg]
  have he : Real.exp (-(1/2)*T) * Real.exp (1/2*T) = 1 := by
    rw [← Real.exp_add, show -(1/2)*T + 1/2*T = (0 : ℝ) by ring, Real.exp_zero]
  congr 1
  calc
    _ = (Real.exp (-(1/2)*T) * Real.exp (1/2*T)) *
        (expMoment T (-(1/2)) F * expMoment T (1/2) F) := by ring
    _ = _ := by rw [he, one_mul]

end Reflection

section Contradiction

/-- Cofinal quadratic blowup using the promoted one-sided gap lemma. -/
theorem cofinal_linear_quadratic {ι : Type*} (B test : ι → ℝ) {k C D : ℝ} (hk : 0 < k)
    (hB : ∀ R : ℝ, ∃ i, R ≤ B i) (hup : ∀ i, test i ≤ C * (1 + B i))
    (hlow : ∀ i, k * B i ^ 2 ≤ test i + D) : False := by
  apply quadratic_gap_with_linear_error (κ := k) (C := |D| + |C|) (K := 0) hk (fun _ => 0)
  · intro R
    obtain ⟨i, hi⟩ := hB (max R 1)
    have hb : 1 ≤ B i := (le_max_right _ _).trans hi
    refine ⟨B i, (le_max_left _ _).trans hi, ?_⟩
    have he := mul_le_mul_of_nonneg_right (le_abs_self C) (show 0 ≤ 1 + B i by linarith)
    have hd := mul_nonneg (abs_nonneg D) (show 0 ≤ B i by linarith)
    nlinarith [hlow i, hup i, le_abs_self D]
  · intro _ _; simp

/-- Applies to (8) with `k = E * W(iγ) / (4d)` and to (10) with
`k = E / (4d)`. The input remainder can be one-sided and linear. -/
theorem order_nonneg_from_harmonic {ι : Type*} (B test : ι → ℝ) {k order C D E : ℝ} (hk : 0 < k)
    (hB : ∀ R : ℝ, ∃ i, R ≤ B i) (hup : ∀ i, test i ≤ C * (1 + B i))
    (herror : ∀ i, |test i + k * order * B i ^ 2| ≤ D + E * (1 + B i)) : 0 ≤ order := by
  by_contra! hneg
  refine cofinal_linear_quadratic B (fun i => test i + E * (1 + B i))
    (k := -(k * order)) (C := C + E) (D := D) (neg_pos.mpr (mul_neg_of_pos_of_neg hk hneg)) hB ?_ ?_
  · intro i
    nlinarith [hup i]
  · intro i
    have h := (neg_abs_le (test i + k * order * B i ^ 2)).trans' (neg_le_neg (herror i))
    linarith

theorem order_nonneg_from_two_phases {ι : Type*} (B T₁ Tᵢ : ι → ℝ) {E d order C D : ℝ}
    (hE : 0 < E) (hd : 0 < d) (hB : ∀ R : ℝ, ∃ i, R ≤ B i)
    (h₁ : ∀ i, T₁ i ≤ C * (1 + B i)) (hᵢ : ∀ i, Tᵢ i ≤ C * (1 + B i))
    (hsigned : ∀ i, |(T₁ i + Tᵢ i) / 2 + E / (4 * d) * order * B i ^ 2| ≤ D) : 0 ≤ order := by
  refine order_nonneg_from_harmonic B (fun i => (T₁ i + Tᵢ i) / 2)
    (by positivity : 0 < E / (4 * d)) hB (C := C) (D := D)
    (fun i => by linarith [h₁ i, hᵢ i]) (E := 0) ?_
  intro i
  simpa using hsigned i

end Contradiction

section IntervalRecovery

/-- In the additive cyclic group of order four put identical nonzero profiles
on the even labels. The common time norm is normalized to one. -/
def c4Profile (c : Fin 4) : ℚ := if c.val % 2 = 0 then 1 else 0

def c4Sign (c : Fin 4) : ℚ := if c.val % 2 = 0 then 1 else -1

def c4Correlation (c : Fin 4) : ℚ := ∑ t : Fin 4, c4Profile t * c4Profile (c+t)

theorem c4Sign_mul (c t : Fin 4) : c4Sign (c+t) = c4Sign c * c4Sign t := by
  fin_cases c <;> fin_cases t <;> norm_num [c4Sign, Fin.val_add]

/-- The individual conductor summand bound printed before (11) is false,
even for a nontrivial one-dimensional character. Here `hχ(0)=1` and
`dχ k₁(0)/|G|=1/2`. The example is a nonnegative single-time-profile test. -/
theorem conductor_individual_counterexample :
    c4Sign 1 = -1 ∧ c4Correlation 0 = 2 ∧
    (∑ c : Fin 4, c4Sign c * c4Correlation c) / 4 = 1 ∧
    c4Correlation 0 / 4 < (∑ c : Fin 4, c4Sign c * c4Correlation c) / 4 := by
  norm_num [c4Correlation, c4Sign, c4Profile, Fin.sum_univ_succ, Fin.val_add]

section Conductor

variable {G ι : Type*} [One G] [Fintype G] [Fintype ι]

omit [Fintype G] in
/-- A single ramification group in the Artin conductor formula. The two
inputs are the regular-character identity and column orthogonality. -/
theorem conductor_off_identity (χ : ι → G → ℂ) (d : ι → ℂ) (H : Finset G) {c : G}
    (hc : c ≠ 1) (hreg : ∀ c ≠ 1, ∑ i, starRingEnd ℂ (χ i c) * d i = 0)
    (hcolumn : ∀ g, 0 ≤ (∑ i, starRingEnd ℂ (χ i c) * χ i g).re) :
    (∑ i, starRingEnd ℂ (χ i c) * (∑ g ∈ H, (d i - χ i g))).re ≤ 0 := by
  have he : (∑ i, starRingEnd ℂ (χ i c) * (∑ g ∈ H, (d i - χ i g))) =
      ∑ g ∈ H, ((∑ i, starRingEnd ℂ (χ i c) * d i) -
        (∑ i, starRingEnd ℂ (χ i c) * χ i g)) := by
    simp_rw [mul_sum, mul_sub, ← sum_sub_distrib]
    rw [sum_comm]
  rw [he, Complex.re_sum]
  exact sum_nonpos fun g _ => by rw [hreg c hc, zero_sub, Complex.neg_re]; linarith [hcolumn g]

/-- Apply the off-diagonal sign to the actual label correlations.
The value of `kernel 1` is the conductor-discriminant term. -/
theorem conductor_cost_from_kernel (kernel k : G → ℝ) (hk : ∀ c, 0 ≤ k c)
    (hs : ∀ c ≠ 1, kernel c ≤ 0) :
    (∑ c, kernel c * k c) ≤ kernel 1 * k 1 := by
  classical
  calc
    _ ≤ ∑ c : G, if c = 1 then kernel 1 * k 1 else 0 := by
      refine sum_le_sum fun c _ => ?_
      by_cases hc : c = 1
      · simp [hc]
      · simpa only [hc, ite_false] using mul_nonpos_of_nonpos_of_nonneg (hs c hc) (hk c)
    _ = _ := by simp

/-- Finite assembly of the repaired conductor inequality, with one
nonnegative weight per local ramification-group term. -/
theorem conductor_cost_repaired {J : Type*} [Fintype J] (χ : ι → G → ℂ) (d : ι → ℂ)
    (H : J → Finset G) (w : J → ℝ) (k : G → ℝ) (δ : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hk : ∀ c, 0 ≤ k c) (hreg : ∀ c ≠ 1, ∑ i, starRingEnd ℂ (χ i c) * d i = 0)
    (hcolumn : ∀ c g, 0 ≤ (∑ i, starRingEnd ℂ (χ i c) * χ i g).re)
    (hdisc : ∑ j, w j * (∑ i, starRingEnd ℂ (χ i 1) * (∑ g ∈ H j, (d i - χ i g))).re = δ) :
    (∑ c, (∑ j, w j * (∑ i, starRingEnd ℂ (χ i c) * (∑ g ∈ H j, (d i - χ i g))).re) * k c)
      ≤ δ * k 1 := by
  let kernel (c : G) := ∑ j, w j * (∑ i, starRingEnd ℂ (χ i c) * (∑ g ∈ H j, (d i - χ i g))).re
  have hsgn (c : G) (hc : c ≠ 1) : kernel c ≤ 0 := sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw j) (conductor_off_identity χ d (H j) hc hreg (hcolumn c))
  have h := conductor_cost_from_kernel kernel k hk hsgn
  change kernel 1 = δ at hdisc
  rwa [hdisc] at h

end Conductor

private def selfTail (β x : ℝ) :=
  (1 - Real.exp (-β)) * Real.exp (-x) / (1 - Real.exp (-x))

private theorem selfTail_integrable {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (selfTail β) (Set.Ioi β) := by
  have hexp := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) β
  refine hexp.mono' ?_ ?_
  · unfold selfTail
    exact (by fun_prop : Measurable (fun x : ℝ =>
      (1 - Real.exp (-β)) * Real.exp (-x) / (1 - Real.exp (-x)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hβ.trans hx
    have hpos := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx'))
    have hd := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ))
    rw [selfTail, Real.norm_eq_abs, abs_of_nonneg (by positivity), neg_one_mul]
    have he : Real.exp (-x) ≤ Real.exp (-β) := Real.exp_le_exp.mpr (neg_le_neg (le_of_lt hx))
    calc
      _ ≤ (1 - Real.exp (-x)) * Real.exp (-x) / (1 - Real.exp (-x)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (Real.exp_pos _).le) hpos.le
      _ = _ := mul_div_cancel_left₀ _ hpos.ne'

private theorem selfTail_integral {β : ℝ} (hβ : 0 < β) :
    (∫ x in Set.Ioi β, selfTail β x) = -(1 - Real.exp (-β)) * Real.log (1 - Real.exp (-β)) := by
  let d := 1 - Real.exp (-β)
  let P (x : ℝ) := d * Real.log (1 - Real.exp (-x))
  have hderiv (x : ℝ) (hx : β ≤ x) : HasDerivAt P (selfTail β x) x := by
    have hx' := hβ.trans_le hx
    have hpos := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx'))
    have h₁ := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h₂ := h₁.const_sub 1
    convert (h₂.log hpos.ne').const_mul d using 1
    · rfl
    · change d * Real.exp (-x) / (1 - Real.exp (-x)) =
        d * (-(Real.exp (-x) * -1) / (1 - Real.exp (-x)))
      ring
  have hI (R : ℝ) (hR : β ≤ R) : (∫ x in β..R, selfTail β x) = P R - P β := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hderiv x ?_) ?_
    · rw [Set.uIcc_of_le hR] at hx
      exact hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
        ((selfTail_integrable hβ).mono_set Set.Ioc_subset_Ioi_self)
  have hpos : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hone : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpos
  have hlog : Tendsto (fun x : ℝ => Real.log (1 - Real.exp (-x))) atTop (𝓝 0) := by
    have h := Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [Real.log_one, Function.comp_def] using h.tendsto.comp hone
  have ht : Tendsto (fun R => P R - P β) atTop (𝓝 (0 - P β)) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := d)).mul hlog).sub tendsto_const_nhds
  have hlim := intervalIntegral_tendsto_integral_Ioi (l := atTop) β (selfTail_integrable hβ) tendsto_id
  have hEq : (fun R => ∫ x in β..R, selfTail β x) =ᶠ[atTop] (fun R => P R - P β) :=
    (eventually_ge_atTop β).mono hI
  rw [tendsto_nhds_unique hlim (ht.congr' hEq.symm)]
  dsimp [P, d]
  ring

/-- The normalized integral in (11) for a single interval, in the exact
split form: value `r₀` up to `β`, then `selfTail β`. -/
theorem interval_self_cost {β : ℝ} (hβ : 0 < β) :
    (∫ x in (0 : ℝ)..β, (fun _ : ℝ => Real.exp (-β)) x) +
      (∫ x in Set.Ioi β, (1 - Real.exp (-β)) * Real.exp (-x) / (1 - Real.exp (-x))) =
      β * Real.exp (-β) - (1 - Real.exp (-β)) * Real.log (1 - Real.exp (-β)) := by
  change (∫ x in (0 : ℝ)..β, (fun _ : ℝ => Real.exp (-β)) x) + (∫ x in Set.Ioi β, selfTail β x) = _
  rw [selfTail_integral hβ]
  simp [intervalIntegral.integral_const]; ring

end IntervalRecovery

section PromotedHost

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

/-- Exact promoted packet, for `u₀=1`. Reflection to the right-anchored
Stage 3d profile preserves the class-averaged correlations. -/
def unitHarmonicPacket (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (n : ℕ) : TwoSlotPacket G :=
  TwoSlotPacket.smooth γ ψ hψ ((n : ℝ) + 1) 1 le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])

omit [Group G] [Fintype G] in
theorem unitHarmonic_mass (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (n : ℕ) :
    (unitHarmonicPacket γ ψ hψ n).B = Real.log ((n : ℝ) + 2) := by
  simp only [unitHarmonicPacket, TwoSlotPacket.B, TwoSlotPacket.smooth, packetMass, div_one, one_mul]
  congr 1; ring

omit [Group G] [Fintype G] in
theorem unitHarmonic_cofinal (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (Bmin : ℝ) :
    ∃ n, Bmin ≤ (unitHarmonicPacket γ ψ hψ n).B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp Bmin)
  refine ⟨n, ?_⟩
  rw [unitHarmonic_mass, ← Real.log_exp Bmin]
  exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) (by change 0 < (n : ℝ) + 2; positivity)
    (hn.trans (by linarith))

theorem harmonic_sum_le (n : ℕ) :
    (∑ j ∈ range n, (1 : ℝ) / (1 + j)) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hp' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hp')
    rw [Real.log_div hp.ne' hp'.ne'] at h
    have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; ring
    rw [he] at h
    rw [sum_range_succ, Nat.cast_succ]
    rw [add_comm (1 : ℝ) (n : ℝ)]
    linarith

theorem finite_shell_mass_bound {A : ℕ → ℝ} {M : ℝ} (n : ℕ)
    (hA : ∀ l < n + 2, 0 ≤ A l ∧ A l ≤ M / (1 + l)) :
    (∑ l ∈ range (n + 2), ((1 : ℝ) + l) * A l ^ 2) ≤ M ^ 2 * (1 + Real.log ((n : ℝ) + 2)) := by
  calc
    _ ≤ ∑ l ∈ range (n + 2), M ^ 2 * ((1 : ℝ) / (1 + l)) := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨h₀, h₁⟩ := hA l (mem_range.mp hl)
      have hp : (0 : ℝ) < 1 + l := by positivity
      have hs : A l ^ 2 ≤ (M / (1 + l)) ^ 2 := by gcongr
      calc
        _ ≤ ((1 : ℝ) + l) * (M / (1 + l)) ^ 2 := mul_le_mul_of_nonneg_left hs hp.le
        _ = _ := by field_simp
    _ = M ^ 2 * (∑ l ∈ range (n + 2), (1 : ℝ) / (1 + l)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using harmonic_sum_le (n + 2)) (sq_nonneg M)

private theorem centered_le_full (P : TwoSlotPacket G) (hsh : FrobeniusWeights sh) (K : ℕ) :
    P.centered sh K ≤ primeCorrelation sh K P.T (primeProfile P.F) - P.R := by
  rw [TwoSlotPacket.centered, P.correlation_eq, primeCorrelation_split]
  have ht : 0 ≤ P.T := by linarith [P.one_le, P.scale_le]
  have ht' : 0 ≤ correlationPowers sh K P.T (3 ≤ ·) (primeProfile P.F) := by
    unfold correlationPowers
    refine sum_nonneg fun p hp => sum_nonneg fun j _ => ?_
    have hp' := (mem_filter.mp hp).2.1
    refine mul_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)) (sum_nonneg fun c _ => ?_)
    refine mul_nonneg (hsh.1 c p) (sum_nonneg fun τ _ => intervalIntegral.integral_nonneg ht fun u _ => ?_)
    simp only [primeProfile]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (P.nonneg _ _))
      (mul_nonneg (Real.exp_pos _).le (P.nonneg _ _))) (Real.exp_pos _).le
  linarith

/-- The precise numerical input from (1) on reflected/inverted exact host
packets. The envelope is `M/(1+l)`; (1) supplies `C`. It uses the full prime
sum. No analytic shape approximation or omitted-square premise is here. -/
def StageShellInput (sh : G → ℕ → ℝ) : Prop :=
  ∃ K : ℕ, ∀ (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1),
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∃ A : ℕ → ℕ → ℝ,
      (∀ n l, l < n + 2 → 0 ≤ A n l ∧ A n l ≤ M / (1 + l)) ∧
      ∀ n, let P := unitHarmonicPacket γ ψ hψ n
        primeCorrelation sh K P.T (primeProfile P.F) - P.R ≤
          C * ∑ l ∈ range (n + 2), ((1 : ℝ) + l) * (A n l) ^ 2

/-- The same shell input as written in Stage 3d, with the envelope anchored
at the right endpoint. The sum is not assumed invariant under reversal
without the simultaneous reversal of the labels and centrality. -/
def ReflectedShellInput (sh : G → ℕ → ℝ) : Prop :=
  ∃ K : ℕ, ∀ (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1),
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∃ A : ℕ → ℕ → ℝ,
      (∀ n l, l < n + 2 → 0 ≤ A n l ∧ A n l ≤ M / (1 + l)) ∧
      ∀ n, let P := unitHarmonicPacket γ ψ hψ n
        let F := reflectedProfile P.T P.F
        primeCorrelation sh K P.T (primeProfile F) - trivialMassTerm P.T (primeProfile F) ≤
          C * ∑ l ∈ range (n + 2), ((1 : ℝ) + l) * (A n l) ^ 2

theorem shell_of_reflected (H : ReflectedShellInput sh)
    (hc : ∀ t c p, sh (t * c * t⁻¹) p = sh c p) : StageShellInput sh := by
  obtain ⟨K, H⟩ := H
  refine ⟨K, fun γ ψ hψ => ?_⟩
  obtain ⟨C, M, hC, hM, A, hA, hs⟩ := H γ ψ hψ
  refine ⟨C, M, hC, hM, A, hA, fun n => ?_⟩
  let P := unitHarmonicPacket γ ψ hψ n
  have ht : 0 ≤ P.T := by linarith [P.one_le, P.scale_le]
  have hp := reflected_primeCorrelation ht sh K hc P.F (fun τ => (P.regular τ).2.2)
  have hr := reflected_trivialMass P.T P.F
  have hs' := hs n
  dsimp only at hs'
  rw [hp, hr] at hs'
  exact hs'

/-- A centered certificate suffices for the *readout* interface: take the
actual scalar local reads and use `rate = M₀/N`, filler zero. This does not
construct a `GaloisRealization` or an auxiliary lattice. -/
def window_of_centered (P : TwoSlotPacket G) (sh : G → ℕ → ℝ) (K : ℕ) (tol : ℝ)
    (h : P.centered sh K ≤ tol * P.B ^ 2) : WindowComparison P sh K 0 tol := by
  let reads : CorrelationReads P sh K := {
    signal := P.localPair sh
    neutral := fun _ => 0
    joint := fun _ => 0
    mask := fun _ => 0
    marker := fun _ => 0
    localError := fun _ => 0
    signal_read := fun p _ => by simp
    neutral_read := fun _ _ => by simp
    joint_read := fun _ _ => by simp
    rate := mass P.T (primeProfile P.F) / (Fintype.card G : ℝ)
    filler := 0
    recovery := 0
    recoveryError := 0
    fill_mass := by
      have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [zero_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hN]
    recovery_read := by simp }
  refine ⟨reads, P.correlation sh K, 0, ?_, ?_⟩
  · simp [reads, CorrelationReads.bill, CorrelationReads.net, TwoSlotPacket.correlation]
  · have hr : reads.rate * weightedMass P.T (primeProfile P.F) = P.R := by
      simp only [reads, TwoSlotPacket.R, trivialMassTerm]; ring
    rw [hr]
    simpa [reads, CorrelationReads.error, TwoSlotPacket.centered, sub_le_iff_le_add, add_comm] using h

theorem minimalHost_of_stage3d_shell (D : ClassLogDerivatives sh) (hsh : FrobeniusWeights sh)
    (H : StageShellInput sh) (γ : ℝ) (ψ : G → ℂ) (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    MinimalCorrelationHost D γ ψ 0 := by
  obtain ⟨K, hs⟩ := H
  obtain ⟨C, M, hC, hM, A, hA, hbound⟩ := hs γ ψ hψ
  let L := C * M ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨K, 4 * (Fintype.card G : ℝ), by positivity, fun tol Bmin ht => ?_⟩
  obtain ⟨n, hn⟩ := unitHarmonic_cofinal γ ψ hψ (max Bmin (max 1 (2 * L / tol)))
  let P := unitHarmonicPacket γ ψ hψ n
  change max Bmin (max 1 (2 * L / tol)) ≤ P.B at hn
  have hB : 1 ≤ P.B := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hBpos : 0 ≤ P.B := by linarith
  have hT : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨P, (le_max_left _ _).trans hn, ?_, ?_, ?_⟩
  · simpa [P, unitHarmonicPacket, TwoSlotPacket.smooth] using
      (packet_energy γ ψ hψ (u := 1) (by norm_num : (0 : ℝ) < 1) hT)
  · intro shift _ _
    change D.spectralEnergy P.T shift
      (packetProfile γ ψ 1 ((n : ℝ) + 1) - packetProfile γ ψ 1 ((n : ℝ) + 1)) ≤ _
    simp [ClassLogDerivatives.spectralEnergy, FourierOn]
  · have hlin : P.centered sh K ≤ L * (1 + P.B) := by
      refine (centered_le_full P hsh K).trans ((hbound n).trans ?_)
      rw [unitHarmonic_mass, mul_assoc]
      exact mul_le_mul_of_nonneg_left (finite_shell_mass_bound n (hA n)) hC
    have hb := (div_le_iff₀ ht).1 (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have h₁ := mul_le_mul_of_nonneg_left (show 1 + P.B ≤ 2 * P.B by linarith) hL
    have h₂ := mul_le_mul_of_nonneg_right hb hBpos
    exact Or.inl ⟨window_of_centered P sh K tol (by nlinarith only [hlin, h₁, h₂])⟩

variable {ι β V : Type*} [Fintype β] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Apply the actual promoted theorem, with rate zero in every block. Its
class-log-derivative/contour/Brauer inputs are explicitly still required. The
separate signed-route contradiction above uses (10) instead of that capstone. -/
theorem artin_of_stage3d_shell (A : ArtinInput G ι β sh) (shell : StageShellInput sh)
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    ArtinConclusion A.D Q := by
  let m (i : ι) : ℝ := Fintype.card G / (A.U.d i : ℝ) ^ 2
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine artin_of_host A m (fun _ => 0) (fun i => ?_) (fun γ i hi => ?_) Q hq ρ hρ hirr hnt
  · have hd : (0 : ℝ) < A.U.d i := by exact_mod_cast A.U.dim_pos i
    change (0 : ℝ) < m i / 4
    dsimp [m]; positivity
  · obtain ⟨φ, ht⟩ := A.U.matrix_target A.D γ i (theta_central_of_weights A.D A.central γ) hi
    refine ⟨φ, ht, minimalHost_of_stage3d_shell A.D A.weights shell γ (sideband γ φ) fun τ => ?_⟩
    by_cases h : γ = 0 <;> simp [sideband, h, ht.1 τ]

theorem artin_of_stage3d_reflected_shell (A : ArtinInput G ι β sh) (shell : ReflectedShellInput sh)
    (Q : BrauerOrderData G β) (hq : BrauerResidueInput A.D Q) (ρ : Representation ℂ G V)
    (hρ : Q.character = ρ.character) (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) :
    ArtinConclusion A.D Q :=
  artin_of_stage3d_shell A (shell_of_reflected shell A.central) Q hq ρ hρ hirr hnt

end PromotedHost

end
end Shtukas.Stage3d
