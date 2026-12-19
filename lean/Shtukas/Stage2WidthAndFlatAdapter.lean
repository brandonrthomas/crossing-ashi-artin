module

public import Shtukas.AlpogeStage2Flat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Planar width and placed price adapters

Mathematical provenance: OpenAI Dec 14, `Tensor/Flat/{Defs,Geometry}` and
`Shared/GaussianAbsolute`; Alpöge `P/M82827`, `P/M85615`, `P/M03774`.
The raw expectation, the circle average and the normalized perimeter are
three different quantities. No source module is used as a dependency.
-/

namespace Shtukas.Stage2

open Shtukas.AlpogeCore.Stage2
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

noncomputable section

/-- Support of the finite configuration in a linear direction. -/
def support {V : Type} (y : V → Plane) (g : Plane) : ℝ := ⨆ v, ⟪y v, g⟫

/-- Unit vector at angle `θ`. -/
def direction (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- Raw, unscaled Gaussian expectation, with the standard Gaussian covariance. -/
def gaussianWidth {V : Type} (y : V → Plane) : ℝ :=
  ∫ g, support y g ∂stdGaussian Plane

/-- Mean of the support function over the unit circle, not the half-perimeter. -/
def circleMeanWidth {V : Type} (y : V → Plane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, support y (direction θ)) / (2 * Real.pi)

/-- OpenAI `Tensor/Flat/Defs.lean:30–33`, including its factor and empty-set case. -/
def oaiWidth (s : Finset Plane) : ℝ :=
  if s.Nonempty then √(2 * Real.pi) * gaussianWidth (Subtype.val : s → Plane) else 0

private theorem inner_coords (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private theorem support_direction {V : Type} (y : V → Plane) (θ : ℝ) :
    support y (direction θ) = ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ) := by
  simp [support, direction, inner_coords]

private theorem support_smul {V : Type} (y : V → Plane) (g : Plane) {r : ℝ} (hr : 0 ≤ r) :
    support y (r • g) = r * support y g := by
  simp only [support, real_inner_smul_right, Real.mul_iSup_of_nonneg hr]

private theorem support_continuous {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    Continuous (support y) := by
  convert Continuous.finset_sup' (s := Finset.univ) (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
      (f := fun v (g : Plane) => ⟪y v, g⟫) (fun v _ => by fun_prop) using 1
  funext g
  rw [Finset.sup'_apply]
  exact (Finset.sup'_univ_eq_ciSup (fun v : V => ⟪y v, g⟫)).symm

private def pairPlane (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

private theorem pairPlane_continuous : Continuous pairPlane := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd

private theorem gaussian_pair :
    Measure.map pairPlane ((gaussianReal 0 1).prod (gaussianReal 0 1)) = stdGaussian Plane := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  rw [← (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).map_eq,
    Measure.map_map pairPlane_continuous.measurable e.measurable, ← map_pi_eq_stdGaussian]
  congr 1
  funext x
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

private theorem pair_density (p : ℝ × ℝ) :
    (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2).toReal =
      (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * (p.1 ^ 2 + p.2 ^ 2)) := by
  rw [ENNReal.toReal_mul]
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [show -(1 / 2) * (p.1 ^ 2 + p.2 ^ 2) = -(p.1 ^ 2 / 2) + -(p.2 ^ 2 / 2) by ring,
    Real.exp_add]
  calc
    _ = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-(p.1 ^ 2 / 2)) * Real.exp (-(p.2 ^ 2 / 2))) := by ring
    _ = _ := by rw [← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]

private theorem radial_moment :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(1 / 2) * r ^ 2)) = √(Real.pi / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (-((2 : ℝ) + 1) / 2) = -((1 / 2) + 1) by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow] at h
  simp only [← Real.rpow_two] at h ⊢
  rw [h, show Real.pi / 2 = (1 / 2) * Real.pi by ring, Real.sqrt_mul (by norm_num), mul_inv]
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hp : 0 < √(1 / 2 : ℝ) := by positivity
  field_simp
  nlinarith only [hsq]

private theorem gaussianWidth_eq_circleMean_nonempty {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    gaussianWidth y = √(Real.pi / 2) * circleMeanWidth y := by
  let density (p : ℝ × ℝ) := (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * (p.1 ^ 2 + p.2 ^ 2))
  let radial (r : ℝ) := r ^ 2 * Real.exp (-(1 / 2) * r ^ 2)
  let angular (θ : ℝ) := support y (direction θ)
  have hd : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF _ _
  have hγ : (gaussianReal 0 1).prod (gaussianReal 0 1) =
      volume.withDensity (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity hd hd]
    rfl
  have hn : ∀ p : ℝ × ℝ, gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 ≠ ⊤ := by
    intro p
    unfold gaussianPDF
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hpolar (p : ℝ × ℝ) (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :
      p.1 • (density (polarCoord.symm p) * support y (pairPlane (polarCoord.symm p))) =
        (2 * Real.pi)⁻¹ * (radial p.1 * angular p.2) := by
    have he : pairPlane (polarCoord.symm p) = p.1 • direction p.2 := by
      rw [polarCoord_symm_apply]
      apply PiLp.ext
      intro j
      fin_cases j <;> rfl
    rw [he, support_smul y _ hp.1.le, polarCoord_symm_apply]
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
    simp only [density, radial, angular, smul_eq_mul, hsq]
    ring
  have hperiod : Function.Periodic angular (2 * Real.pi) := by
    intro θ
    simp [angular, direction, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hint : (∫ θ in Set.Ioo (-Real.pi) Real.pi, angular θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, angular θ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hperiod.intervalIntegral_add_eq (-Real.pi) 0
  calc
    gaussianWidth y = ∫ p, support y (pairPlane p) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [gaussianWidth, ← gaussian_pair,
        integral_map pairPlane_continuous.measurable.aemeasurable (support_continuous y).aestronglyMeasurable]
    _ = ∫ p, density p * support y (pairPlane p) := by
      rw [hγ, integral_withDensity_eq_integral_toReal_smul (show Measurable (fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) from (hd.comp measurable_fst).mul (hd.comp measurable_snd))
        (Filter.Eventually.of_forall fun p => lt_top_iff_ne_top.mpr (hn p))]
      simp only [smul_eq_mul, pair_density, density]
    _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (2 * Real.pi)⁻¹ * (radial p.1 * angular p.2) := by
      rw [← integral_comp_polarCoord_symm, polarCoord_target]
      exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar
    _ = _ := by
      rw [integral_const_mul, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        ← Measure.prod_restrict, integral_prod_mul, hint]
      change (2 * Real.pi)⁻¹ * ((∫ r in Set.Ioi (0 : ℝ), radial r) * _) = _
      rw [show (∫ r in Set.Ioi (0 : ℝ), radial r) = _ from radial_moment, circleMeanWidth]
      simp only [angular]
      ring

/-- Polar coordinates with the actual standard Gaussian and Rayleigh mean;
repeated sites and the empty configuration are permitted. -/
theorem gaussianWidth_eq_circleMean {V : Type} [Fintype V] (y : V → Plane) :
    gaussianWidth y = √(Real.pi / 2) * circleMeanWidth y := by
  rcases isEmpty_or_nonempty V with he | hn
  · have hz (g : Plane) : support y g = 0 := by
      rw [support, show (fun v => ⟪y v, g⟫) = (fun _ : V => 0) from funext fun v => isEmptyElim v,
        Real.iSup_const_zero]
    simp [gaussianWidth, circleMeanWidth, hz]
  · exact gaussianWidth_eq_circleMean_nonempty y

private theorem gaussian_factor : √(2 * Real.pi) * √(Real.pi / 2) = Real.pi := by
  rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (Real.pi / 2) = Real.pi ^ 2 by ring,
    Real.sqrt_sq Real.pi_pos.le]

/-- `Flat.width` in the release and Alpöge's promoted Crofton definition
are *equal*, not proportional by the Rayleigh mean. -/
theorem normalizedGaussian_eq_crofton {V : Type} [Fintype V] (y : V → Plane) :
    √(2 * Real.pi) * gaussianWidth y = EuclideanFlat.croftonHalfPerimeter y := by
  rw [gaussianWidth_eq_circleMean, ← mul_assoc, gaussian_factor, circleMeanWidth,
    EuclideanFlat.croftonHalfPerimeter]
  simp only [support_direction]
  field_simp [Real.pi_ne_zero]

/-- The circle average is the Crofton half-perimeter divided by `π`. -/
theorem circleMean_eq_crofton_div_pi {V : Type} [Fintype V] (y : V → Plane) :
    circleMeanWidth y = EuclideanFlat.croftonHalfPerimeter y / Real.pi := by
  simp only [circleMeanWidth, EuclideanFlat.croftonHalfPerimeter, support_direction]
  ring

/-- Literal finite-set version of the release's width integrand. -/
theorem oaiWidth_eq_supIntegral (s : Finset Plane) (hs : s.Nonempty) :
    oaiWidth s = √(2 * Real.pi) * (∫ g, s.sup' hs (fun x => ⟪g, x⟫) ∂stdGaussian Plane) := by
  rw [oaiWidth, ite_eq_left hs, gaussianWidth]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  have : Nonempty s := ⟨hs.choose, hs.choose_spec⟩
  unfold support
  apply le_antisymm
  · exact ciSup_le fun x => (real_inner_comm _ _).trans_le (Finset.le_sup' _ x.property)
  · exact Finset.sup'_le _ _ (fun x hx => (real_inner_comm _ _).trans_le
      (le_ciSup (Set.finite_range (fun z : s => ⟪z.val, g⟫)).bddAbove (⟨x,hx⟩ : s)))

/-- Indexed versus finite-set presentations, without any injectivity assumption. -/
theorem oaiWidth_image_eq_crofton {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    oaiWidth (Finset.univ.image y) = EuclideanFlat.croftonHalfPerimeter y := by
  classical
  let s := Finset.univ.image y
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  let : Nonempty s := ⟨hs.choose, hs.choose_spec⟩
  have hsup (g : Plane) : support (Subtype.val : s → Plane) g = support y g := by
    unfold support
    exact le_antisymm (ciSup_le fun x => by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp x.property
      exact hv ▸ le_ciSup (Set.finite_range (fun v => ⟪y v, g⟫)).bddAbove v)
      (ciSup_le fun v => le_ciSup (Set.finite_range (fun x : s => ⟪x.val, g⟫)).bddAbove
        ⟨y v, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  rw [oaiWidth, ite_eq_left hs, show gaussianWidth (Subtype.val : s → Plane) = gaussianWidth y by
    simp only [gaussianWidth, hsup], normalizedGaussian_eq_crofton]

/-- The same support function is the supremum over the convex hull.
Thus the integral does not see interior sites or duplicate vertices. -/
theorem support_convexHull {V : Type} [Finite V] [Nonempty V] (y : V → Plane) (g : Plane) :
    sSup ((fun x : Plane => ⟪x, g⟫) '' convexHull ℝ (Set.range y)) = support y g := by
  have hsub : convexHull ℝ (Set.range y) ⊆ {x : Plane | ⟪x, g⟫ ≤ support y g} := by
    apply convexHull_min (s := Set.range y)
    · rintro _ ⟨v, rfl⟩
      exact le_ciSup (Set.finite_range (fun v => ⟪y v, g⟫)).bddAbove v
    · have h : (fun x : Plane => ⟪x, g⟫) = (InnerProductSpace.toDual ℝ Plane g).toLinearMap := by
        funext x
        exact real_inner_comm ..
      change Convex ℝ {x | (fun x : Plane => ⟪x, g⟫) x ≤ support y g}
      rw [h]
      exact convex_halfSpace_le (InnerProductSpace.toDual ℝ Plane g).toLinearMap.isLinear _
  have hle : ∀ x ∈ (fun x : Plane => ⟪x, g⟫) '' convexHull ℝ (Set.range y), x ≤ support y g := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx
  have hb := show BddAbove ((fun x : Plane => ⟪x, g⟫) '' convexHull ℝ (Set.range y)) from ⟨_, hle⟩
  apply le_antisymm
  · exact csSup_le (((Set.range_nonempty y).mono (subset_convexHull ℝ _)).image _) hle
  · exact ciSup_le fun v => le_csSup hb ⟨y v, subset_convexHull ℝ _ (Set.mem_range_self v), rfl⟩

private theorem abs_standard_normal :
    √(2 * Real.pi) * (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 2 := by
  have hr : (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one, neg_mul] at h ⊢
    exact h
  have hfull : (∫ x : ℝ, |x| * Real.exp (-(1 / 2) * x ^ 2)) = 2 := by
    have hh := integral_comp_abs (f := fun x : ℝ => x * Real.exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * Real.exp (-(1 / 2) * |x| ^ 2)) =
      2 * (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2)) at hh
    simpa only [sq_abs, hr, mul_one] using hh
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine Eq.trans ?_ hfull
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]
  ring

private theorem projection_integrable (x : Plane) :
    Integrable (fun g => ⟪x, g⟫) (stdGaussian Plane) :=
  IsGaussian.integrable_dual _ (InnerProductSpace.toDual ℝ Plane x)

private theorem abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂stdGaussian Plane) = 2 * ‖x‖ := by
  have hm : Measure.map (fun g => ⟪x, g⟫) (stdGaussian Plane) =
      Measure.map (fun r : ℝ => ‖x‖ * r) (gaussianReal 0 1) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    change Measure.map (InnerProductSpace.toDual ℝ Plane x) (stdGaussian Plane) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      LinearIsometryEquiv.norm_map]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun r : ℝ => |r|) (by fun_prop) (by fun_prop),
    hm, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  linear_combination ‖x‖ * abs_standard_normal

private theorem support_three (a b c g : Plane) :
    support (![a, b, c] : Fin 3 → Plane) g = max ⟪a, g⟫ (max ⟪b, g⟫ ⟪c, g⟫) := by
  unfold support
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_left ..
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  · have hb := (Set.finite_range (fun i : Fin 3 => ⟪(![a, b, c] : Fin 3 → Plane) i, g⟫)).bddAbove
    exact max_le (le_ciSup hb 0) (max_le (le_ciSup hb 1) (le_ciSup hb 2))

private theorem spread_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total c a with hca | hac <;> grind [abs_of_nonneg, abs_of_nonpos]

/-- All triangles, including coincident and collinear triples. -/
theorem normalizedGaussian_three (a b c : Plane) :
    √(2 * Real.pi) * gaussianWidth (![a, b, c] : Fin 3 → Plane) =
      (dist a b + dist b c + dist c a) / 2 := by
  let h (g : Plane) := support (![a, b, c] : Fin 3 → Plane) g
  let μ := stdGaussian Plane
  have hi : Integrable h μ := by
    simp only [h, support_three]
    exact (projection_integrable a).sup ((projection_integrable b).sup (projection_integrable c))
  have sym : MeasurePreserving (fun g : Plane => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hn : Integrable (fun g => h (-g)) μ :=
    (sym.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ g, h (-g) ∂μ) = ∫ g, h g ∂μ := by
    rw [← integral_map sym.measurable.aemeasurable (f := h) (by rw [sym.map_eq]; exact hi.aestronglyMeasurable),
      sym.map_eq]
  have hsum : ∀ g, h g + h (-g) = (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    intro g
    simp only [h, support_three, inner_neg_right, inner_sub_left]
    exact spread_three _ _ _
  have hh := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hsum)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (projection_integrable _).abs.add (projection_integrable _).abs
  rw [integral_add hi hn, he, integral_div, integral_add hab (projection_integrable (c-a)).abs,
    integral_add (projection_integrable (a-b)).abs (projection_integrable (b-c)).abs] at hh
  change √(2 * Real.pi) * (∫ g, h g ∂μ) = _
  simp only [dist_eq_norm]
  linarith only [congrArg (fun z : ℝ => √(2 * Real.pi) * z) hh,
    abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

/-- Crofton formula on three sites, with no general-position hypothesis. -/
theorem crofton_three (a b c : Plane) :
    EuclideanFlat.croftonHalfPerimeter (![a, b, c] : Fin 3 → Plane) =
      (dist a b + dist b c + dist c a) / 2 :=
  (normalizedGaussian_eq_crofton _).symm.trans (normalizedGaussian_three a b c)

/-- Crofton on a segment, including a segment of length zero. -/
theorem crofton_two (a b : Plane) :
    EuclideanFlat.croftonHalfPerimeter (![a, b] : Fin 2 → Plane) = dist a b := by
  have hs : ∀ g, support (![a, b] : Fin 2 → Plane) g = support (![a, b, b] : Fin 3 → Plane) g := by
    intro g
    rw [support_three, max_self]
    unfold support
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i
      · exact le_max_left ..
      · exact le_max_right ..
    · have hh := (Set.finite_range (fun i : Fin 2 => ⟪(![a, b] : Fin 2 → Plane) i, g⟫)).bddAbove
      exact max_le (le_ciSup hh 0) (le_ciSup hh 1)
  rw [← normalizedGaussian_eq_crofton, show gaussianWidth (![a, b] : Fin 2 → Plane) =
    gaussianWidth (![a, b, b] : Fin 3 → Plane) by simp only [gaussianWidth, hs],
    normalizedGaussian_three, dist_self, dist_comm b a]
  ring

/-! ## Finite arrays and restriction kernels

Mathematical provenance: OpenAI `Tensor/Layout.lean:35–39,80–124,154–181`
and `ERH/Price/Defs.lean:13–76`; Alpöge `P/M64375:13–47,108–124`.
A site can carry several Alpöge vertices; kernels at such a site may act
jointly on them. Keeping the site equivalences avoids silently assuming
that placement is injective.
-/

/-- A site-wise product structure on an array index. -/
structure Layout (P X : Type) where
  rel : P → X → X → Prop
  equivalence : ∀ p, Equivalence (rel p)
  separate : ∀ {x y}, (∀ p, rel p x y) → x = y
  glue : ∀ (_ : X) (f : P → X), ∃ x, ∀ p, rel p x (f p)

namespace Layout

variable {P Q V X Y : Type}

@[ext] theorem ext {L M : Layout P X} (h : ∀ p x y, L.rel p x y ↔ M.rel p x y) : L = M := by
  have he : L.rel = M.rel := funext fun p => funext fun x => funext fun y => propext (h p x y)
  cases L; cases M; cases he; rfl

@[simp] theorem refl (L : Layout P X) (p : P) (x : X) : L.rel p x x :=
  (L.equivalence p).refl x

/-- All coordinates with the same position are read together. -/
def placed {A : V → Type} (y : V → P) : Layout P (∀ v, A v) where
  rel p x z := ∀ v, y v = p → x v = z v
  equivalence _ := ⟨fun _ _ _ => rfl, fun h v e => (h v e).symm,
    fun h k v e => (h v e).trans (k v e)⟩
  separate h := funext fun v => h (y v) v rfl
  glue _ f := ⟨fun v => f (y v) v, fun _ v e => congrArg (fun p => f p v) e⟩

/-- Layout for the scalar unit. -/
def unit (P : Type) : Layout P Unit where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => trivial, id, fun h _ => h⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => trivial⟩

/-- Site-wise product. -/
def prod (L : Layout P X) (M : Layout P Y) : Layout P (X × Y) where
  rel p x z := L.rel p x.1 z.1 ∧ M.rel p x.2 z.2
  equivalence p := ⟨fun x => ⟨L.refl _ x.1, M.refl _ x.2⟩,
    fun h => ⟨(L.equivalence p).symm h.1, (M.equivalence p).symm h.2⟩,
    fun h k => ⟨(L.equivalence p).trans h.1 k.1, (M.equivalence p).trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun p => (h p).1) (M.separate fun p => (h p).2)
  glue x f := by
    obtain ⟨a, ha⟩ := L.glue x.1 (fun p => (f p).1)
    obtain ⟨b, hb⟩ := M.glue x.2 (fun p => (f p).2)
    exact ⟨(a, b), fun p => ⟨ha p, hb p⟩⟩

/-- Change coordinates of the coefficient index. -/
def comap (L : Layout P X) (e : Y ≃ X) : Layout P Y where
  rel p a b := L.rel p (e a) (e b)
  equivalence p := ⟨fun x => L.refl p _, (L.equivalence p).symm, (L.equivalence p).trans⟩
  separate h := e.injective (L.separate h)
  glue x f := by
    obtain ⟨a, ha⟩ := L.glue (e x) (fun p => e (f p))
    exact ⟨e.symm a, by simpa only [Equiv.apply_symm_apply] using ha⟩

/-- Rename or merge sites (including the map which dilates the plane). -/
def map (L : Layout P X) (f : P → Q) : Layout Q X where
  rel q x z := ∀ p, f p = q → L.rel p x z
  equivalence _ := ⟨fun x p _ => L.refl p x,
    fun h p e => (L.equivalence p).symm (h p e),
    fun h k p e => (L.equivalence p).trans (h p e) (k p e)⟩
  separate h := L.separate (fun p => h (f p) p rfl)
  glue x g := by
    obtain ⟨a, ha⟩ := L.glue x (g ∘ f)
    exact ⟨a, fun q p e => e ▸ ha p⟩

/-- Sites with a nontrivial equivalence relation. -/
def supp (L : Layout P X) : Set P := {p | ∃ x z, ¬ L.rel p x z}

/-- Active sites inject into pairs of array indices: glue a change at just one site. -/
theorem finite_supp (L : Layout P X) [Finite X] : L.supp.Finite := by
  classical
  have hex (p : L.supp) : ∃ a b, ¬ L.rel p a b ∧ ∀ q ≠ p.val, L.rel q a b := by
    obtain ⟨a, z, hz⟩ := p.property
    obtain ⟨b, hb⟩ := L.glue a (fun q => if q = p.val then z else a)
    refine ⟨a, b, fun h => hz ((L.equivalence p).trans h ?_), fun q h => ?_⟩
    · simpa using hb p
    · exact (L.equivalence q).symm (by simpa [h] using hb q)
  choose a b h using hex
  let f (p : L.supp) := (a p, b p)
  have hf : Function.Injective f := by
    intro p q e
    apply Subtype.ext
    by_contra hn
    exact (h q).1 (by simpa only [← Prod.mk.inj e |>.1, ← Prod.mk.inj e |>.2] using (h p).2 q (Ne.symm hn))
  let : Finite L.supp := Finite.of_injective f hf
  exact Set.toFinite _

/-- The full site support of a placed array is contained in its placement image. -/
theorem supp_placed_subset {A : V → Type} (y : V → P) : (placed (A := A) y).supp ⊆ Set.range y := by
  rintro p ⟨a, b, h⟩
  by_contra he
  exact h (fun v e => (he ⟨v, e⟩).elim)

/-- A function of coordinates at one site only. -/
def At {K : Type} (L : Layout P X) (p : P) (f : X → K) : Prop :=
  ∀ x z, L.rel p x z → f x = f z

/-- A finite product of site-local functions, with a scalar factor. -/
def Pure {K : Type} [CommMonoid K] (L : Layout P X) (k : X → K) : Prop :=
  ∃ (s : Finset P) (c : K) (f : P → X → K), (∀ p, L.At p (f p)) ∧
    ∀ x, k x = c * ∏ p ∈ s, f p x

/-- Coordinate reindexing which reads each site separately. -/
def Local (L : Layout P X) (M : Layout P Y) (f : X → Y) : Prop :=
  ∀ p ⦃a b⦄, L.rel p a b → M.rel p (f a) (f b)

/-- Bounded pure-kernel restriction `T → U`; the coefficient bound is on
entries of the *whole kernel*, as in the release. -/
def Restricts {K : Type} [Field K] [Fintype X] (a : AbsoluteValue K ℝ)
    (L : Layout P X) (T : X → K) (M : Layout P Y) (U : Y → K) : Prop :=
  ∃ k : X × Y → K, (L.prod M).Pure k ∧ (∀ z, a (k z) ≤ 1) ∧
    ∀ y, U y = ∑ x, T x * k (x, y)

private theorem graph_pure {K : Type} [Field K] [Finite X] [DecidableEq X] (L : Layout P X) (M : Layout P Y)
    (f : Y → X) (hf : M.Local L f) :
    (L.prod M).Pure (fun z => if z.1 = f z.2 then (1 : K) else 0) := by
  classical
  let s := L.finite_supp.toFinset
  refine ⟨s, 1, fun p z => if L.rel p z.1 (f z.2) then 1 else 0, ?_, ?_⟩
  · intro p a b h
    have E := L.equivalence p
    have he := hf p h.2
    have hh : L.rel p a.1 (f a.2) ↔ L.rel p b.1 (f b.2) :=
      ⟨fun h' => E.trans (E.symm h.1) (E.trans h' he),
        fun h' => E.trans h.1 (E.trans h' (E.symm he))⟩
    simp only [hh]
  · intro z
    have he : z.1 = f z.2 ↔ ∀ p ∈ s, L.rel p z.1 (f z.2) := by
      refine ⟨fun h p _ => h ▸ L.refl .., fun h => L.separate fun p => ?_⟩
      by_cases hp : p ∈ s
      · exact h p hp
      · by_contra hn
        exact hp (by simpa only [s, Set.Finite.mem_toFinset] using (show p ∈ L.supp from ⟨_, _, hn⟩))
    simp only [one_mul, Finset.prod_ite_zero, Finset.prod_const_one, he]

end Layout

/-- Kronecker product in ordinary product coordinates. -/
def tmul {X Y K : Type} [Mul K] (T : X → K) (U : Y → K) (z : X × Y) : K :=
  T z.1 * U z.2

/-- The exact reindexing between the two Kronecker conventions. -/
def kronEquiv {V : Type} (X Y : V → Type) : (∀ v, X v × Y v) ≃ ((∀ v, X v) × (∀ v, Y v)) where
  toFun z := (fun v => (z v).1, fun v => (z v).2)
  invFun z v := (z.1 v, z.2 v)
  left_inv z := funext fun v => Prod.eta (z v)
  right_inv _ := rfl

@[simp] theorem kron_coeff {V : Type} {X Y : V → Type} (T : (∀ v, X v) → ℚ) (U : (∀ v, Y v) → ℚ) :
    kron T U = tmul T U ∘ kronEquiv X Y := rfl

theorem kron_layout {P V : Type} {X Y : V → Type} (y : V → P) :
    Layout.placed (A := fun v => X v × Y v) y =
      ((Layout.placed (A := X) y).prod (Layout.placed (A := Y) y)).comap (kronEquiv X Y) := by
  ext p x z
  exact ⟨fun h => ⟨fun v e => congrArg Prod.fst (h v e), fun v e => congrArg Prod.snd (h v e)⟩,
    fun h v e => Prod.ext (h.1 v e) (h.2 v e)⟩

/-- The local maps of `restrictEval` give an actual pure kernel, also when
several vertices are at the same site. -/
theorem restrictEval_kernel {P V K : Type} [Fintype V] [CommMonoid K] {X Y : V → Type}
    (y : V → P) (A : ∀ v, X v → Y v → K) :
    ((Layout.placed (A := Y) y).prod (Layout.placed (A := X) y)).Pure
      (fun z => ∏ v, A v (z.2 v) (z.1 v)) := by
  classical
  let s := Finset.univ.image y
  let f (p : P) (z : (∀ v, Y v) × (∀ v, X v)) := ∏ v ∈ Finset.univ.filter (fun v => y v = p), A v (z.2 v) (z.1 v)
  refine ⟨s, 1, f, ?_, fun z => ?_⟩
  · intro p a b h
    exact Finset.prod_congr rfl fun v hv => by
      have e := (Finset.mem_filter.mp hv).2
      rw [h.1 v e, h.2 v e]
  · rw [one_mul]
    exact (Finset.prod_fiberwise_of_maps_to (fun v _ => Finset.mem_image_of_mem y (Finset.mem_univ v)) _).symm

/-- The release's `WithBot` logarithm (natural log). -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Exponentiation taking the bottom price to zero. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Width scaling preserves the bottom price even at zero width. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

/-- OpenAI `Price.Defs:24–26`: max at width zero, log-sum-exp otherwise. -/
def soft {I : Type} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at *each* specified site. -/
def IsBlock {P X I K : Type} [Zero K] (s : Finset P) (L : Layout P X) (T : I → X → K) : Prop :=
  ∀ p ∈ s, ∀ i j x y, L.rel p x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/-- Nonarchimedean price before imposing the block law. -/
structure OaiFlexPrice (P : Type) {K : Type} [Field K] (a : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout P X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean a
  val_eq_bot {X : Type} [Finite X] {L : Layout P X} {T : X → K} : val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout P X) (M : Layout P Y) (T : X → K) (U : Y → K) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout P X) (c : K) (T : X → K) :
    val L (c • T) = logBot (a c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y] {L : Layout P X} {M : Layout P Y} {T : X → K} {U : Y → K}
    {k : X × Y → K} (hk : (L.prod M).Pure k) (hb : ∀ z, a (k z) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * k (x, y)) : val M U ≤ val L T

/-- OpenAI's planar price, with the normalized Gaussian width as overhead. -/
structure OaiFlatProfile {K : Type} [Field K] (a : AbsoluteValue K ℝ) extends OaiFlexPrice Plane a where
  width_nonneg (s : Finset Plane) (hs : s.Nonempty) : 0 ≤ oaiWidth s
  width_singleton (p : Plane) : oaiWidth {p} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset Plane} {L : Layout Plane X} {T : I → X → K}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) : val L (∑ i, T i) = soft (oaiWidth s) (fun i => val L (T i))

/-- Fixed trivial coefficient absolute value, independent of instance search for decidable equality. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := AbsoluteValue.trivial

/-- Cold prices use the trivial coefficient absolute value and positive
homogeneity in positions (distinct from scalar multiplication of entries). -/
structure OaiColdPrice (K : Type) [Field K] extends OaiFlatProfile (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

namespace OaiFlexPrice

variable {P K X Y : Type} [Field K] {a : AbsoluteValue K ℝ} (D : OaiFlexPrice P a)

/-- The real-valued convention, used only at nonzero inputs in comparisons. -/
def real [Finite X] (L : Layout P X) (T : X → K) : ℝ := (D.val L T).unbotD 0

@[simp] theorem val_zero [Finite X] (L : Layout P X) : D.val L (0 : X → K) = ⊥ :=
  D.val_eq_bot.mpr rfl

@[simp] theorem real_zero [Finite X] (L : Layout P X) : D.real L (0 : X → K) = 0 := by
  simp [real]

theorem coe_real [Finite X] (L : Layout P X) {T : X → K} (h : T ≠ 0) :
    (D.real L T : WithBot ℝ) = D.val L T := by
  cases he : D.val L T with
  | bot => exact (h (D.val_eq_bot.mp he)).elim
  | coe r => simp [real, he]

theorem real_mono [Finite X] [Finite Y] {L : Layout P X} {M : Layout P Y} {T : X → K} {U : Y → K}
    (hT : T ≠ 0) (hU : U ≠ 0) (h : D.val M U ≤ D.val L T) : D.real M U ≤ D.real L T := by
  rwa [← D.coe_real L hT, ← D.coe_real M hU, WithBot.coe_le_coe] at h

/-- A product of nonzero arrays is nonzero, without an inhabited-format assumption. -/
theorem tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) : tmul T U ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x, y), mul_ne_zero hx hy⟩

theorem real_tmul [Finite X] [Finite Y] (L : Layout P X) (M : Layout P Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    D.real (L.prod M) (tmul T U) = D.real L T + D.real M U := by
  apply WithBot.coe_eq_coe.mp
  rw [D.coe_real _ (tmul_ne_zero hT hU), WithBot.coe_add, D.coe_real _ hT, D.coe_real _ hU, D.val_tmul]

/-- A local pullback is the pure graph kernel, not a global unrestricted map. -/
theorem val_pull_le [Finite X] [Finite Y] (L : Layout P X) (M : Layout P Y) (T : X → K)
    (f : Y → X) (hf : M.Local L f) : D.val M (T ∘ f) ≤ D.val L T := by
  classical
  let := Fintype.ofFinite X
  apply D.mono_kernel (Layout.graph_pure L M f hf)
  · intro i
    split <;> simp
  · intro y
    simp [mul_ite]

theorem val_comap [Finite X] [Finite Y] (L : Layout P X) (T : X → K) (e : Y ≃ X) :
    D.val (L.comap e) (T ∘ e) = D.val L T := by
  apply (D.val_pull_le L _ T e (fun _ _ _ h => h)).antisymm
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Function.comp_def] using
    D.val_pull_le (L.comap e) L (T ∘ e) e.symm (fun p a b h => by
      simpa only [Layout.comap, Equiv.apply_symm_apply] using h)

theorem real_comap [Finite X] [Finite Y] (L : Layout P X) (T : X → K) (e : Y ≃ X) :
    D.real (L.comap e) (T ∘ e) = D.real L T := by
  rw [real, real, D.val_comap]

@[simp] theorem val_one [Finite X] [Nonempty X] (L : Layout P X) :
    D.val L (fun _ => (1 : K)) = 0 := by
  let T : X → K := fun _ => 1
  have hT : T ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary X, one_ne_zero⟩
  have hmul : tmul T T = (fun _ => 1) := funext fun _ => mul_one _
  have h : D.val (L.prod L) (tmul T T) = D.val L T := by
    rw [hmul]
    refine le_antisymm ?_ ?_
    · exact D.val_pull_le L (L.prod L) T Prod.fst (fun _ _ _ h => h.1)
    · exact D.val_pull_le (L.prod L) L (fun _ => 1) (fun x => (x, x)) (fun _ _ _ h => ⟨h, h⟩)
  rw [D.val_tmul, ← D.coe_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  have h0 : D.real L T = 0 := by linarith
  rw [← D.coe_real L hT, h0, WithBot.coe_zero]

theorem val_const [Finite X] [Nonempty X] (L : Layout P X) (c : K) :
    D.val L (fun _ => c) = logBot (a c) := by
  rw [show (fun _ : X => c) = c • (fun _ => 1) by funext x; simp, D.val_smul, D.val_one, add_zero]

/-- Entrywise lower bound, valid also for thermal prices. -/
theorem entry_le_val [Finite X] (L : Layout P X) (T : X → K) (x : X) : logBot (a (T x)) ≤ D.val L T := by
  rw [← D.val_const (Layout.unit P)]
  exact D.val_pull_le L (Layout.unit P) T (fun _ => x) fun _ _ _ _ => L.refl ..

/-- For an integral pure tensor, the unit-to-array kernel is admissible. -/
theorem val_pure_le [Finite X] (L : Layout P X) {T : X → K} (hT : L.Pure T) (hb : ∀ x, a (T x) ≤ 1) :
    D.val L T ≤ 0 := by
  obtain ⟨s, c, f, hf, h⟩ := hT
  rw [← D.val_one (Layout.unit P)]
  refine D.mono_kernel (k := fun z : Unit × X => T z.2)
    ⟨s, c, fun p z => f p z.2, fun p x y he => hf p _ _ he.2, fun z => h z.2⟩
    (fun z => hb z.2) (fun y => by simp)

end OaiFlexPrice

/-- The real form of the release's binary soft sum, expressed without a
spurious singularity at width zero. -/
def softBinary (w a b : ℝ) : ℝ :=
  if w = 0 then max a b else w * Real.log (Real.exp (a / w) + Real.exp (b / w))

private theorem sum_bool {R : Type} [AddCommMonoid R] (f : Bool → R) : ∑ i, f i = f false + f true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

theorem soft_bool (w a b : ℝ) :
    soft w (fun i : Bool => if i then (b : WithBot ℝ) else a) = (softBinary w a b : WithBot ℝ) := by
  by_cases h : w = 0
  · have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    simp only [h, soft, softBinary, ite_true, hu, Finset.sup_insert, Finset.sup_singleton, Bool.false_eq_true,
      ite_false]
    rfl
  · rw [soft, softBinary, ite_eq_right h, ite_eq_right h, sum_bool]
    change scaleBot w (logBot (Real.exp (w⁻¹ * a) + Real.exp (w⁻¹ * b))) = _
    rw [logBot, ite_eq_right (by positivity : Real.exp (w⁻¹ * a) + Real.exp (w⁻¹ * b) ≠ 0)]
    simp only [scaleBot, WithBot.map_coe, div_eq_mul_inv, mul_comm w⁻¹]

/-- The exact correction to max-plus for two nonzero blocks. -/
theorem softBinary_eq_max_add {w : ℝ} (hw : w ≠ 0) (a b : ℝ) :
    softBinary w a b = max a b + w * Real.log (1 + Real.exp (-|a - b| / w)) := by
  rw [softBinary, ite_eq_right hw]
  rw [show Real.exp (a / w) + Real.exp (b / w) =
    Real.exp (max a b / w) * (1 + Real.exp (-|a - b| / w)) by
      rw [mul_add, mul_one, ← Real.exp_add]
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
        rw [show b / w + -(-(a - b)) / w = a / w by ring, add_comm]
      · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
        rw [show a / w + -(a - b) / w = b / w by ring],
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, mul_add]
  field_simp

/-- The sharp max-plus overhead is `width * log 2`; equal prices attain it. -/
theorem softBinary_bounds {w : ℝ} (hw : 0 ≤ w) (a b : ℝ) :
    max a b ≤ softBinary w a b ∧ softBinary w a b ≤ max a b + w * Real.log 2 := by
  rcases hw.eq_or_lt with h | h
  · simp [softBinary, ← h]
  rw [softBinary_eq_max_add h.ne' ]
  have hpos : 1 ≤ 1 + Real.exp (-|a - b| / w) := le_add_of_nonneg_right (Real.exp_pos _).le
  have hup : 1 + Real.exp (-|a - b| / w) ≤ 2 := by
    linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg (a - b))) h.le)]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw (Real.log_nonneg hpos)),
    add_le_add_right (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hup) hw) _⟩

theorem softBinary_self (w a : ℝ) : softBinary w a a = a + w * Real.log 2 := by
  by_cases hw : w = 0
  · simp [softBinary, hw]
  rw [softBinary_eq_max_add hw]
  norm_num

namespace OaiFlatProfile

/-- On genuinely disjoint nonzero blocks the source law gives equality,
not just the max-plus upper bound. -/
theorem real_direct_two {K X : Type} [Field K] [Finite X] {a : AbsoluteValue K ℝ}
    (D : OaiFlatProfile a) {s : Finset Plane} {L : Layout Plane X}
    {T U : X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hb : IsBlock s L (fun i : Bool => if i then U else T)) (hT : T ≠ 0) (hU : U ≠ 0) :
    D.real L (T + U) = softBinary (oaiWidth s) (D.real L T) (D.real L U) := by
  have e := D.direct hs hL hb
  rw [sum_bool] at e
  change D.val L (T + U) = soft (oaiWidth s) (fun i : Bool => D.val L (if i then U else T)) at e
  have he : (fun i : Bool => D.val L (if i then U else T)) =
      fun i : Bool => if i then (D.real L U : WithBot ℝ) else D.real L T := by
    funext i
    cases i <;> simp [D.coe_real, hT, hU]
  rw [he, soft_bool] at e
  exact congrArg (fun x : WithBot ℝ => x.unbotD 0) e

end OaiFlatProfile

namespace OaiFlexPrice

variable {P K X Y : Type} [Field K] {a : AbsoluteValue K ℝ} (D : OaiFlexPrice P a)

/-- Summing out a local index map is also a bounded pure-kernel restriction. -/
theorem val_push_le [Fintype X] [Finite Y] [DecidableEq Y] (L : Layout P X) (M : Layout P Y) (T : X → K)
    (f : X → Y) (hf : L.Local M f) :
    D.val M (fun y => ∑ x, if f x = y then T x else 0) ≤ D.val L T := by
  obtain ⟨s,c,k,hk,he⟩ := Layout.graph_pure (K := K) M L f hf
  have hp : (L.prod M).Pure (fun z => if z.2 = f z.1 then (1 : K) else 0) :=
    ⟨s,c,fun p z => k p z.swap,fun p z w h => hk p z.swap w.swap ⟨h.2,h.1⟩,fun z => he z.swap⟩
  refine D.mono_kernel hp (fun z => by split <;> simp) (fun _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, eq_comm]

/-- A coordinate delta has zero price even for a warm price. -/
theorem val_delta [Finite X] [DecidableEq X] (L : Layout P X) (x : X) :
    D.val L (fun z => if z = x then 1 else 0) = 0 := by
  let T : X → K := fun z => if z = x then 1 else 0
  have h := D.entry_le_val L T x
  change logBot (a (T x)) ≤ D.val L T at h
  have hlo : 0 ≤ D.val L T := by simpa [T, logBot] using h
  apply le_antisymm _ hlo
  obtain ⟨s,c,f,hf,he⟩ := Layout.graph_pure (K := K) L (Layout.unit P) (fun _ => x)
    (fun _ _ _ _ => L.refl ..)
  exact D.val_pure_le L ⟨s,c,fun p z => f p (z, ()),fun p _ _ h' => hf p _ _ ⟨h',trivial⟩,
    fun z => he (z, ())⟩ (fun z => by dsimp [T]; split <;> simp)

end OaiFlexPrice

/-- Every coefficient of a cold kernel is admissible. -/
theorem trivial_le_one {K : Type} [Field K] (c : K) : trivAV K c ≤ 1 := by
  unfold trivAV
  by_cases h : c = 0
  · simp [h]
  · rw [AbsoluteValue.trivial_apply h]

/-- Rational local restrictions act monotonically on a cold price. The same
kernel works after merging vertices at identical positions. -/
theorem cold_restriction {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (D : OaiColdPrice K) (i : ℚ →+* K) (y : V → Plane)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRestriction S T) :
    D.val (Layout.placed y) (i ∘ S) ≤ D.val (Layout.placed y) (i ∘ T) := by
  obtain ⟨A,hA⟩ := h
  apply D.mono_kernel (restrictEval_kernel y (fun v x z => i (A v x z)))
  · intro z
    exact trivial_le_one _
  · intro x
    simp only [Function.comp_apply, hA, restrictEval, map_sum, map_mul, map_prod, mul_comm (i (T _))]

private theorem map_array_ne {K X : Type} [Field K] (i : ℚ →+* K) {T : X → ℚ} (h : T ≠ 0) : i ∘ T ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero i).mpr hx⟩

namespace OaiColdPrice

variable {K : Type} [Field K] (D : OaiColdPrice K) (i : ℚ →+* K)

/-- The rational price readout used in the Alpöge spectrum. -/
def rational (x : PlacedTensor Plane) : ℝ := D.real (Layout.placed x.y) (i ∘ x.T)

theorem rational_collapse {V : Type} {X : V → Type} [Fintype V] [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (y : V → Plane) (hy : ∀ u v, y u = y v) :
    D.real (Layout.placed y) (i ∘ T) = 0 := by
  by_cases hT : T = 0
  · subst T
    rw [show i ∘ (0 : (∀ v, X v) → ℚ) = 0 by funext z; exact map_zero i]
    exact D.real_zero _
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
  have h0 : D.val (Layout.placed y) (i ∘ T) = 0 := by
    refine le_antisymm (D.val_pure_le _ ?_ (fun z => ?_)) ?_
    · by_cases hV : Nonempty V
      · let p := y (Classical.choice hV)
        refine ⟨{p}, 1, fun q z => if q = p then i (T z) else 1, ?_, fun z => by simp⟩
        intro q a b h
        by_cases he : q = p
        · have hab : a = b := funext fun v => h v ((hy v _).trans he.symm)
          rw [hab]
        · simp [he]
      · refine ⟨∅, i (T x), fun _ _ => 1, fun _ _ _ _ => rfl, fun z => ?_⟩
        have h : z = x := funext fun v => (hV ⟨v⟩).elim
        simp [h]
    · exact trivial_le_one (i (T _))
    · have h := D.entry_le_val (Layout.placed y) (i ∘ T) x
      change logBot (trivAV K (i (T x))) ≤ _ at h
      unfold trivAV at h
      rw [AbsoluteValue.trivial_apply ((map_ne_zero i).mpr hx), logBot, ite_eq_right one_ne_zero, Real.log_one,
        WithBot.coe_zero] at h
      exact h
  simp [OaiFlexPrice.real, h0]

theorem val_pushTensor {V W : Type} {X : V → Type} [Fintype V] [Fintype W]
    [∀ v, Fintype (X v)] (h : V → W) (T : (∀ v, X v) → ℚ) (y : W → Plane) (hT : T ≠ 0) :
    D.val (Layout.placed y) (i ∘ pushTensor h T) = D.val (Layout.placed (y ∘ h)) (i ∘ T) := by
  let L := Layout.placed (A := X) (y ∘ h)
  let M := Layout.placed (A := fun _ : W => ∀ v, X v) y
  let f (z : W → ∀ v, X v) (v : V) := z (h v) v
  obtain ⟨z₀, _⟩ := Function.ne_iff.mp hT
  let g (x : ∀ v, X v) (w : W) (v : V) := if h v = w then x v else z₀ v
  have hf : M.Local L f := fun _ _ _ he v hv => congrFun (he (h v) hv) v
  have hg : L.Local M g := by
    intro p x z e w hw
    funext v
    by_cases hv : h v = w
    · simp [g, hv, e v (by simpa [Function.comp_apply, hv] using hw)]
    · simp [g, hv]
  change D.val M ((i ∘ T) ∘ f) = D.val L (i ∘ T)
  exact (D.val_pull_le L M (i ∘ T) f hf).antisymm (by
    have he : (i ∘ pushTensor h T) ∘ g = i ∘ T := by
      funext x
      simp [Function.comp_def, pushTensor, g]
    rw [show ((i ∘ T) ∘ f) = i ∘ pushTensor h T by rfl]
    rw [← he] at ⊢
    exact D.val_pull_le M L (i ∘ pushTensor h T) g hg)

private def delta {V : Type} (b : Bool) (z : V → Bool) : ℚ := if z = fun _ => b then 1 else 0

private theorem ghz_sum {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] :
    ghz (A := Bool) (Finset.univ : Finset V) = ∑ b : Bool, delta b := by
  funext z
  rw [sum_bool]
  let v₀ : V := Classical.arbitrary V
  have h (b : Bool) (hb : z = fun _ => b) : ∀ u v, z u = z v := by simp [hb]
  have hd : (fun _ : V => false) ≠ (fun _ : V => true) := fun e => Bool.false_ne_true (congrFun e v₀)
  by_cases hf : z = fun _ => false
  · simp [delta, ghz, hf, hd]
  by_cases ht : z = fun _ => true
  · simp [delta, ghz, ht, hd.symm]
  have hn : ¬ ∀ u v, z u = z v := fun e => by
    have hz : z = fun _ => z v₀ := funext fun v => e v v₀
    cases h' : z v₀
    · exact hf (h' ▸ hz)
    · exact ht (h' ▸ hz)
  simp [delta, ghz, hf, ht, hn]

private theorem delta_nonzero {V : Type} (b : Bool) : (i ∘ delta b : (V → Bool) → K) ≠ 0 :=
  Function.ne_iff.mpr ⟨fun _ => b, by simp [delta]⟩

/-- The diagonal-label readout has precisely the Crofton overhead (in nats). -/
theorem real_ghz {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (y : V → Plane) :
    D.real (Layout.placed y) (i ∘ ghz (A := Bool) Finset.univ) =
      EuclideanFlat.croftonHalfPerimeter y * Real.log 2 := by
  let B (b : Bool) := i ∘ (delta (V := V) b)
  let s := Finset.univ.image y
  let L := Layout.placed (A := fun _ : V => Bool) y
  have hL : L.supp ⊆ s := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Layout.supp_placed_subset y
  have hb : IsBlock s L (fun b : Bool => if b then B true else B false) := by
    intro p hp b c x z h hx hz
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp
    have hite (b : Bool) : (if b then B true else B false) = B b := by cases b <;> rfl
    change (if b then B true else B false) x ≠ 0 at hx
    change (if c then B true else B false) z ≠ 0 at hz
    rw [hite] at hx hz
    have hx' : x = fun _ => b := by simpa [B, delta] using hx
    have hz' : z = fun _ => c := by simpa [B, delta] using hz
    simpa [hx', hz'] using h v hv
  have he := D.toOaiFlatProfile.real_direct_two (Finset.univ_nonempty.image y) hL hb
    (delta_nonzero i false) (delta_nonzero i true)
  have h0 (b : Bool) : D.real L (B b) = 0 := by
    have e : B b = fun z => if z = fun _ => b then 1 else 0 := by funext z; simp [B, delta, apply_ite]
    rw [OaiFlexPrice.real, e, D.val_delta]
    rfl
  rw [h0, h0, softBinary_self, zero_add, oaiWidth_image_eq_crofton] at he
  rw [ghz_sum, sum_bool]
  change D.real L (i ∘ (delta false + delta true)) = _
  rw [show i ∘ (delta (V := V) false + delta true) = B false + B true from funext fun x => map_add i _ _]
  exact he

theorem val_sum_le {V : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ v, Fintype (X v)]
    (y : V → Plane) (T U : (∀ v, X v) → ℚ) (hT : T ≠ 0) (hU : U ≠ 0) (hTU : T + U ≠ 0) :
    D.real (Layout.placed y) (i ∘ (T + U)) ≤
      max (D.real (Layout.placed y) (i ∘ T)) (D.real (Layout.placed y) (i ∘ U)) +
        D.real (Layout.placed y) (i ∘ ghz (A := Bool) (Finset.univ : Finset V)) := by
  by_cases hV : Nonempty V
  · let s := Finset.univ.image y
    let L := Layout.placed (A := X) y
    let M := Layout.placed (A := fun _ : V => Bool) y
    let B (b : Bool) := tmul (i ∘ (if b then U else T)) (i ∘ delta (V := V) b)
    have hL : (L.prod M).supp ⊆ s := by
      intro p hp
      by_contra h
      obtain ⟨a,b,he⟩ := hp
      exact he ⟨fun v hv => (h (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩)).elim,
        fun v hv => (h (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩)).elim⟩
    have hb : IsBlock s (L.prod M) (fun b : Bool => if b then B true else B false) := by
      intro p hp b c x z h hx hz
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp
      have hite (b : Bool) : (if b then B true else B false) = B b := by cases b <;> rfl
      change (if b then B true else B false) x ≠ 0 at hx
      change (if c then B true else B false) z ≠ 0 at hz
      rw [hite] at hx hz
      have hmask (b : Bool) (x : (∀ v, X v) × (V → Bool)) (hx : B b x ≠ 0) :
          x.2 = fun _ => b := by
        by_contra h
        exact hx (by simp [B, tmul, delta, h])
      have e := h.2 v hv
      rw [hmask b x hx, hmask c z hz] at e
      exact e
    have hn (b : Bool) : B b ≠ 0 := OaiFlexPrice.tmul_ne_zero
      (map_array_ne i (by cases b <;> assumption)) (delta_nonzero i b)
    have hread (b : Bool) : D.real (L.prod M) (B b) = D.real L (i ∘ (if b then U else T)) := by
      change D.real (L.prod M) (tmul (i ∘ (if b then U else T)) (i ∘ delta (V := V) b)) = _
      rw [D.real_tmul _ _ (map_array_ne i (by cases b <;> assumption)) (delta_nonzero i b)]
      have he : (i ∘ delta (V := V) b) = fun z => if z = fun _ => b then 1 else 0 :=
        funext fun z => by simp [delta, apply_ite]
      have hz : D.real M (i ∘ delta (V := V) b) = 0 := by
        rw [he, OaiFlexPrice.real, D.val_delta]
        rfl
      rw [hz, add_zero]
    have hs : s.Nonempty := Finset.univ_nonempty.image _
    have hsoft := D.toOaiFlatProfile.real_direct_two hs hL hb (hn false) (hn true)
    have hc : (fun x => ∑ z, if (z : (∀ v, X v) × (V → Bool)).1 = x then (B false + B true) z else 0) =
        i ∘ (T + U) := by
      funext x
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ a : (∀ v, X v), if a = x then i (T a) + i (U a) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a = x
          · rw [ite_eq_left ha]
            simp only [ha, ite_true, Pi.add_apply, B, tmul, Bool.false_eq_true, ite_false, Function.comp_apply]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp [delta, apply_ite]
          · simp [ha]
        _ = _ := by
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
          exact (map_add i (T x) (U x)).symm
    have hp := D.val_push_le (L.prod M) L (B false + B true) Prod.fst (fun _ _ _ h => h.1)
    rw [hc] at hp
    have hB : B false + B true ≠ 0 := by
      intro h
      rw [h, D.val_zero] at hp
      exact map_array_ne i hTU (D.val_eq_bot.mp (le_bot_iff.mp hp))
    apply (D.real_mono (M := L) (L := L.prod M) hB (map_array_ne i hTU) hp).trans
    rw [hsoft, hread, hread]
    exact (softBinary_bounds (D.width_nonneg s hs) _ _).2.trans_eq (by
      rw [oaiWidth_image_eq_crofton, D.real_ghz i]; rfl)
  · have hy : ∀ u v, y u = y v := fun u _ => (hV ⟨u⟩).elim
    simp only [rational_collapse D i _ y hy, max_self, add_zero, le_refl]

/-- Full rational restriction of an OpenAI cold price to a promoted Euclidean
flat. The addition law is derived by padding with a common binary label,
applying the disjoint block law, and contracting that label. -/
def toEuclideanFlat : EuclideanFlat where
  val := D.rational i
  zero := by
    intro V X _ _ _ y
    change D.real (Layout.placed y) (i ∘ (0 : (∀ v, X v) → ℚ)) = 0
    rw [show i ∘ (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => map_zero i]
    exact D.real_zero _
  mono := by
    intro V X Y _ _ _ _ S T y h hS
    have hp := cold_restriction D i y h
    have hT : T ≠ 0 := by
      intro he
      rw [he, show i ∘ (0 : (∀ v, Y v) → ℚ) = 0 from funext fun _ => map_zero i, D.val_zero] at hp
      exact map_array_ne i hS (D.val_eq_bot.mp (le_bot_iff.mp hp))
    exact D.real_mono (map_array_ne i hT) (map_array_ne i hS) hp
  mul S T y hS hT := by
    change D.real (Layout.placed y) (i ∘ kron S T) = _
    rw [kron_layout, show i ∘ kron S T = tmul (i ∘ S) (i ∘ T) ∘ kronEquiv _ _ from
      funext fun x => map_mul i _ _, D.real_comap, D.real_tmul _ _ (map_array_ne i hS) (map_array_ne i hT)]
    rfl
  push h T y hT := congrArg (fun r : WithBot ℝ => r.unbotD 0) (val_pushTensor D i h T y hT)
  add S T y hS hT hST := val_sum_le D i y S T hS hT hST
  collapse T y h := rational_collapse D i T y h
  d_eq_dist p q := by
    change D.real (Layout.placed ![p,q]) (i ∘ ghz Finset.univ) / Real.log 2 = _
    rw [D.real_ghz i, crofton_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem toEuclideanFlat_homogeneous : (D.toEuclideanFlat i).Homogeneous := by
  intro x t ht
  rcases ht.eq_or_lt with he | hp
  · subst t
    have h := (D.toEuclideanFlat i).collapse x.T (fun v => (0 : ℝ) • x.y v) (by simp)
    simpa only [zero_mul] using h
  have hL : Layout.placed (A := x.X) (fun v => t • x.y v) = (Layout.placed x.y).map (t • ·) := by
    ext p a b
    exact ⟨fun h q he v hv => h v ((congrArg (t • ·) hv).trans he), fun h v he => h (x.y v) he v rfl⟩
  change D.real (Layout.placed (fun v => t • x.y v)) (i ∘ x.T) = t * D.real (Layout.placed x.y) (i ∘ x.T)
  rw [OaiFlexPrice.real, OaiFlexPrice.real, hL, D.hom _ _ hp]
  cases D.val (Layout.placed x.y) (i ∘ x.T) <;> simp [scaleBot]

end OaiColdPrice

/-! ## The reverse restriction translation and the asymptotic qualifier -/

open Layout in
/-- At distinct sites every pure kernel factors into the vertex maps of
`restrictEval`. A site outside the placement image contributes only a
scalar. The nonempty vertex hypothesis allows absorption of the scalar. -/
theorem pure_iff_vertexProduct {P V K : Type} [Fintype V] [DecidableEq V] [Nonempty V] [CommMonoid K]
    {X Y : V → Type} [Nonempty (∀ v, X v)] [Nonempty (∀ v, Y v)]
    {y : V → P} (hy : Function.Injective y) (k : ((∀ v, Y v) × (∀ v, X v)) → K) :
    ((placed (A := Y) y).prod (placed (A := X) y)).Pure k ↔
      ∃ A : ∀ v, X v → Y v → K, ∀ z, k z = ∏ v, A v (z.2 v) (z.1 v) := by
  constructor
  · rintro ⟨s,c,f,hf,hk⟩
    let pick := Function.invFun y
    have hleft : Function.LeftInverse pick y := Function.leftInverse_invFun hy
    let x₀ : ∀ v, X v := Classical.arbitrary _
    let z₀ : ∀ v, Y v := Classical.arbitrary _
    let v₀ : V := Classical.arbitrary _
    let B (v : V) (x : X v) (z : Y v) :=
      ∏ p ∈ s.filter (fun p => pick p = v), f p (Function.update z₀ v z, Function.update x₀ v x)
    refine ⟨fun v x z => (if v = v₀ then c else 1) * B v x z, fun z => ?_⟩
    rw [hk, Finset.prod_mul_distrib]
    have hc : (∏ v : V, if v = v₀ then c else 1) = c := by simp
    rw [hc]
    congr 1
    calc
      _ = ∏ v : V, ∏ p ∈ s.filter (fun p => pick p = v), f p z :=
        (Finset.prod_fiberwise_of_maps_to (fun p (_ : p ∈ s) => Finset.mem_univ (pick p)) _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro v _
        apply Finset.prod_congr rfl
        intro p hp
        have he := (Finset.mem_filter.mp hp).2
        apply hf p
        constructor
        · intro u hu
          have e : u = v := (hleft u).symm.trans ((congrArg pick hu).trans he)
          subst u
          exact (Function.update_self v _ _).symm
        · intro u hu
          have e : u = v := (hleft u).symm.trans ((congrArg pick hu).trans he)
          subst u
          exact (Function.update_self v _ _).symm
  · rintro ⟨A,hA⟩
    rw [show k = _ from funext hA]
    exact restrictEval_kernel y A

/-- Exact equivalence on the injectively placed, nonzero rational format. -/
theorem rational_restricts_iff {P V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X Y : V → Type}
    [∀ v, Fintype (Y v)] {y : V → P} (hy : Function.Injective y)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    (Layout.placed y).Restricts (trivAV ℚ) T (Layout.placed y) S ↔
      IsRestriction S T := by
  have : Nonempty (∀ v, X v) := (Function.ne_iff.mp hS).nonempty
  have : Nonempty (∀ v, Y v) := (Function.ne_iff.mp hT).nonempty
  constructor
  · rintro ⟨k,hk,_,h⟩
    obtain ⟨A,hA⟩ := (pure_iff_vertexProduct hy k).mp hk
    exact ⟨A,fun x => by simpa only [restrictEval, hA, mul_comm (T _)] using h x⟩
  · rintro ⟨A,hA⟩
    exact ⟨_, restrictEval_kernel y A, fun _ => trivial_le_one _,
      fun x => by simpa only [restrictEval, mul_comm (T _)] using hA x⟩

/-- The reverse implication really needs separated sites: a kernel at a
single merged site can prepare a two-vertex diagonal from a scalar, whereas
vertex-wise rational maps out of a scalar have rank one. -/
theorem coincident_kernel_not_vertex_restriction :
    let y : Bool → Plane := fun _ => 0
    let S : (Bool → Bool) → ℚ := fun x => if x false = x true then 1 else 0
    let T : (Bool → Unit) → ℚ := fun _ => 1
    (Layout.placed y).Restricts (trivAV ℚ) T (Layout.placed y) S ∧ ¬ IsRestriction S T := by
  dsimp only
  let S : (Bool → Bool) → ℚ := fun x => if x false = x true then 1 else 0
  let T : (Bool → Unit) → ℚ := fun _ => 1
  let y : Bool → Plane := fun _ => 0
  change (Layout.placed y).Restricts (trivAV ℚ) T (Layout.placed y) S ∧ ¬ IsRestriction S T
  constructor
  · refine ⟨fun z => S z.2, ⟨{0},1,fun p z => if p = 0 then S z.2 else 1, ?_, ?_⟩,
      fun _ => trivial_le_one _, fun x => ?_⟩
    · intro p a b h
      by_cases hp : p = 0
      · have e : a.2 = b.2 := funext fun v => h.2 v (show y v = p from hp.symm)
        simp [hp,e]
      · simp [hp]
    · intro z
      simp
    · rw [Fintype.sum_unique, show T default = 1 from rfl, one_mul]
  · rintro ⟨M,hM⟩
    have h (b c : Bool) : (if b = c then (1 : ℚ) else 0) = M false b () * M true c () := by
      let x (i : Bool) := if i then c else b
      have hU : (Finset.univ : Finset Bool) = {false,true} := by decide
      simpa only [restrictEval, Fintype.sum_unique, T, mul_one, hU, Finset.prod_insert (by decide : false ∉ ({true} : Finset Bool)),
        Finset.prod_singleton, S, x, Bool.false_eq_true, ite_false, ite_true] using hM x
    have hb : M false false () ≠ 0 := fun e => by simpa [e] using h false false
    have hc : M true true () ≠ 0 := fun e => by simpa [e] using h true true
    exact (mul_ne_zero hb hc) (by simpa using (h false true).symm)

/-- The reverse monotonicity map does not require extending a rational flat
to an algebraic closure or sharpening its direct-sum inequality. -/
theorem flat_mono_pure {P V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X Y : V → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (F : SpectralFunctional P) {y : V → P}
    (hy : Function.Injective y) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (h : (Layout.placed y).Restricts (trivAV ℚ) T (Layout.placed y) S) :
    F.val (place S y) ≤ F.val (place T y) :=
  F.mono S T y ((rational_restricts_iff hy hS hT).mp h) hS

/-- The signed, dyadic sum of pure kernels, allowing an integral residue.
A single exact kernel in `Price.Defs` does not say this. -/
def KernelSignApprox {P V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type} [∀ v, Fintype (Y v)]
    (y : V → P) (θ acc : ℝ) (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (k : Fin J → ((∀ v, Y v) × (∀ v, X v)) → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ),
    (∀ j, ((Layout.placed (A := Y) y).prod (Layout.placed (A := X) y)).Pure (k j)) ∧
    ∀ x, |θ * S x - ∑ j, ((∑ z, T z * (k j (z, x) : ℚ) : ℚ) : ℝ) / 2 ^ h j - Z x| ≤ acc

/-- Exact equivalence at each finite width and tolerance, with no change in
number of sign kernels, dyadic exponents or integer residue. -/
theorem kernelSignApprox_iff {P V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X Y : V → Type}
    [∀ v, Fintype (Y v)] [Nonempty (∀ v, X v)] [Nonempty (∀ v, Y v)]
    {y : V → P} (hy : Function.Injective y) (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : KernelSignApprox y θ acc J S T ↔ SignApprox θ acc J S T := by
  have he (A : ∀ v, X v → Y v → SignType) (x : ∀ v, X v) :
      (∑ z, T z * ((∏ v, A v (x v) (z v) : SignType) : ℚ)) = signRestrict A T x := by
    unfold signRestrict restrictEval
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_comm]
    congr 1
    classical
    generalize (Finset.univ : Finset V) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih => rw [Finset.prod_insert hv, Finset.prod_insert hv, SignType.coe_mul, ih]
  constructor
  · rintro ⟨k,h,Z,hk,hx⟩
    choose A hA using fun j => (pure_iff_vertexProduct hy (k j)).mp (hk j)
    exact ⟨A,h,Z,fun x => by simpa only [hA, he] using hx x⟩
  · rintro ⟨A,h,Z,hx⟩
    exact ⟨fun j z => ∏ v, A j v (z.2 v) (z.1 v), h, Z, fun j => restrictEval_kernel y (A j),
      fun x => by simpa only [he] using hx x⟩

/-- Quantitative asymptotic restriction in the pure-kernel language. -/
def KernelAsympRestricts {P V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type}
    [∀ v, Fintype (Y v)] (y : V → P) (O : ThresholdClass)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ KernelSignApprox y θ (Real.exp (-C * n)) J (tensorPow n S) (tensorPow n T)

/-- Full threshold-sensitive comparison, at distinct sites. -/
theorem kernelAsympRestricts_iff {P V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X Y : V → Type}
    [∀ v, Fintype (Y v)] {y : V → P} (hy : Function.Injective y) (O : ThresholdClass)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    KernelAsympRestricts y O S T ↔ AsympRestricts O S T := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp hS
  obtain ⟨z,_⟩ := Function.ne_iff.mp hT
  have he (n : ℕ) (C θ : ℝ) (J : ℕ) := @kernelSignApprox_iff P V _ _ _
    (fun v => Fin n → X v) (fun v => Fin n → Y v) _ ⟨fun v _ => x v⟩ ⟨fun v _ => z v⟩
    y hy θ (Real.exp (-C * n)) J (tensorPow n S) (tensorPow n T)
  simp only [KernelAsympRestricts, AsympRestricts, he]

/-- The four-site spectral witness, with the actual OpenAI-style kernel
monotonicity required on separated placements. -/
def KernelNonTree4Point (O : ThresholdClass) : Prop :=
  ∃ F : SpectralFunctional (Fin 4),
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X Y : V → Type}
      [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (y : V → Fin 4), Function.Injective y →
      ∀ (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ), Integral S → Integral T → S ≠ 0 → T ≠ 0 →
        KernelAsympRestricts y O S T → F.val (place S y) ≤ F.val (place T y)) ∧
    max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

/-- Explicit transport of Alpöge's unit-square separation to a
restriction-preserving finite-site kernel witness. -/
theorem kernelNonTree_of_existsFlat {O : ThresholdClass} (h : ExistsFlat O) : KernelNonTree4Point O := by
  obtain ⟨F,hF,hcross⟩ := h.nonTree4Point
  exact ⟨F,fun y hy S T hS hT hS0 hT0 h => hF S T y hS hT hS0 hT0
    ((kernelAsympRestricts_iff hy O hS0 hT0).mp h),hcross⟩

end
end Shtukas.Stage2
