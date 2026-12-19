module

public import Shtukas.Stage2WidthAndFlatAdapter
public import Shtukas.TrackBScalarMean
public import Shtukas.TrackBUnifiedBridge

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The arithmetic seam: thermal sampling, one scalar mean, and presentations

Mathematical provenance: OpenAI Dec 14, `ERH/Price/{ProductFormula,Global}`
and `Transcendence/Arith/Place/Defs`, and the use of a common mean in
`Beal/Gauss/MeanFormula`; Alpöge `P/M82827:34–51` and `P/M32461:26–63`.
The raw existence proofs are not dependencies of this module.
-/

namespace Shtukas.Stage2

open Shtukas.AlpogeCore.Stage2
open Shtukas.TrackB
open NumberField
open scoped Classical ENNReal

noncomputable section

section Places
variable (K : Type) [Field K] [NumberField K]

/-- Finite places in the release are height-one primes of the ring of integers. -/
abbrev OaiFinPlace := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K}

/-- Absolute local degree `ef`. -/
def finDegree (v : OaiFinPlace K) : ℕ := v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

/-- The absolute value extending `|·|ₚ` (not the norm-powered Mathlib convention). -/
def finAbv (v : OaiFinPlace K) (x : K) : ℝ :=
  (FinitePlace.equivHeightOneSpectrum.symm v) x ^ (finDegree v : ℝ)⁻¹

/-- The finite-place weight in `Place.Defs:186`. -/
def finWeight (v : OaiFinPlace K) : ℝ := finDegree v / (Module.finrank ℚ K : ℝ)

/-- The archimedean weight, with a complex place counted twice. -/
def infWeight (v : InfinitePlace K) : ℝ := v.mult / (Module.finrank ℚ K : ℝ)

theorem finWeight_nonneg (v : OaiFinPlace K) : 0 ≤ finWeight v := by unfold finWeight; positivity

theorem finAbv_pos (v : OaiFinPlace K) {x : K} (hx : x ≠ 0) : 0 < finAbv v x := by
  unfold finAbv
  exact Real.rpow_pos_of_pos ((FinitePlace.equivHeightOneSpectrum.symm v).val.pos hx) _

theorem finAbv_le_one (v : OaiFinPlace K) {x : K} (hx : IsIntegral ℤ x) : finAbv v x ≤ 1 := by
  let y : 𝓞 K := ⟨x, hx⟩
  have h : (FinitePlace.equivHeightOneSpectrum.symm v) x ≤ 1 := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
    exact FinitePlace.norm_le_one K v y
  unfold finAbv
  exact Real.rpow_le_one ((FinitePlace.equivHeightOneSpectrum.symm v).val.nonneg x) h (by positivity)

/-- Weighted log Euclidean norm, with exactly the infinite-place weights of
`ProductFormula.lean:49–56`; `∑ᶠ` keeps the formula independent of enumeration. -/
def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  √(∑ᶠ x, v (T x) ^ 2)

def arch {X : Type} (T : X → K) : ℝ := ∑ v : InfinitePlace K, infWeight v * Real.log (archEu v T)

omit [NumberField K] in
private theorem archEu_pos {X : Type} [Fintype X] (v : InfinitePlace K) {T : X → K} (hT : T ≠ 0) :
    0 < archEu v T := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  have ha : 0 < v (T x) := v.val.pos hx
  rw [archEu, finsum_eq_sum_of_fintype]
  exact Real.sqrt_pos_of_pos ((sq_pos_of_pos ha).trans_le
    (Finset.single_le_sum (fun z _ => sq_nonneg (v (T z))) (Finset.mem_univ x)))

omit [NumberField K] in
/-- Exact multiplicativity of the Euclidean magnitude, including zero. -/
theorem archEu_tmul {X Y : Type} [Fintype X] [Fintype Y] (v : InfinitePlace K) (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  simp only [archEu, finsum_eq_sum_of_fintype, tmul, Fintype.sum_prod_type, map_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul]
  exact Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _

/-- Exact log budget for a Kronecker product of nonzero integral arrays. -/
theorem arch_tmul {X Y : Type} [Fintype X] [Fintype Y] {T : X → K} {U : Y → K}
    (hT : T ≠ 0) (hU : U ≠ 0) : arch (tmul T U) = arch T + arch U := by
  simp only [arch, archEu_tmul, Real.log_mul (archEu_pos _ hT).ne' (archEu_pos _ hU).ne',
    mul_add, Finset.sum_add_distrib]

end Places

variable {K A : Type} [Field K] [NumberField K] [Field A]

/-- Thermal price above one finite place. The upper bound is global over all
locally integral arrays over `A`, not merely over the test which chose it. -/
structure OaiSample (H : OaiColdPrice A) (i : K →+* A) (t : ℝ) (v : OaiFinPlace K) where
  av : AbsoluteValue A ℝ
  price : OaiFlatProfile av
  av_map (x : K) : av (i x) = finAbv v x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T

/-- OpenAI `Price/ProductFormula.lean:74–80`, with the same quantifier order
and the same thermal parameter in `av_map` and the archimedean budget. -/
def OaiProductFormulaAt (H : OaiColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) → ∀ (s : Finset (OaiFinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, OaiSample H i t v,
      0 ≤ (∑ v : s, finWeight v.val * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) + t * arch T

/-- One cold price works for every number-field embedding; only the samples
may depend on the field, embedding, tensor, finite set and temperature. -/
def OaiColdPriceExistsPF (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] : Prop :=
  ∃ H : OaiColdPrice A, ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), OaiProductFormulaAt H i

/-- A nonzero integral placed array, with its true Kronecker product. -/
structure IntegralTensor (K : Type) [Field K] where
  Index : Type
  [finiteIndex : Fintype Index]
  layout : Layout Plane Index
  coeff : Index → K
  nonzero : coeff ≠ 0
  integral : ∀ x, IsIntegral ℤ (coeff x)

attribute [instance] IntegralTensor.finiteIndex

namespace IntegralTensor
variable {K : Type} [Field K]

/-- Tensor product is the actual product array, not a list of tests. -/
@[reducible] def tensor (T U : IntegralTensor K) : IntegralTensor K where
  Index := T.Index × U.Index
  layout := T.layout.prod U.layout
  coeff := tmul T.coeff U.coeff
  nonzero := OaiFlexPrice.tmul_ne_zero T.nonzero U.nonzero
  integral z := (T.integral z.1).mul (U.integral z.2)

/-- Scalar test of coefficient one and zero log budget. -/
def unit (K : Type) [Field K] : IntegralTensor K where
  Index := Unit
  layout := Layout.unit Plane
  coeff := fun _ => 1
  nonzero := Function.ne_iff.mpr ⟨(), one_ne_zero⟩
  integral _ := isIntegral_one

/-- The promoted rational placed format is included without changing entries. -/
def ofPlaced (x : PlacedTensor Plane) (hi : Integral x.T) (hn : x.T ≠ 0) : IntegralTensor ℚ where
  Index := ∀ v, x.X v
  layout := Layout.placed x.y
  coeff := x.T
  nonzero := hn
  integral z := by
    obtain ⟨m, hm⟩ := hi z
    rw [hm]
    exact isIntegral_intCast (R := ℤ) (B := ℚ) m

end IntegralTensor

section Mean
variable {H : OaiColdPrice A} {i : K →+* A} {t : ℝ}

/-- Sample space for the scalar mean. No topology or regularization is
needed; for each sample the valuation above `K` is already pinned. -/
abbrev Samples (H : OaiColdPrice A) (i : K →+* A) (t : ℝ) := ∀ v, OaiSample H i t v

omit [NumberField K] in
theorem coeff_map_ne (j : K →+* A) (T : IntegralTensor K) : j ∘ T.coeff ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp T.nonzero
  exact Function.ne_iff.mpr ⟨x, (map_ne_zero j).mpr hx⟩

/-- Real cold value on the embedded test. -/
def coldRead (H : OaiColdPrice A) (i : K →+* A) (T : IntegralTensor K) : ℝ :=
  H.real T.layout (i ∘ T.coeff)

/-- Uniform real upper bound after moving the entries to the sample field. -/
theorem warm_le_cold (ht : 0 < t) (T : IntegralTensor K) (v : OaiFinPlace K) (p : OaiSample H i t v) :
    p.price.real T.layout (i ∘ T.coeff) ≤ coldRead H i T := by
  have h := H.coe_real T.layout (coeff_map_ne i T)
  apply WithBot.coe_le_coe.mp
  rw [coldRead, h, p.price.coe_real _ (coeff_map_ne i T)]
  exact p.upper _ fun x => by
    change p.av (i (T.coeff x)) ≤ 1
    rw [p.av_map]
    exact Real.rpow_le_one (by unfold finAbv; positivity) (finAbv_le_one v (T.integral x)) ht.le

/-- Bounded warm price. An entry gives a sample-independent lower bound,
while the uniform local-integrality clause supplies the upper bound. -/
def warmRead (ht : 0 < t) (v : OaiFinPlace K) (T : IntegralTensor K) : BddFun (Samples H i t) := by
  let x := (Function.ne_iff.mp T.nonzero).choose
  have hx : T.coeff x ≠ 0 := (Function.ne_iff.mp T.nonzero).choose_spec
  let low := Real.log (finAbv v (T.coeff x) ^ t)
  let hi := coldRead H i T
  refine BddFun.ofAbsBound (fun p => (p v).price.real T.layout (i ∘ T.coeff)) (max |low| |hi|) ?_
  intro p
  have hl := (p v).price.entry_le_val T.layout (i ∘ T.coeff) x
  change logBot ((p v).av (i (T.coeff x))) ≤ _ at hl
  rw [(p v).av_map, logBot, ite_eq_right (Real.rpow_pos_of_pos (finAbv_pos v hx) _).ne',
    ← (p v).price.coe_real _ (coeff_map_ne i T), WithBot.coe_le_coe] at hl
  have hh := warm_le_cold ht T v (p v)
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le low).trans hl),
    hh.trans ((le_abs_self hi).trans (le_max_right ..))⟩

@[simp] theorem warmRead_apply (ht : 0 < t) (v : OaiFinPlace K) (T : IntegralTensor K) (p : Samples H i t) :
    warmRead (H := H) (i := i) ht v T p = (p v).price.real T.layout (i ∘ T.coeff) := rfl

omit [NumberField K] in
private theorem map_tensor (j : K →+* A) (T U : IntegralTensor K) :
    j ∘ (T.tensor U).coeff = tmul (j ∘ T.coeff) (j ∘ U.coeff) := funext fun _ => map_mul j _ _

omit [NumberField K] in
theorem coldRead_tensor (T U : IntegralTensor K) :
    coldRead H i (T.tensor U) = coldRead H i T + coldRead H i U := by
  unfold coldRead
  rw [map_tensor]
  exact H.real_tmul _ _ (coeff_map_ne i T) (coeff_map_ne i U)

theorem warmRead_tensor (ht : 0 < t) (v : OaiFinPlace K) (T U : IntegralTensor K) (p : Samples H i t) :
    warmRead ht v (T.tensor U) p = warmRead ht v T p + warmRead ht v U p := by
  simp only [warmRead_apply]
  rw [show i ∘ tmul T.coeff U.coeff = tmul (i ∘ T.coeff) (i ∘ U.coeff) from map_tensor i T U]
  exact (p v).price.real_tmul _ _ (coeff_map_ne i T) (coeff_map_ne i U)

/-- The exact simultaneous inequality with the individual warm readouts
retained. The mean is chosen once, after fixing only `(K, i, t)`. -/
theorem exists_oaiMean (pf : OaiProductFormulaAt H i) (ht : 0 < t) :
    ∃ m : FinAddMean (Samples H i t), ∀ (T : IntegralTensor K) (s : Finset (OaiFinPlace K)),
      ∑ v ∈ s, finWeight v * (coldRead H i T - m (warmRead ht v T)) ≤ t * arch T.coeff := by
  let B (T : IntegralTensor K) := t * arch T.coeff
  have ha (T U : IntegralTensor K) : B (T.tensor U) = B T + B U := by
    change t * arch (tmul T.coeff U.coeff) = _
    rw [arch_tmul T.nonzero U.nonzero, mul_add]
  have h0 : B (IntegralTensor.unit K) ≤ 0 := by
    simp [B, IntegralTensor.unit, arch, archEu, finsum_eq_sum_of_fintype]
  have hn (v : OaiFinPlace K) (T : IntegralTensor K) (x : Samples H i t) :
      warmRead ht v T x ≤ coldRead H i T := warm_le_cold ht T v (x v)
  have hne (v : OaiFinPlace K) : Nonempty (OaiSample H i t v) := by
    let E := IntegralTensor.unit K
    obtain ⟨P,_⟩ := pf E.layout E.nonzero E.integral {v} ht
    exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩
  apply exists_simultaneous_loss_bound_all_finsets finWeight finWeight_nonneg (coldRead H i) B
    (warmRead ht) (IntegralTensor.unit K) IntegralTensor.tensor h0
    (fun T U => (coldRead_tensor T U).ge) (fun v T U x => (warmRead_tensor ht v T U x).le)
    (fun T U => (ha T U).le) hn
  intro T s ε hε
  obtain ⟨P,hP⟩ := pf T.layout T.nonzero T.integral s ht
  let p (v : OaiFinPlace K) : OaiSample H i t v :=
    if h : v ∈ s then P ⟨v,h⟩ else (hne v).some
  refine ⟨p,(neg_nonpos.mpr hε.le).trans ?_⟩
  simp only [productSlack, sub_apply, BddFun.const_apply, sum_apply, smul_apply, smul_eq_mul]
  have he : ∑ v ∈ s, finWeight v * (coldRead H i T - warmRead ht v T p) =
      -(∑ v : s, finWeight v.val * ((P v).price.real T.layout (i ∘ T.coeff) - H.real T.layout (i ∘ T.coeff))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_attach s (fun v => finWeight v * (coldRead H i T - warmRead ht v T p))]
    refine Finset.sum_congr (by ext v; simp) fun v _ => ?_
    have hpv : p v.val = P v := by
      have hv : v.val ∈ s := v.property
      exact dite_eq_left hv
    simp only [warmRead_apply, coldRead]
    have hp' := congrArg (fun R : OaiSample H i t v => R.price.real T.layout (i ∘ T.coeff)) hpv
    rw [hp']
    ring
  rw [he]
  linarith only [hP]

end Mean

/-! ## One `ScalarPriceSystem` over all finite truncations

Multiplying tests over the **union** is how one proves simultaneous
feasibility of the slack. It has the wrong sign for a superadditive *local
price*. In the scalar system the mixed-truncation product keeps the
**intersection**. Each fixed truncation therefore has the actual tensor
product and the same weight-normalized prices as before.
-/

/-- Test index for simultaneous finite-place readouts. -/
abbrev Truncated (T ν : Type*) := T × Finset ν

/-- Product on test indices for the scalar system (not for slack feasibility). -/
def truncTensor {T ν : Type*} (tensor : T → T → T) (x y : Truncated T ν) : Truncated T ν :=
  (tensor x.1 y.1, x.2 ∩ y.2)

/-- The finite sum of nonnegative local loss functions. -/
def truncLoss {T Ω ν : Type*} (q : ν → T → BddFun Ω) (x : Truncated T ν) : BddFun Ω :=
  ∑ v ∈ x.2, q v x.1

/-- Both sources target this same construction. Subtracting the cold baseline
inside each loss allows a single system on all finite truncations. -/
def scalarSystemOfLoss {T Ω ν : Type*} (tensor : T → T → T) (B : T → ℝ)
    (q : ν → T → BddFun Ω) (m : FinAddMean Ω)
    (hq : ∀ v T x, 0 ≤ q v T x) (hmul : ∀ v T U x, q v (tensor T U) x = q v T x + q v U x)
    (hB : ∀ T U, B (tensor T U) ≤ B T + B U)
    (h : ∀ T (s : Finset ν), ∑ v ∈ s, m (q v T) ≤ B T) : ScalarPriceSystem (Truncated T ν) Ω where
  combine := truncTensor tensor
  cold := fun _ => 0
  localPrice := fun x => -truncLoss q x
  logBudget := fun x => B x.1
  mean := m
  cold_sub _ _ := by simp
  local_super x y p := by
    change -(∑ v ∈ x.2, q v x.1) p + -(∑ v ∈ y.2, q v y.1) p ≤
      -(∑ v ∈ x.2 ∩ y.2, q v (tensor x.1 y.1)) p
    have hs : (∑ v ∈ x.2 ∩ y.2, q v x.1 p) + (∑ v ∈ x.2 ∩ y.2, q v y.1 p) ≤
        (∑ v ∈ x.2, q v x.1 p) + (∑ v ∈ y.2, q v y.1 p) :=
      add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun v _ _ => hq v x.1 p))
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun v _ _ => hq v y.1 p))
    simpa only [sum_apply, hmul, Finset.sum_add_distrib, ← neg_add] using neg_le_neg hs
  budget_sub x y := hB x.1 y.1
  product_formula x := by
    change 0 - m.toLinearMap (-truncLoss q x) ≤ B x.1
    simpa only [truncLoss, map_neg, map_sum, zero_sub, neg_neg] using h x.1 x.2

/-- A weighted place loss in the original `cold - warm` orientation. -/
def oaiLoss {H : OaiColdPrice A} {i : K →+* A} {t : ℝ} (ht : 0 < t)
    (v : OaiFinPlace K) (T : IntegralTensor K) : BddFun (Samples H i t) :=
  finWeight v • (BddFun.const (coldRead H i T) - warmRead ht v T)

@[simp] theorem oaiLoss_apply {H : OaiColdPrice A} {i : K →+* A} {t : ℝ} (ht : 0 < t)
    (v : OaiFinPlace K) (T : IntegralTensor K) (p : Samples H i t) :
    oaiLoss ht v T p = finWeight v * (coldRead H i T - (p v).price.real T.layout (i ∘ T.coeff)) := rfl

/-- End-to-end constructor at a field and a temperature. The mean comes
*directly* from `exists_simultaneous_loss_bound_all_finsets` via `exists_oaiMean`. -/
theorem scalarSystem_of_productFormulaAt {H : OaiColdPrice A} {i : K →+* A} {t : ℝ}
    (pf : OaiProductFormulaAt H i) (ht : 0 < t) :
    ∃ D : ScalarPriceSystem (Truncated (IntegralTensor K) (OaiFinPlace K)) (Samples H i t),
      D.combine = truncTensor IntegralTensor.tensor ∧
      D.cold = 0 ∧ D.localPrice = (fun x => -truncLoss (oaiLoss ht) x) ∧
      D.logBudget = (fun x => t * arch x.1.coeff) ∧
      ∀ T (s : Finset (OaiFinPlace K)),
        ∑ v ∈ s, finWeight v * (coldRead H i T - D.mean (warmRead ht v T)) ≤ t * arch T.coeff := by
  obtain ⟨m,hm⟩ := exists_oaiMean pf ht
  refine ⟨scalarSystemOfLoss IntegralTensor.tensor (fun T => t * arch T.coeff) (oaiLoss ht) m ?_ ?_ ?_ ?_,
    rfl, rfl, rfl, rfl, hm⟩
  · intro v T x
    exact mul_nonneg (finWeight_nonneg _) (sub_nonneg.mpr (warm_le_cold ht T v (x v)))
  · intro v T U x
    simp only [oaiLoss, BddFun.const_apply, smul_apply, smul_eq_mul,
      sub_apply, coldRead_tensor, warmRead_tensor]
    ring
  · intro T U
    change t * arch (tmul T.coeff U.coeff) ≤ t * arch T.coeff + t * arch U.coeff
    rw [arch_tmul T.nonzero U.nonzero, mul_add]
  · intro T s
    have hc (r : ℝ) : m.toLinearMap (BddFun.const r) = r := m.const r
    simpa only [oaiLoss, FinAddMean.instFun, map_smul, map_sub, hc, smul_eq_mul] using hm T s

/-- Global Stage 2 → scalar Stage 3. The same cold price appears in every
fiber; one simultaneous scalar system per field embedding and temperature
handles every placed integral tensor and every finite set of places. -/
theorem scalarSystem_of_oaiColdPrice [CharZero A] [Algebra.IsAlgebraic ℚ A] (h : OaiColdPriceExistsPF A) :
    ∃ H : OaiColdPrice A, ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A) (t : ℝ) (ht : 0 < t),
      ∃ D : ScalarPriceSystem (Truncated (IntegralTensor F) (OaiFinPlace F)) (Samples H i t),
        D.combine = truncTensor IntegralTensor.tensor ∧
        D.cold = 0 ∧ D.localPrice = (fun x => -truncLoss (oaiLoss ht) x) ∧
        D.logBudget = (fun x => t * arch x.1.coeff) ∧
        ∀ T (s : Finset (OaiFinPlace F)),
          ∑ v ∈ s, finWeight v * (coldRead H i T - D.mean (warmRead ht v T)) ≤ t * arch T.coeff := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H, fun i _ ht => scalarSystem_of_productFormulaAt (hH i) ht⟩

/-! ## What transfers to (and from) the fixed-S Liouville law -/

/-- A fixed-place height comparison. `cap` is a hypothesis on the actual warm
prices, not on the averaged loss. Dropping the thermal weights or treating a
nonempty *prime list* as an arbitrary finite set of field places would give
a different statement. -/
theorem fixedSet_height {H : OaiColdPrice A} {i : K →+* A} (pf : OaiProductFormulaAt H i)
    (T : IntegralTensor K) (s : Finset (OaiFinPlace K)) {t : ℝ} (ht : 0 < t) (r : ℝ)
    (W : ℝ) (hW : W = ∑ v : s, finWeight v.val) (hW0 : 0 < W)
    (cap : ∀ v : s, ∀ P : OaiSample H i t v, P.price.real T.layout (i ∘ T.coeff) ≤ r) :
    coldRead H i T ≤ r + t * arch T.coeff / W := by
  obtain ⟨P,hP⟩ := pf T.layout T.nonzero T.integral s ht
  have hh : W * (r - coldRead H i T) ≥
      ∑ v : s, finWeight v.val * ((P v).price.real T.layout (i ∘ T.coeff) - coldRead H i T) := by
    rw [hW, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (cap v (P v)) _) (finWeight_nonneg _)
  have hs : (coldRead H i T - r) * W ≤ t * arch T.coeff := by
    unfold coldRead at hh ⊢
    rw [mul_comm]
    linarith only [hP, hh]
  have h := (le_div_iff₀ hW0).mpr hs
  linarith only [h]

/-- The fixed-S Liouville conclusion from an arithmetic match. The place
translation and the bound on all admitted warm samples are explicit inputs;
this does not pretend that `LiouvilleData` is itself a thermal sample. -/
theorem liouville_comparison_of_pf {H : OaiColdPrice A} {i : ℚ →+* A} (pf : OaiProductFormulaAt H i)
    (F : EuclideanFlat) (x : PlacedTensor Plane) (hi : Integral x.T) (hn : x.T ≠ 0)
    (S : Finset ℕ) (s : Finset (OaiFinPlace ℚ)) (slope hg c v κ N t : ℝ) (ht : 0 < t)
    (hmatch : coldRead H i (IntegralTensor.ofPlaced x hi hn) = F.val x) (hv : v ≤ F.val x)
    (W : ℝ) (hW : W = ∑ p : s, finWeight p.val) (hW0 : 0 < W)
    (hbudget : t * arch x.T ≤ W * (κ * N)) (hd : F.LiouvilleData x S slope hg c)
    (localMatch : F.LiouvilleData x S slope hg c →
      ∀ p : s, ∀ P : OaiSample H i t p,
        P.price.real (Layout.placed x.y) (i ∘ x.T) ≤ max slope 0) : v - κ * N ≤ max slope 0 := by
  have hb : t * arch x.T / W ≤ κ * N := (div_le_iff₀ hW0).mpr (by simpa only [mul_comm (κ * N)] using hbudget)
  have h := fixedSet_height pf (IntegralTensor.ofPlaced x hi hn) s ht (max slope 0) W hW hW0 (localMatch hd)
  change coldRead H i (IntegralTensor.ofPlaced x hi hn) ≤ max slope 0 + t * arch x.T / W at h
  rw [hmatch] at h
  linarith only [h, hv, hb]

/-- In the reverse direction, a putative failure of arithmetic sampling must
actually produce a forbidden integral congruence witness. The input match
below is only a conversion of *failure*, not an assumption of the desired
product inequality. `L, δ, κ` are fixed before the uniform constant `C`. -/
theorem productFormulaAt_of_liouville {H : OaiColdPrice A} {i : K →+* A} (F : MinimalLiouvilleFlat)
    (L : List (PlacedTensor Plane)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ)
    (obstruction : ∀ {X : Type} [Finite X] (B : Layout Plane X) {T : X → K},
      T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) → ∀ (s : Finset (OaiFinPlace K)) {t : ℝ}, 0 < t →
      (∀ P : ∀ v : s, OaiSample H i t v,
        (∑ v : s, finWeight v.val * ((P v).price.real B (i ∘ T) - H.real B (i ∘ T))) + t * arch T < 0) →
      ∀ C : ℝ, ∃ (x : PlacedTensor Plane) (N v r hg : ℝ) (S : Finset ℕ),
        Integral x.T ∧ x.T ≠ 0 ∧ (∀ u, ‖x.y u‖ ≤ 1) ∧ 1 ≤ N ∧ x.SupportEntropyLE N ∧
        (∀ p ∈ S, p.Prime) ∧ (∀ G ∈ F.K, (∀ l ∈ L, G.val l ≤ F.F.val l + δ) → v ≤ G.val x) ∧
        F.F.LiouvilleData x S r hg (C * N) ∧ max r 0 < v - κ * N) : OaiProductFormulaAt H i := by
  obtain ⟨C,hC⟩ := F.liouville L δ κ hL hδ hκ
  intro X _ B T hT hi s t ht
  by_contra hn
  have hneg (P : ∀ v : s, OaiSample H i t v) := lt_of_not_ge (fun h => hn ⟨P,h⟩)
  obtain ⟨x,N,v,r,hg,S,hxi,hxn,hy,hN,he,hS,hG,hd,hbad⟩ := obstruction B hT hi s ht hneg C
  exact hbad.not_ge (hC x N v r hg S hxi hxn hy hN he hS hG hd)

/-- At the empty truncation the product formula has no local conditions. -/
theorem arch_nonneg_of_pf {H : OaiColdPrice A} {i : K →+* A} (pf : OaiProductFormulaAt H i)
    (T : IntegralTensor K) : 0 ≤ arch T.coeff := by
  obtain ⟨_, h⟩ := pf T.layout T.nonzero T.integral ∅ (t := 1) one_pos
  simpa using h

/-- In contrast, at an empty prime set the Liouville congruence datum is
impossible at positive exponential gain, even for a single test. -/
theorem no_liouvilleData_empty (F : EuclideanFlat) (x : PlacedTensor Plane)
    (hi : Integral x.T) (hn : x.T ≠ 0) {r h c : ℝ} (hc : 0 < c) :
    ¬ F.LiouvilleData x ∅ r h c := by
  intro hd
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hn
  obtain ⟨a, ha⟩ := hi z
  have ha0 : a ≠ 0 := fun e => hz (by simp [ha,e])
  have hlarge : 1 ≤ |(x.T z : ℝ)| := by
    rw [ha, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr ha0) : (1 : ℤ) ≤ |a|)
  obtain ⟨m, ⟨_, _, _, hh⟩, hm⟩ := (hd.and_eventually (Filter.eventually_ge_atTop (1 : ℕ))).exists
  have hb := hh (fun v _ => z v)
  rw [tensorPow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Rat.cast_pow, abs_pow,
    Finset.prod_empty] at hb
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : 1 < Real.exp (c * m) := Real.one_lt_exp_iff.mpr (mul_pos hc hm')
  exact he.not_ge ((le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hlarge)).trans hb)

/-- The scalar quantifier relaxation is strict in general (no assertion is
made here about non-attainment in the particular OAI sample space). -/
theorem weakFeasible_without_point :
    ∃ f : BddFun (Set.Ioc (0 : ℝ) 1), WeakFeasible f ∧ ¬ ∃ x, 0 ≤ f x := by
  let f := BddFun.ofAbsBound (fun x : Set.Ioc (0 : ℝ) 1 => -x.val) 1
    (fun x => by rw [abs_neg, abs_of_pos x.property.1]; exact x.property.2)
  refine ⟨f, ?_, ?_⟩
  · intro ε hε
    exact ⟨⟨min ε 1, lt_min hε zero_lt_one, min_le_right ..⟩, neg_le_neg (min_le_left ..)⟩
  · rintro ⟨x,hx⟩
    exact (neg_lt_zero.mpr x.property.1).not_ge hx

/-! ## An exact common test: marked dyadic tensors

A marked tensor can have arbitrarily many placed coordinates. Its single
nonzero coefficient is `2^n`. On the geometric side the presentation is a
one-row, one-column integral map by that **same** coefficient. Tensoring
replaces the columns by their Kronecker product, not a pair of unrelated
packets. Saturation and relative rank calculate the resulting defect.
-/

open Shtukas.AlpogeCore.Stage3
open Shtukas.SevenField (MinimalV746865Seven)

/-- The rational place–prime correspondence in Mathlib. -/
def rationalPrime : OaiFinPlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv

/-- The prime at which the dyadic example has positive loss. -/
def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

private theorem dyadicValuation (ℓ : Nat.Primes) (n : ℕ) :
    padicValInt ℓ.val ((2 : ℤ)^n) = if ℓ = twoPrime then n else 0 := by
  have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
  have h2 : padicValInt ℓ.val 2 = if ℓ = twoPrime then 1 else 0 := by
    by_cases h : ℓ = twoPrime
    · subst ℓ
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [ite_eq_left (rfl : twoPrime = twoPrime)]
      exact padicValInt_self (p := 2)
    · rw [ite_eq_right h]
      apply padicValInt.eq_zero_of_not_dvd
      intro hd
      have e : ℓ.val = 2 := (Nat.prime_dvd_prime_iff_eq ℓ.property Nat.prime_two).mp (by exact_mod_cast hd)
      exact h (Subtype.ext e)
  induction n with
  | zero => simp [padicValInt.one]
  | succ n ih =>
    rw [pow_succ, padicValInt.mul (by positivity) (by norm_num), ih, h2]
    split <;> simp

private theorem scalarColumn {R : Type} [CommRing R] (q : R) :
    (Matrix.of (fun (_ _ : Unit) => q)) = q • (1 : Matrix Unit Unit R) := by
  ext i j
  cases i; cases j
  simp

theorem scalarCol_top {R : Type} [Field R] (M : SubmoduleSystem.{0} R) (q : R) (hq : q ≠ 0) :
    SubmoduleSystem.Sub.colMul (fun _ : Unit => q) (⊤ : M.Sub Unit) = ⊤ := by
  apply SubmoduleSystem.Sub.ext
  apply top_unique
  intro x _
  change x ∈ Submodule.map (matAct M.W (Matrix.of fun (_ _ : Unit) => q)) ⊤
  refine ⟨q⁻¹ • x, Submodule.mem_top, ?_⟩
  funext j
  simp [matAct, Pi.smul_apply, smul_smul, hq]

theorem diag_bot (B : GlobalArakelovGaussianSpace) :
    diagSub (fun _ : Unit => (⊥ : B.M.Sub Unit)) = ⊥ := by
  rw [diagSub, iInf_unique]
  apply SubmoduleSystem.Sub.ext
  simp only [SubmoduleSystem.Sub.comap]
  have hm : (fun (_ _ : Unit) => if True then (1 : ℚ) else 0 : Matrix Unit Unit ℚ) = 1 := by
    ext i j
    cases i; cases j
    simp
  rw [hm]
  have h := matAct_one (R := ℚ) B.M.W (ι := Unit)
  exact congrArg (fun f : (Unit → B.M.W) →ₗ[ℚ] (Unit → B.M.W) =>
    (⊥ : Submodule ℚ (Unit → B.M.W)).comap f) h |>.trans (Submodule.comap_id _)

theorem bot_is_generator (B : GlobalArakelovGaussianSpace) :
    (⊥ : B.M.Sub Unit) ∈ B.toLocalGaussianSpace.gens := by
  let z : PartitionFiltration GridAlphabet := PartitionFiltration.zeroFiltration
  have hz := Shtukas.Pruning.zeroLocal GridAlphabet
  have hblock : blockKer (∅ : Finset GridAlphabet) = ⊤ := by
    apply top_le_iff.mp
    intro a b _
    exact blockKer_iff.mpr (by simp)
  have hEnt : blockEntropy (∅ : Finset GridAlphabet) ⊤ = 0 := by
    have hh (a b : Config GridAlphabet) : (⊤ : Partition GridAlphabet) a b := trivial
    simp [blockEntropy, hh]
  have hGram : PartitionFiltration.gram ∅ z z = 0 := by
    rw [PartitionFiltration.gram, hblock, hEnt]
    simp
  have hc : PartitionFiltration.Compatible ∅ z z := by
    refine ⟨hz,hz,fun s t => Or.inl ?_⟩
    simp [PartitionFiltration.withBlock, hblock]
  have h := B.chain ∅ z z ⟨∅,hz⟩ ⟨∅,hz⟩ hc 0 0 0
    (by simp [hGram]) (by simp [hGram]) (by simp [hGram]) 1 1
  have hv : B.M.val ((B.F z).step 1) = 0 := by
    simpa only [inf_idem, gaussianLaw_zero, show ¬ ((1 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 0) by norm_num,
      ite_false] using h
  have he : (B.F z).step 1 = ⊥ := by
    by_contra hn
    have hp := B.M.val_strictMono (lt_of_le_of_ne bot_le (fun e => hn e.symm))
    rw [B.M.val_bot, hv] at hp
    exact (lt_irrefl _ hp)
  exact ⟨z, 1, ⟨∅,hz⟩, he.symm⟩

/-- The one-column presentation of multiplication by `2^n` on a single row. -/
@[reducible] def dyadicPacket (B : GlobalArakelovGaussianSpace) (n : ℕ) : ArakelovPacket B where
  Rows := Unit
  n := 1
  generators := fun _ => ⊥
  columns := fun _ _ => 2^n
  chain := fun j => if j = 0 then ⊥ else ⊤
  generated _ := bot_is_generator B
  start := by rw [ite_eq_left rfl, diag_bot]
  grow j := by
    have e : j = 0 := Subsingleton.elim ..
    subst j
    change (if (1 : ℕ) = 0 then ⊥ else ⊤) = (if (0 : ℕ) = 0 then ⊥ else ⊤) ⊔ _
    simp only [Nat.one_ne_zero, ite_false, ite_true, bot_sup_eq]
    exact (scalarCol_top B.M.toSubmoduleSystem _ (by exact_mod_cast (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)))).symm
  finish := ite_eq_right Nat.one_ne_zero

private theorem pow_unit {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (S : M.Sub Unit) :
    S.pow Unit = S := by
  apply SubmoduleSystem.Sub.ext
  change (⨅ j : Unit, S.val.comap (LinearMap.pi fun _ : Unit => LinearMap.proj j)) = S.val
  rw [iInf_unique]
  have h : (LinearMap.pi fun _ : Unit => LinearMap.proj (default : Unit) (R := R) (φ := fun _ => M.W)) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext j
    cases j
    rfl
  rw [h, Submodule.comap_id]

private theorem scalar_map_comp {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R}
    (S : M.Sub Unit) (a b : R) :
    (S.map (b • (1 : Matrix Unit Unit R))).map (a • (1 : Matrix Unit Unit R)) =
      S.map ((a * b) • (1 : Matrix Unit Unit R)) := by
  apply SubmoduleSystem.Sub.ext
  change (S.val.map _).map _ = S.val.map _
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  funext j
  cases j
  simp [matAct, mul_smul]

private theorem scalar_map_one {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} (S : M.Sub Unit) :
    S.map (1 • (1 : Matrix Unit Unit R)) = S := by
  apply SubmoduleSystem.Sub.ext
  simp only [SubmoduleSystem.Sub.map, one_smul, matAct_one, Submodule.map_id]

private theorem unit_map_mono {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R}
    {X Y : M.Sub Unit} (k : Matrix Unit Unit R) (h : X ≤ Y) : X.map k ≤ Y.map k :=
  Submodule.map_mono h

private theorem unit_le_comap {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R}
    {X Y : M.Sub Unit} (k : Matrix Unit Unit R) : X ≤ Y.comap k ↔ X.map k ≤ Y :=
  Submodule.map_le_iff_le_comap.symm

private theorem rank_sup_left {R : Type} [CommRing R] (M : RankedSystem.{0} R)
    (X Y : M.toSubmoduleSystem.Sub Unit) : M.rel (X ⊔ Y) Y = M.rel X Y := by
  have hm : X.map (1 : Matrix Unit Unit R) = X := by simpa only [one_smul] using scalar_map_one X
  have hc : Y.comap (1 : Matrix Unit Unit R) = Y := by
    apply SubmoduleSystem.Sub.ext
    simp [SubmoduleSystem.Sub.comap, matAct_one]
  simpa only [hm,hc] using M.rel_map (1 : Matrix Unit Unit R) X Y

private theorem rel_left_mono {R : Type} [CommRing R] (M : RankedSystem.{0} R)
    {X Y Z : M.toSubmoduleSystem.Sub Unit} (h : X ≤ Y) : M.rel X Z ≤ M.rel Y Z := by
  rw [← rank_sup_left M X Z, ← rank_sup_left M Y Z,
    M.rel_add le_sup_right (sup_le_sup_right h Z)]
  exact le_add_self

private theorem shift_zero (T : PadicLattice) (x : T.L Unit) : T.shift 0 Unit x = x := by
  apply (T.shift 0 Unit).injective
  rw [← T.shift_add, zero_add]

private theorem base_cut (T : PadicLattice) (n : ℕ) :
    T.rel (T.o.pow Unit) (T.shiftC (n : ℝ) (T.o.pow Unit)) = (n : ℝ≥0∞) := by
  let b : T.L Unit := ⟨_, T.pow_mem Unit⟩
  rw [T.shiftC_L (n : ℝ) b]
  have hh := T.shift_rel (n : ℝ) Unit b (T.shift (-(n : ℝ)) Unit b)
  rw [← T.shift_add, add_neg_cancel, shift_zero] at hh
  rw [← hh]
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one, ENNReal.ofReal_natCast] using
    (T.shift_base (n : ℝ) Unit (by positivity)).2

/-- Relative rank of a saturated line against the dyadic cuts. This is the
rank calculation that makes the common carrier additive, rather than just
concatenating two packets. -/
theorem pure_dyadic_rank (T : PadicLattice) (hp : T.IsPadic 2) (I : T.Sub Unit) (hI : T.IsPure I) (n : ℕ) :
    T.rel I (T.shiftC (n : ℝ) (T.o.pow Unit)) = (n : ℝ≥0∞) * T.rel I (T.shiftC 1 (T.o.pow Unit)) := by
  let O := T.o.pow Unit
  let C (k : ℕ) := T.shiftC (k : ℝ) O
  let M (k : ℕ) := (2 : ℤ)^k • (1 : Matrix Unit Unit ℤ)
  have val (k : ℕ) : padicValInt 2 ((2 : ℤ)^k) = k := by
    have h := dyadicValuation twoPrime k
    rw [ite_eq_left (rfl : twoPrime = twoPrime)] at h
    exact h
  have hmap (k : ℕ) (J : T.Sub Unit) (hJ : J ∈ T.C Unit) : J.map (M k) = T.shiftC (k : ℝ) J := by
    simpa only [M, val] using hp J hJ ((2 : ℤ)^k) (by positivity)
  have hO : O ∈ T.C Unit := T.L_le_C Unit (T.pow_mem Unit)
  have e (k : ℕ) : O.map (M k) = C k := hmap k O hO
  have hm (a b : ℕ) (J : T.Sub Unit) : (J.map (M b)).map (M a) = J.map (M (a + b)) := by
    simp only [M, scalar_map_comp, ← pow_add]
  have hC0 : C 0 = O := by rw [← e]; exact scalar_map_one _
  have hC (k : ℕ) : C k ≤ O := T.shiftC_le _ (by positivity) _ hO
  have hstep (k : ℕ) : C (k + 1) ≤ C k := by
    rw [← e (k+1), ← hm, e 1, ← e k]
    exact unit_map_mono _ (hC 1)
  have ho (k : ℕ) : T.rel O (C k) = k := base_cut T k
  have hrel (k : ℕ) : T.rel (C k) (C (k+1)) = 1 := by
    have h := T.rel_add (hstep k) (hC k)
    rw [ho, ho, Nat.cast_succ] at h
    apply (ENNReal.add_right_inj (ENNReal.natCast_ne_top k)).mp
    exact h.symm
  have hpre (k : ℕ) : O ⊓ (C (k+1)).comap (M k) = C 1 := by
    let J := O ⊓ (C (k+1)).comap (M k)
    have hle : C 1 ≤ J := by
      apply le_inf (hC 1)
      apply (unit_le_comap (M k)).mpr
      rw [← e 1, hm, e]
    have hj : T.rel O J = 1 := by
      rw [show J = _ from rfl, T.rel_inf, ← T.rel_map, e,
        sup_eq_left.mpr (hstep k), hrel]
    have hr := T.rel_add hle (inf_le_left : J ≤ O)
    rw [ho, Nat.cast_one, hj] at hr
    have hz : T.rel J (C 1) = 0 := (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hr.symm.trans (add_zero _).symm)
    exact (T.strict hz).antisymm hle
  have hc1 : C 1 = T.shiftC 1 (T.o.pow Unit) := by simp [C,O]
  rw [← hc1]
  change T.rel I (C n) = (n : ℝ≥0∞) * T.rel I (C 1)
  induction n with
  | zero => simp only [hC0, Nat.cast_zero, zero_mul]; exact T.rel_eq_zero_of_le hI.2.1
  | succ n ih =>
    have hpure (k : ℕ) : I ⊓ C k = I.map (M k) :=
      (hI.2.2 _ (by positivity)).trans (hmap k I hI.1).symm
    have hsub : I.map (M n) ≤ I := by rw [← hpure]; exact inf_le_left
    have hinc : T.rel (I.map (M n)) (I.map (M (n+1))) = T.rel I (C 1) := by
      rw [← hpure (n+1), ← T.rel_inf (I.map (M n)) (I ⊓ C (n+1)), ← inf_assoc,
        inf_eq_left.mpr hsub, T.rel_inf, ← rank_sup_left T.toRankedSystem,
        T.rel_map, ← T.rel_inf I, ← hpre n]
      have he := T.rel_inf I (O ⊓ (C (n+1)).comap (M n))
      rwa [← inf_assoc, inf_eq_left.mpr hI.2.1] at he
    rw [← T.rel_inf I (C (n + 1)), T.rel_add (inf_le_inf_left _ (hstep n)) inf_le_left,
      T.rel_inf I (C n), hpure n, hpure (n+1), hinc, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- The geometric defect is *exactly* `n log 2` at the dyadic place and zero
elsewhere. The proof uses `intMap_pure` and the saturated-cut rank formula. -/
theorem dyadicPacket_cost (B : GlobalArakelovGaussianSpace) (n : ℕ) (ℓ : Nat.Primes) :
    (dyadicPacket B n).localCost ℓ =
      ENNReal.ofReal (if ℓ = twoPrime then (n : ℝ) * Real.log 2 else 0) := by
  let T := (B.pl ℓ).T
  let O := T.o.pow Unit
  let X := B.intMap ℓ (⊤ : B.M.Sub Unit)
  let Y := B.intMap ℓ (⊥ : B.M.Sub Unit)
  have hX : T.IsPure X ∧ T.colength X = 1 := by
    simpa only [X, T, show B.M.val (⊤ : B.M.Sub Unit) = 1 from B.mass] using B.intMap_pure ℓ (⊤ : B.M.Sub Unit)
  have hY : T.IsPure Y ∧ T.colength Y = 0 := by
    simpa only [Y, T, B.M.val_bot] using B.intMap_pure ℓ (⊥ : B.M.Sub Unit)
  have hcol : SubmoduleSystem.Sub.colMul (fun _ : Unit => (2 : ℤ)^n) T.o =
      T.shiftC (padicValInt ℓ.val ((2 : ℤ)^n) : ℝ) O := by
    rw [SubmoduleSystem.Sub.colMul, scalarColumn, show T.o = O from (pow_unit T.o).symm]
    exact B.padic ℓ O (T.L_le_C Unit (T.pow_mem Unit)) _ (by positivity)
  have hlocal : (dyadicPacket B n).localCost ℓ = ENNReal.ofReal (Real.log ℓ) *
      T.rel X (Y ⊔ T.shiftC (padicValInt ℓ.val ((2 : ℤ)^n) : ℝ) O) := by
    unfold ArakelovPacket.localCost
    rw [Fintype.sum_unique]
    change _ * T.rel X (Y ⊔ SubmoduleSystem.Sub.colMul (fun _ : Unit => (2 : ℤ)^n) T.o) = _
    rw [hcol]
  rw [hlocal, dyadicValuation]
  by_cases he : ℓ = twoPrime
  · subst ℓ
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hfin : T.rel O (T.shiftC 1 O) ≠ ⊤ := by
      have hb : T.rel O (T.shiftC 1 O) = (1 : ℝ≥0∞) := by simpa [O] using base_cut T 1
      exact hb.trans_ne ENNReal.one_ne_top
    have heX : T.rel X (T.shiftC 1 O) = 1 := by
      have hp := hX.2
      change (T.rel X (T.shiftC 1 O)).toReal = 1 at hp
      have hfin' := ne_top_of_le_ne_top hfin (rel_left_mono T.toRankedSystem hX.1.2.1)
      rw [← ENNReal.ofReal_toReal hfin', hp, ENNReal.ofReal_one]
    have heY : T.rel Y (T.shiftC 1 O) = 0 := by
      have hp := hY.2
      change (T.rel Y (T.shiftC 1 O)).toReal = 0 at hp
      exact ((ENNReal.toReal_eq_zero_iff _).mp hp).resolve_right
        (ne_top_of_le_ne_top hfin (rel_left_mono T.toRankedSystem hY.1.2.1))
    have hp : T.IsPadic 2 := B.padic twoPrime
    have hx := pure_dyadic_rank T hp X hX.1 n
    have hy := pure_dyadic_rank T hp Y hY.1 n
    rw [heX, mul_one] at hx
    rw [heY, mul_zero] at hy
    rw [sup_eq_right.mpr (T.strict hy), hx]
    change ENNReal.ofReal (Real.log 2) * (n : ℝ≥0∞) = _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)), mul_comm]
  · rw [ite_eq_right he, ite_eq_right he, Nat.cast_zero, ENNReal.ofReal_zero]
    have e := B.padic ℓ O (T.L_le_C Unit (T.pow_mem Unit)) 1 one_ne_zero
    rw [padicValInt.one, Nat.cast_zero] at e
    have hez : T.shiftC 0 O = O := e.symm.trans (scalar_map_one (R := ℤ) O)
    rw [hez, T.rel_eq_zero_of_le (hX.1.2.1.trans le_sup_right), mul_zero]

/-- All feasible transport plans in the one-row presentation have shares
`(0,1)`. Thus even the entropy supremum is exactly `log(2^n)`. -/
theorem dyadicPacket_budget (B : GlobalArakelovGaussianSpace) (n : ℕ) :
    (dyadicPacket B n).archBudget = (n : ℝ) * Real.log 2 := by
  let p := dyadicPacket B n
  obtain ⟨w,hw,_⟩ := B.productFormula p.n p.generators p.columns p.chain p.generated p.start p.grow p.finish
  have ent (z : Matrix p.Rows (p.Rows ⊕ Fin p.n) ℝ) (hz : TransportPlan p.transportMatrix p.shares z) :
      transportEntropy p.transportMatrix z = (n : ℝ) * Real.log 2 := by
    have h0 := hz.col (Sum.inl ())
    have h1 := hz.col (Sum.inr (0 : Fin 1))
    rw [Fintype.sum_unique] at h0 h1
    change z () (Sum.inl ()) = B.M.val ⊥ at h0
    change z () (Sum.inr 0) = B.M.val (⊤ : B.M.Sub Unit) - B.M.val ⊥ at h1
    rw [B.M.val_bot] at h0 h1
    rw [show B.M.val (⊤ : B.M.Sub Unit) = 1 from B.mass, sub_zero] at h1
    unfold transportEntropy
    rw [Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    have hz0 : p.transportMatrix () (Sum.inl ()) = 1 := by rfl
    have hz1 : p.transportMatrix () (Sum.inr (0 : Fin 1)) = 2^n := by rfl
    change (z () (Sum.inl ()) * Real.log |(p.transportMatrix () (Sum.inl ()) : ℝ)| +
      Real.negMulLog (z () (Sum.inl ()))) +
      (z () (Sum.inr 0) * Real.log |(p.transportMatrix () (Sum.inr 0) : ℝ)| + Real.negMulLog (z () (Sum.inr 0))) = _
    simp [h0, h1, hz0, hz1, Real.log_pow, abs_pow]
  have hset : {z | ∃ w, TransportPlan p.transportMatrix p.shares w ∧ z = transportEntropy p.transportMatrix w} =
      {(n : ℝ) * Real.log 2} := by
    ext z
    exact ⟨fun ⟨u,hu,e⟩ => e.trans (ent u hu), fun e => ⟨w,hw,e.trans (ent w hw).symm⟩⟩
  change sSup _ = _
  rw [hset, csSup_singleton]

/-- Common carrier with an actual placed tensor, a marked nonzero entry,
and a presentation certified to use that entry as its one column. -/
structure CommonPlacedCarrier (B : MinimalV746865Seven) where
  data : IntegralTensor ℚ
  mark : data.Index
  power : ℕ
  entries : ∀ x, data.coeff x = if x = mark then (2 : ℚ)^power else 0
  packet : ArakelovPacket B.toGlobal
  packet_eq : packet = dyadicPacket B.toGlobal power

namespace CommonPlacedCarrier

variable {B : MinimalV746865Seven}

/-- A marked entry in any finite layout. In particular the layout may have
several active sites and the other entries need not be removed from it. -/
def marked (B : MinimalV746865Seven) {X : Type} [Fintype X] (L : Layout Plane X) (x : X) (n : ℕ) :
    CommonPlacedCarrier B where
  data := ⟨X,L,fun z => if z = x then (2 : ℚ)^n else 0,
    Function.ne_iff.mpr ⟨x,by simp⟩,
    fun z => by
      split
      · exact (isIntegral_intCast (R := ℤ) (B := ℚ) 2).pow n
      · exact isIntegral_zero⟩
  mark := x
  power := n
  entries _ := rfl
  packet := dyadicPacket B.toGlobal n
  packet_eq := rfl

/-- Tensoring preserves the mark, multiplies the actual coefficients and
multiplies the two one-column presentation coefficients. -/
def tensor (T U : CommonPlacedCarrier B) : CommonPlacedCarrier B where
  data := T.data.tensor U.data
  mark := (T.mark, U.mark)
  power := T.power + U.power
  entries z := by
    change T.data.coeff z.1 * U.data.coeff z.2 = _
    rw [T.entries, U.entries, pow_add]
    obtain ⟨x,y⟩ := z
    by_cases h : x = T.mark <;> by_cases k : y = U.mark
    · rw [ite_eq_left (Prod.ext h k)]
      simp [h,k]
    · rw [ite_eq_right (fun e : (x,y) = (T.mark,U.mark) => k (congrArg Prod.snd e))]
      simp [h,k]
    · rw [ite_eq_right (fun e : (x,y) = (T.mark,U.mark) => h (congrArg Prod.fst e))]
      simp [h,k]
    · rw [ite_eq_right (fun e : (x,y) = (T.mark,U.mark) => h (congrArg Prod.fst e))]
      simp [h,k]
  packet := dyadicPacket B.toGlobal (T.power + U.power)
  packet_eq := rfl

@[simp] theorem tensor_data (T U : CommonPlacedCarrier B) : (T.tensor U).data = T.data.tensor U.data := rfl

/-- The coefficient in the certified presentation is the marked entry. -/
theorem column_readout (T : CommonPlacedCarrier B) :
    (∃ _ : T.packet.Rows ≃ Unit, ∃ _ : Fin T.packet.n ≃ Fin 1,
      ∀ r c, ((T.packet.columns r c : ℤ) : ℚ) = T.data.coeff T.mark) := by
  rw [T.packet_eq]
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ _ => ?_⟩
  simp [T.entries]

/-- Concrete two-site format. The actual arithmetic defect at exponent one
will be `log 2`; this is not a dummy all-zero price. -/
def test (B : MinimalV746865Seven) : CommonPlacedCarrier B :=
  marked B (Layout.placed (V := Fin 2) (A := fun _ => Bool) ![0, !₂[1,0]]) (fun _ => false) 1

/-- At any place, the actual geometric local rank defect is retained. -/
def geoLoss (v : OaiFinPlace ℚ) (T : CommonPlacedCarrier B) : ℝ :=
  (T.packet.localCost (rationalPrime v)).toReal

theorem geoLoss_eq (v : OaiFinPlace ℚ) (T : CommonPlacedCarrier B) :
    geoLoss v T = if rationalPrime v = twoPrime then (T.power : ℝ) * Real.log 2 else 0 := by
  rw [geoLoss, T.packet_eq, dyadicPacket_cost, ENNReal.toReal_ofReal]
  split <;> positivity

theorem geoLoss_add (v : OaiFinPlace ℚ) (T U : CommonPlacedCarrier B) :
    geoLoss v (T.tensor U) = geoLoss v T + geoLoss v U := by
  simp only [geoLoss_eq]
  split
  · change ((T.power + U.power : ℕ) : ℝ) * Real.log 2 = _
    push_cast
    ring
  · simp

/-- The archimedean budget is the actual Euclidean height of the marked
integral array, not a free, enlarged budget. -/
theorem arch_readout (T : CommonPlacedCarrier B) : arch T.data.coeff = (T.power : ℝ) * Real.log 2 := by
  have he (v : InfinitePlace ℚ) : archEu v T.data.coeff = (2 : ℝ)^T.power := by
    have ev (q : ℚ) : v q = |(q : ℝ)| := by
      rw [← InfinitePlace.norm_embedding_eq, show v.embedding = Rat.castHom ℂ from RingHom.ext_rat _ _]
      simp [Complex.norm_ratCast]
    have h (x : T.data.Index) : v (T.data.coeff x) ^ 2 =
        if x = T.mark then ((2 : ℝ)^T.power)^2 else 0 := by
      rw [T.entries, ev]
      split <;> simp [abs_pow]
    rw [archEu, finsum_eq_sum_of_fintype]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2^T.power)]
  simp only [arch, he, Real.log_pow, ← Finset.sum_mul, infWeight, Module.finrank_self, Nat.cast_one, div_one]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]

/-- Use the promoted Arakelov product-formula extractor, retaining *every*
finite truncation of the defect. -/
theorem geoLoss_bound (T : CommonPlacedCarrier B) (s : Finset (OaiFinPlace ℚ)) :
    ∑ v ∈ s, geoLoss v T ≤ arch T.data.coeff := by
  let S := s.map rationalPrime.toEmbedding
  calc
    _ = ∑ ℓ ∈ S, (T.packet.localCost ℓ).toReal := (Finset.sum_map s rationalPrime.toEmbedding _).symm
    _ = T.packet.restrictedCost (S : Set Nat.Primes) := by
      rw [ArakelovPacket.restrictedCost]
      change _ = (∑' ℓ : S, T.packet.localCost ℓ).toReal
      rw [Finset.tsum_subtype, ENNReal.toReal_sum]
      intro ℓ _
      rw [T.packet_eq, dyadicPacket_cost]
      exact ENNReal.ofReal_ne_top
    _ ≤ T.packet.archBudget := T.packet.restrictedCost_le _
    _ = _ := by rw [T.packet_eq, dyadicPacket_budget, arch_readout]

end CommonPlacedCarrier

private theorem finDegree_pos (v : OaiFinPlace ℚ) : 0 < finDegree v :=
  Nat.mul_pos (Ideal.ramificationIdx_pos ℤ v.asIdeal) (Ideal.inertiaDeg_pos v.asIdeal ℤ)

private theorem rational_two_value (v : OaiFinPlace ℚ) :
    (FinitePlace.equivHeightOneSpectrum.symm v) 2 = if rationalPrime v = twoPrime then (2 : ℝ)⁻¹ else 1 := by
  open IsDedekindDomain in
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def]
  have hr : (algebraMap (𝓞 ℚ) ℚ) 2 = 2 := map_ofNat _ _
  rw [← hr, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  by_cases he : rationalPrime v = twoPrime
  · have he' : Rat.HeightOneSpectrum.natGenerator v = 2 := congrArg Subtype.val he
    let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have hspan : v.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
      have ha := (Rat.HeightOneSpectrum.span_natGenerator v).symm
      rw [he'] at ha
      have hb := congrArg (Ideal.map (e.symm : ℤ →+* 𝓞 ℚ)) ha
      have heq : (e.symm : ℤ →+* 𝓞 ℚ).comp (e : 𝓞 ℚ →+* ℤ) = RingHom.id _ := by ext x; simp
      change Ideal.map (e.symm : ℤ →+* 𝓞 ℚ) (Ideal.map (e : 𝓞 ℚ →+* ℤ) v.asIdeal) = _ at hb
      rw [Ideal.map_map, heq, Ideal.map_id, Ideal.map_span, Set.image_singleton] at hb
      exact hb.trans (congrArg (fun x : 𝓞 ℚ => Ideal.span {x}) (map_ofNat e.symm 2))
    rw [ite_eq_left he, v.intValuation_singleton (by norm_num) hspan,
      WithZeroMulInt.toNNReal_neg_apply _ (by simp), WithZero.log_exp]
    have habs : Ideal.absNorm v.asIdeal = 2 := by
      rw [hspan, Ideal.absNorm_span_singleton, show (2 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (2 : ℤ) by norm_num,
        Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one]
      rfl
    norm_cast
    simp [habs]
  · have hnot : (2 : 𝓞 ℚ) ∉ v.asIdeal := by
      intro h
      have hd : Rat.HeightOneSpectrum.natGenerator v ∣ 2 :=
        (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr (by
          let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
          have hm := Ideal.mem_map_of_mem (e : 𝓞 ℚ →+* ℤ) h
          change e (2 : 𝓞 ℚ) ∈ _ at hm
          rwa [map_ofNat] at hm)
      apply he
      apply Subtype.ext
      exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) Nat.prime_two).mp hd
    rw [ite_eq_right he, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot, map_one, NNReal.coe_one]

/-- The finite-place weight cancels the absolute local degree *exactly*.
No residue-degree or ramification convention is discarded by fiat. -/
theorem weighted_dyadic_log (v : OaiFinPlace ℚ) (n : ℕ) :
    finWeight v * (-Real.log (finAbv v ((2 : ℚ)^n))) =
      if rationalPrime v = twoPrime then (n : ℝ) * Real.log 2 else 0 := by
  let a := (FinitePlace.equivHeightOneSpectrum.symm v).val
  have hp : 0 < a (2 : ℚ) := a.pos (by norm_num)
  have hd : (finDegree v : ℝ) ≠ 0 := by exact_mod_cast (finDegree_pos v).ne'
  unfold finWeight finAbv
  rw [Module.finrank_self, Nat.cast_one, div_one]
  change (finDegree v : ℝ) * -Real.log (a ((2 : ℚ)^n) ^ (finDegree v : ℝ)⁻¹) = _
  rw [map_pow, Real.log_rpow (pow_pos hp _), Real.log_pow,
    show (finDegree v : ℝ) * -((finDegree v : ℝ)⁻¹ * ((n : ℝ) * Real.log (a 2))) =
      -(n : ℝ) * Real.log (a 2) by field_simp]
  change -(n : ℝ) * Real.log ((FinitePlace.equivHeightOneSpectrum.symm v) 2) = _
  rw [rational_two_value]
  split <;> simp [Real.log_inv]

private theorem val_marked {P K X : Type} [Field K] [Finite X] [DecidableEq X] {a : AbsoluteValue K ℝ}
    (D : OaiFlexPrice P a) (L : Layout P X) (x : X) (c : K) :
    D.val L (fun z => if z = x then c else 0) = logBot (a c) := by
  have he : (fun z : X => if z = x then c else 0) = c • (fun z => if z = x then 1 else 0 : X → K) := by
    funext z
    by_cases hz : z = x <;> simp [hz]
  rw [he, D.val_smul, D.val_delta, add_zero]

/-- Exact agreement at each place, before averaging, on every common test. -/
theorem common_local_agreement {B : MinimalV746865Seven} {H : OaiColdPrice A} {i : ℚ →+* A}
    (T : CommonPlacedCarrier B) (v : OaiFinPlace ℚ) (p : Samples H i 1) :
    oaiLoss (t := 1) one_pos v T.data p = CommonPlacedCarrier.geoLoss v T := by
  let c := i ((2 : ℚ)^T.power)
  have hc : c ≠ 0 := (map_ne_zero i).mpr (by positivity)
  have he : i ∘ T.data.coeff = fun z => if z = T.mark then c else 0 := by
    funext z
    rw [Function.comp_apply, T.entries]
    by_cases h : z = T.mark <;> simp [h,c]
  have h0 : coldRead H i T.data = 0 := by
    rw [coldRead, OaiFlexPrice.real, he, val_marked, trivAV, AbsoluteValue.trivial_apply hc]
    simp [logBot]
  have h1 : (p v).price.real T.data.layout (i ∘ T.data.coeff) = Real.log (finAbv v ((2 : ℚ)^T.power)) := by
    rw [OaiFlexPrice.real, he, val_marked, logBot, ite_eq_right ((p v).av.pos hc).ne',
      show (p v).av c = _ from (p v).av_map _, Real.rpow_one]
    rfl
  rw [oaiLoss_apply, h0, h1, zero_sub, weighted_dyadic_log, CommonPlacedCarrier.geoLoss_eq]

/-- Both constructors literally target this same type. The sample domain can
be the thermal product sample space, also for the geometric constructor. -/
abbrev CommonScalar (B : MinimalV746865Seven) (Ω : Type*) :=
  ScalarPriceSystem (Truncated (CommonPlacedCarrier B) (OaiFinPlace ℚ)) Ω

/-- Shared comparison, including the exact full readout, not just an upper bound. -/
def CommonReadout {B : MinimalV746865Seven} {Ω : Type*} (D : CommonScalar B Ω) : Prop :=
  D.combine = truncTensor CommonPlacedCarrier.tensor ∧
    D.logBudget = (fun x => arch x.1.data.coeff) ∧
    ∀ T (s : Finset (OaiFinPlace ℚ)), D.loss (T,s) = ∑ v ∈ s, CommonPlacedCarrier.geoLoss v T

theorem common_arch_sub {B : MinimalV746865Seven} (T U : CommonPlacedCarrier B) :
    arch (T.tensor U).data.coeff ≤ arch T.data.coeff + arch U.data.coeff :=
  (arch_tmul T.data.nonzero U.data.nonzero).le

/-- Constructor B. The bound uses `GlobalArakelovGaussianSpace.productFormula`
through the promoted `ArakelovPacket.restrictedCost_le`. -/
def common_of_arakelov (B : MinimalV746865Seven) {Ω : Type*} (seed : Ω) : CommonScalar B Ω :=
  scalarSystemOfLoss CommonPlacedCarrier.tensor (fun T => arch T.data.coeff)
    (fun v T => BddFun.const (CommonPlacedCarrier.geoLoss v T)) (FinAddMean.evaluation seed)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun v T U _ => CommonPlacedCarrier.geoLoss_add v T U)
    common_arch_sub (fun T s => by simpa using CommonPlacedCarrier.geoLoss_bound T s)

theorem common_of_arakelov_readout (B : MinimalV746865Seven) {Ω : Type*} (seed : Ω) :
    CommonReadout (common_of_arakelov B seed) := by
  refine ⟨rfl, rfl, fun T s => ?_⟩
  change 0 - (FinAddMean.evaluation seed).toLinearMap (-truncLoss _ (T,s)) = _
  simp [truncLoss]

/-- Constructor A. This is the same simultaneous mean as in the all-array
construction, restricted along the genuine marked array Kronecker operation. -/
theorem common_of_pf (B : MinimalV746865Seven) {H : OaiColdPrice A} {i : ℚ →+* A}
    (pf : OaiProductFormulaAt H i) : ∃ D : CommonScalar B (Samples H i 1), CommonReadout D := by
  obtain ⟨m,hm⟩ := exists_oaiMean pf (t := 1) one_pos
  let q (v : OaiFinPlace ℚ) (T : CommonPlacedCarrier B) := oaiLoss (H := H) (i := i) (t := 1) one_pos v T.data
  have hq (v) (T) : q v T = BddFun.const (CommonPlacedCarrier.geoLoss v T) :=
    DFunLike.ext _ _ fun p => common_local_agreement T v p
  have hc (v) (T) : m.toLinearMap (q v T) = CommonPlacedCarrier.geoLoss v T := by rw [hq]; exact m.const _
  let D := scalarSystemOfLoss CommonPlacedCarrier.tensor (fun T => arch T.data.coeff) q m
    (fun v T p => by rw [hq]; exact ENNReal.toReal_nonneg)
    (fun v T U p => by simp only [hq, BddFun.const_apply, CommonPlacedCarrier.geoLoss_add])
    common_arch_sub (fun T s => by
      have he (r : ℝ) : m.toLinearMap (BddFun.const r) = r := m.const r
      simpa only [q, oaiLoss, FinAddMean.instFun, map_smul, map_sub, he, smul_eq_mul, one_mul] using hm T.data s)
  refine ⟨D,rfl,rfl,fun T s => ?_⟩
  change 0 - m.toLinearMap (-truncLoss q (T,s)) = _
  simp only [truncLoss, map_neg, zero_sub, neg_neg, map_sum, hc]

/-- Global entry to the same common type, with the very same cold price as
for the simultaneous all-array product formula. -/
theorem common_of_oaiColdPrice [CharZero A] [Algebra.IsAlgebraic ℚ A] (h : OaiColdPriceExistsPF A) :
    ∃ H : OaiColdPrice A, ∀ (B : MinimalV746865Seven) (i : ℚ →+* A),
      ∃ D : CommonScalar B (Samples H i 1), CommonReadout D := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H,fun B i => common_of_pf B (hH i)⟩

/-- A positive readout, attained on both sides without artificial prices or
slack. The full product inequality is sharp already on the two-site test. -/
theorem common_test_nontrivial {B : MinimalV746865Seven} {Ω : Type*} {D : CommonScalar B Ω}
    (h : CommonReadout D) :
    let x := (CommonPlacedCarrier.test B, {rationalPrime.symm twoPrime})
    0 < D.loss x ∧ D.loss x = Real.log 2 ∧ D.loss x = D.logBudget x := by
  dsimp only
  rw [h.2.2, Finset.sum_singleton, CommonPlacedCarrier.geoLoss_eq, Equiv.apply_symm_apply,
    ite_eq_left (rfl : twoPrime = twoPrime), h.2.1]
  simp only [CommonPlacedCarrier.arch_readout]
  rw [show (CommonPlacedCarrier.test B).power = 1 from rfl, Nat.cast_one]
  simp [Real.log_pos one_lt_two]

/-- The two constructions on the very same sample type, with agreement of
combined test, log budget and full loss for every truncation. -/
theorem common_both (B : MinimalV746865Seven) {H : OaiColdPrice A} {i : ℚ →+* A}
    (pf : OaiProductFormulaAt H i) :
    ∃ (seed : Samples H i 1) (D : CommonScalar B (Samples H i 1)),
      CommonReadout D ∧ CommonReadout (common_of_arakelov B seed) ∧
        D.combine = (common_of_arakelov B seed).combine ∧
        D.logBudget = (common_of_arakelov B seed).logBudget ∧
        ∀ x, D.loss x = (common_of_arakelov B seed).loss x := by
  let T := IntegralTensor.unit ℚ
  have hne (v : OaiFinPlace ℚ) : Nonempty (OaiSample H i 1 v) := by
    obtain ⟨p,_⟩ := pf T.layout T.nonzero T.integral {v} (t := 1) one_pos
    exact ⟨p ⟨v, Finset.mem_singleton_self v⟩⟩
  let seed : Samples H i 1 := fun v => (hne v).some
  obtain ⟨D,hD⟩ := common_of_pf B pf
  have hE := common_of_arakelov_readout B seed
  exact ⟨seed,D,hD,hE,hD.1.trans hE.1.symm,hD.2.1.trans hE.2.1.symm,
    fun x => (hD.2.2 x.1 x.2).trans (hE.2.2 x.1 x.2).symm⟩

end
end Shtukas.Stage2
