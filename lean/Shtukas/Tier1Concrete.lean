module

public import Shtukas.Tier1
public import Shtukas.Tier1Indicator

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fixed arithmetic specialization

Here `SC E` has no auxiliary functional parameters. The gamma form is written
as the digamma delay integral, and finite contacts by prime ideals, residue
powers and the lower ramification filtration. These formulas are intended on
finite steps only. `Rules` and `FullCarry` are additional hypotheses, not
constructions of the local identities, zero bounds or explicit formula.

Two gamma identities are proved here from the fixed form itself and are
therefore not fields of `Rules`: the common carry (`gammaE_carry`) and the
single marked interval (`gammaE_single_interval`).
-/

noncomputable section

namespace Shtukas.Tier1.Concrete

open NumberField MeasureTheory Set Finset Filter Stage3i Classical

/-- Upper-endpoint product in log frequency. -/
def pair (u v : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t, u (t - x) * v t * Real.exp (-t)

/-- Gamma term from the identity and conjugation correlations. -/
def gammaDelay (f c : ℝ → ℝ) : ℝ :=
  (-(Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) * f 0 +
    ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * f 0 - f x) / (1 - Real.exp (-x)) -
      c x / (1 + Real.exp (-x))) / 2

def rationalGamma (u : ℝ → ℝ) := gammaDelay (pair u u) (pair u u)

variable (E : Type) [Field E] [NumberField E]

abbrev G := E ≃ₐ[ℚ] E
abbrev Profile := ↥(Adm (G E))

def deltaE : ℝ := Real.log |(NumberField.discr E : ℝ)| / absDeg E

/-- Average conjugation over complex embeddings. -/
def gammaE (u : Profile E) : ℝ :=
  gammaDelay (fun x => ∑ g, pair (u.1 g) (u.1 g) x) fun x =>
    (∑' ι : E →ₐ[ℚ] ℂ, ∑ σ : G E,
      if ∀ z, ι (σ z) = starRingEnd ℂ (ι z) then ∑ g, pair (u.1 g) (u.1 (σ * g)) x
      else 0) / absDeg E

/-- For a nonidentity inertia element this is the lower ramification number,
measured in powers of the prime ideal. For elements outside inertia it is zero. -/
def lowerNumber (Q : Ideal (𝓞 E)) (σ : G E) : ℝ :=
  if σ = 1 then 0 else
    ∑' n : ℕ, if ∀ z : 𝓞 E, σ • z - z ∈ Q ^ (n + 1) then (1 : ℝ) else 0

/-- Unequal levels count Frobenius cosets; equal levels count two orientations. -/
def placeContact (u : Profile E) (p : ℕ) (Q : Ideal (𝓞 E)) : ℝ :=
  Real.log p / (Nat.card ↥(Q.inertia (G E)) : ℝ) *
    ∑ σ : G E, ∑ g : G E,
      (lowerNumber E Q σ / 2 * pair (u.1 g) (u.1 (σ * g)) 0 +
        ∑' j : ℕ, if ∀ z : 𝓞 E, σ • z - z ^ (p ^ (j+1)) ∈ Q then
          pair (u.1 g) (u.1 (σ * g)) (((j : ℝ) + 1) * Real.log p) else 0)

/-- In a Galois field the local weights above p are uniform. -/
def finiteE (u : Profile E) : ℝ :=
  ∑' p : ℕ, if p.Prime then
    let V := {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q}
    (∑' Q : V, placeContact E u p Q.val) / Nat.card V
  else 0

/-- Unit-level integral scalar subfamily of the comparison, with fixed energy. -/
def SC : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (m Z : ℕ) (c : Fin Z → ℝ)
      (d : I → Fin Z → Adm (E ≃ₐ[ℚ] E)) (rows : I → ℕ → ℚ) (out : Fin m → Adm (E ≃ₐ[ℚ] E)),
      Nonempty I → 0 < m →
      (∀ a, ∃ k : ℕ, 1 ≤ k ∧ c a = (1 / 2 : ℝ) ^ k) → ∑ a, c a = 1 →
      (∀ i a, IsStep (d i a).1) →
      (∀ i a g t, (d i a).1 g t = 0 ∨ (d i a).1 g t = 1) →
      (∀ i, rows i ∈ Stage3f.through ℚ m) →
      (∀ i k, ∃ z : ℤ, rows i k = z) →
      (∀ h, IsStep (out h).1) →
      (∀ g t, ∃ (row : I → ℕ → ℚ) (lead : I → ℕ),
        Stage3f.ScalarSlot rows (fun i => slotOrder d i g t) row lead ∧
        Stage3f.UnitLevels rows row (fun i => slotOrder d i g t) ∧
        (∀ i, 0 < slotOrder d i g t → row i (lead i) ^ 2 = 1) ∧
        (∀ i, lead i < m) ∧
        ∀ h : Fin m, (out h).1 g t =
          (Stage3f.blockOrder (fun i => slotOrder d i g t) lead h : ℝ)) →
      Stage3f.ScalarComparison (absDeg E) (fun v => width v) (fun v => mass v)
        (fun v => finiteE E v) (fun i => ∑ a, d i a) out
        (fun i => ∑ a, (gammaE E (d i a) + deltaE E / 2 * sqForm (d i a) (d i a) +
          width (d i a) * mass (d i a) / absDeg E - finiteE E (d i a)) / c a)
        (∑ i, if 0 < mass (∑ a, d i a) then
          mass (∑ a, d i a) * Real.log (Real.sqrt (Fintype.card I) * rowNorm m (rows i)) else 0)

section LocalIdentities

/-! ### Gamma identities that follow from the fixed form -/

variable [IsGalois ℚ E]

/-- Conjugation on a normal embedded number field. -/
private theorem conj_exists (ι : E →ₐ[ℚ] ℂ) :
    ∃ a : G E, ∀ z, ι (a z) = starRingEnd ℂ (ι z) := by
  let _ : Algebra E ℂ := ι.toAlgebra
  let _ : IsScalarTower ℚ E ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q =>
    (ι.commutes q).symm)
  let χ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨χ.restrictNormal E, χ.restrictNormal_commutes E⟩

open scoped Classical in
private theorem sum_conj_const (ι : E →ₐ[ℚ] ℂ) (x : ℝ) :
    (∑ a : G E, if ∀ z, ι (a z) = starRingEnd ℂ (ι z) then x else 0) = x := by
  classical
  obtain ⟨c,hc⟩ := conj_exists E ι
  rw [Finset.sum_eq_single c]
  · simp [hc]
  · intro a _ ha
    refine ite_eq_right fun h => ha ?_
    ext z
    exact ι.toRingHom.injective ((h z).trans (hc z).symm)
  · simp

private theorem embed_card : (Fintype.card (E →ₐ[ℚ] ℂ) : ℝ) = absDeg E := by
  have h := IsGalois.card_aut_eq_finrank ℚ E
  rw [Nat.card_eq_fintype_card] at h
  unfold absDeg
  exact_mod_cast (AlgHom.card ℚ E ℂ).trans h.symm

/-- The fixed gamma on a common carry equals the rational gamma times the absolute degree. -/
theorem gammaE_carry (A β X : ℝ) (hf : IsAdm (carryProf (G := G E) A β X)) :
    gammaE E ⟨_, hf⟩ = absDeg E * rationalGamma (carryQ A β X) := by
  classical
  let p := pair (carryQ A β X) (carryQ A β X)
  have hp (x : ℝ) : (∑ _ : G E, p x) = absDeg E * p x := by
    simp [absDeg]
  have hc (x : ℝ) :
      (∑' ι : E →ₐ[ℚ] ℂ, ∑ a : G E,
        if ∀ z, ι (a z) = starRingEnd ℂ (ι z) then ∑ _ : G E, p x else 0) / absDeg E =
        absDeg E * p x := by
    rw [tsum_fintype]
    simp only [hp, sum_conj_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, embed_card]
    have hz : absDeg E ≠ 0 := by
      unfold absDeg
      exact_mod_cast (Fintype.card_pos (α := G E)).ne'
    exact mul_div_cancel_left₀ _ hz
  unfold gammaE rationalGamma
  change gammaDelay (fun x => ∑ _ : G E, p x) (fun x =>
    (∑' ι : E →ₐ[ℚ] ℂ, ∑ a : G E,
      if ∀ z, ι (a z) = starRingEnd ℂ (ι z) then ∑ _ : G E, p x else 0) / absDeg E) =
    absDeg E * gammaDelay p p
  rw [funext hp, funext hc]
  unfold gammaDelay
  have he : ∀ x : ℝ,
      (Real.exp (-x) * (absDeg E * p 0) - absDeg E * p x) / (1 - Real.exp (-x)) -
        absDeg E * p x / (1 + Real.exp (-x)) =
      absDeg E * ((Real.exp (-x) * p 0 - p x) / (1 - Real.exp (-x)) -
        p x / (1 + Real.exp (-x))) := by
    intro x
    simp only [div_eq_mul_inv]
    ring
  simp_rw [he, integral_const_mul]
  ring

/-- `arch_carry` follows from the fixed `infinite_eq`; no other field is used. -/
theorem arch_carry_from_infinite_eq
    (arch : Adm (G E) →ₗ[ℝ] Adm (G E) →ₗ[ℝ] ℝ)
    (h : ∀ u : Profile E, IsStep u.1 → arch u u = gammaE E u)
    (A β X : ℝ) (ha : 0 < A) (hb : 0 < β)
    (hf : IsAdm (carryProf (G := G E) A β X)) :
    arch ⟨_, hf⟩ ⟨_, hf⟩ = absDeg E * rationalGamma (carryQ A β X) := by
  rw [h _ (carryProf_step ha hb X)]
  exact gammaE_carry E A β X hf

private theorem pair_ico (a b x : ℝ) (hx : 0 ≤ x) :
    pair (ico a (a+b)) (ico a (a+b)) x =
      if x ≤ b then Real.exp (-(a+x)) - Real.exp (-(a+b)) else 0 := by
  classical
  have hh (t : ℝ) : (t - x ∈ Ico a (a+b) ∧ t ∈ Ico a (a+b)) ↔ t ∈ Ico (a+x) (a+b) := by
    simp only [Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, _, h4⟩
      exact ⟨by linarith, h4⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, h2⟩
  have key : (fun t => ico a (a+b) (t-x) * ico a (a+b) t * Real.exp (-t)) =
      (Ico (a+x) (a+b)).indicator (fun t => Real.exp (-t)) := by
    funext t
    simp only [ico, indicator_apply]
    by_cases h1 : t - x ∈ Ico a (a+b) <;>
      by_cases h2 : t ∈ Ico a (a+b) <;> simp [h1, h2, ← hh t]
  rw [pair, key, integral_indicator measurableSet_Ico]
  by_cases h : x ≤ b
  · rw [ite_eq_left h, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a+x ≤ a+b)]
    have dh (y : ℝ) : HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-y)) y := by
      convert ((hasDerivAt_id y).neg.exp.neg) using 1 <;> first | rfl | simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => dh y)
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
    ring
  · have hem : Ico (a+x) (a+b) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h (by have := ht.1; have := ht.2; linarith)
    simp [h, hem]

omit [IsGalois ℚ E] in
private theorem conj_ne_one [IsTotallyComplex E] (ι : E →ₐ[ℚ] ℂ) {σ : G E}
    (h : ∀ z, ι (σ z) = starRingEnd ℂ (ι z)) : σ ≠ 1 := by
  intro hs
  subst σ
  let v := InfinitePlace.mk ι.toRingHom
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v))
    (InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun z => (h z).symm)))

omit [IsGalois ℚ E] in
/-- On a single label every conjugation correlation vanishes. -/
private theorem gammaE_ico [IsTotallyComplex E] (g : G E) (a b : ℝ) :
    gammaE E ⟨intervalProf g a b, intervalProf_mem g a b⟩ =
      gammaDelay (pair (ico a (a+b)) (ico a (a+b))) (fun _ => 0) := by
  classical
  unfold gammaE
  congr 1
  · funext x
    rw [Finset.sum_eq_single g]
    · have he : intervalProf g a b g = ico a (a+b) := by
        funext t
        simp [intervalProf,ico]
      change pair (intervalProf g a b g) (intervalProf g a b g) x = _
      rw [he]
    · intro i _ hi
      simp [intervalProf,hi,pair]
    · simp
  · funext x
    have h (ι : E →ₐ[ℚ] ℂ) (σ : G E) :
        (if ∀ z, ι (σ z) = starRingEnd ℂ (ι z) then
          ∑ i : G E, pair (intervalProf g a b i) (intervalProf g a b (σ*i)) x else 0) = 0 := by
      split_ifs with hh <;> try rfl
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = g
      · subst i
        have he : σ*g ≠ g := fun he => conj_ne_one E ι hh (mul_right_cancel (he.trans (one_mul g).symm))
        simp [intervalProf,he,pair]
      · simp [intervalProf,hi,pair]
    change (∑' ι : E →ₐ[ℚ] ℂ, ∑ σ : G E, _) / absDeg E = 0
    simp only [h, Finset.sum_const_zero, tsum_zero, zero_div]

private theorem delay_tail (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) / (1 - Real.exp (-x))) (Ioi b) ∧
      ∫ x in Ioi b, Real.exp (-x) / (1 - Real.exp (-x)) = -Real.log (1 - Real.exp (-b)) := by
  let f := fun x : ℝ => Real.log (1 - Real.exp (-x))
  have hpos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)]
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (Real.exp (-x) / (1 - Real.exp (-x))) x := by
    have h0 := (hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)
    simpa using h0.log (hpos hx).ne'
  have ht : Tendsto f atTop (nhds 0) := by
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))
    have he1 : Tendsto (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub he (a := (1 : ℝ))
    simpa [f, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp he1
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg (a := b) (l := 0)
    (hd b hb).continuousAt.continuousWithinAt (fun x hx => hd x (hb.trans hx))
    (fun x hx => div_nonneg (Real.exp_pos _).le (hpos (hb.trans hx)).le) ht
  simp only [zero_sub, f] at hh
  refine ⟨?_,hh⟩
  by_contra h
  rw [integral_undef h] at hh
  have hh' := Real.log_neg (hpos hb) (by linarith [Real.exp_pos (-b)] : 1 - Real.exp (-b) < 1)
  linarith

omit [IsGalois ℚ E] in
/-- Exact one-label self term for every positive width; no bound 1/8 needed. -/
theorem gammaE_single_interval [IsTotallyComplex E] (g : G E) (a b : ℝ) (hb : 0 < b) :
    2 * gammaE E ⟨intervalProf g a b, intervalProf_mem g a b⟩ =
        Real.exp (-a) * (-(Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) *
          (1 - Real.exp (-b)) + b * Real.exp (-b) -
            (1 - Real.exp (-b)) * Real.log (1 - Real.exp (-b))) := by
  rw [gammaE_ico]
  let p := pair (ico a (a+b)) (ico a (a+b))
  let H := Real.exp (-a)
  let l := Real.exp (-b)
  let f := fun x : ℝ => (Real.exp (-x) * p 0 - p x) / (1 - Real.exp (-x))
  have h0 : p 0 = H * (1 - l) := by
    dsimp [p,H,l]
    rw [pair_ico a b 0 le_rfl, ite_eq_left hb.le, add_zero, neg_add, Real.exp_add]
    ring
  have hbelow : EqOn f (fun _ => H*l) (Ioc 0 b) := by
    intro x hx
    have hden : 1 - Real.exp (-x) ≠ 0 := by
      have hi := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx.1)
      linarith
    dsimp [f]
    rw [h0, show p x = H * Real.exp (-x) - H*l by
      dsimp [p,H,l]
      rw [pair_ico a b x hx.1.le, ite_eq_left hx.2, neg_add, Real.exp_add, neg_add, Real.exp_add]]
    exact (div_eq_iff hden).mpr (by ring)
  have habove : EqOn f (fun x => (H*(1-l)) * (Real.exp (-x)/(1-Real.exp (-x)))) (Ioi b) := by
    intro x hx
    dsimp [f]
    rw [h0, show p x = 0 by exact (pair_ico a b x (hb.trans hx).le).trans (ite_eq_right hx.not_ge)]
    simp only [sub_zero, mul_div_assoc, mul_comm (Real.exp (-x))]
  obtain ⟨ht,htv⟩ := delay_tail b hb
  have hi1 : IntegrableOn f (Ioc 0 b) :=
    (integrableOn_congr_fun hbelow measurableSet_Ioc).mpr integrableOn_const
  have hi2 : IntegrableOn f (Ioi b) :=
    (integrableOn_congr_fun habove measurableSet_Ioi).mpr (ht.const_mul _)
  have hi : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hb.le, integrableOn_union]
    exact ⟨hi1,hi2⟩
  have hf : ∫ x in Ioi (0 : ℝ), f x = b * (H*l) - H*(1-l) * Real.log (1-l) := by
    rw [← intervalIntegral.integral_interval_add_Ioi hi hi2, intervalIntegral.integral_of_le hb.le,
      setIntegral_congr_fun measurableSet_Ioc hbelow, setIntegral_congr_fun measurableSet_Ioi habove,
      setIntegral_const, integral_const_mul, htv, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ b - 0), smul_eq_mul]
    dsimp [l]
    ring
  unfold gammaDelay
  change 2 * ((-(Real.eulerMascheroniConstant + Real.log (2*Real.pi)) * p 0 +
    ∫ x in Ioi (0 : ℝ), f x - 0 / (1+Real.exp (-x))) / 2) = _
  simp only [zero_div, sub_zero]
  rw [h0, hf]
  dsimp [H,l]
  ring

omit [IsGalois ℚ E] in
/-- `arch_interval` follows from `infinite_eq` and the total complexity field. -/
theorem arch_interval_from_infinite_eq [IsTotallyComplex E]
    (arch : Adm (G E) →ₗ[ℝ] Adm (G E) →ₗ[ℝ] ℝ)
    (h : ∀ u : Profile E, IsStep u.1 → arch u u = gammaE E u)
    (g : G E) (a b : ℝ) (hb : 0 < b) :
    2 * arch ⟨intervalProf g a b, intervalProf_mem g a b⟩
        ⟨intervalProf g a b, intervalProf_mem g a b⟩ =
        Real.exp (-a) * (-(Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) *
          (1 - Real.exp (-b)) + b * Real.exp (-b) -
            (1 - Real.exp (-b)) * Real.log (1 - Real.exp (-b))) := by
  rw [h _ (intervalProf_step g a b)]
  exact gammaE_single_interval E g a b hb

end LocalIdentities

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [IsGalois ℚ E]
  [Algebra L E] [IsScalarTower ℚ L E]

/-- Local input separated from the comparison. The extensions are required
to realize the fixed quadratic forms on every step. The gamma identities for a
marked interval and for the common carry are not fields: they follow from
`infinite_eq` (`arch_interval_from_infinite_eq`, `arch_carry_from_infinite_eq`). -/
structure Rules (K : ℕ) where
  totally_imaginary : NumberField.IsTotallyComplex E
  arch : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ
  contact : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ
  arch_symm : ∀ u v, arch u v = arch v u
  contact_symm : ∀ u v, contact u v = contact v u
  infinite_eq : ∀ u : Profile E, IsStep u.1 → arch u u = gammaE E u
  finite_eq : ∀ u : Profile E, IsStep u.1 → contact u u = finiteE E u
  /-- Frobenius contacts of a lifted nonnegative profile (`C(q) ≥ s 𝒫(F)`). -/
  contact_frobenius : ∀ (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) (hf : IsAdm (liftProf (resHom L E) f)),
      IsAdm f → IsStep f → (∀ σ t, 0 ≤ f σ t) →
      (relDeg L E : ℝ) * primePowerCorr (fun p c => Stage3g.frobeniusWeight L c p) K
          (fun σ t => Real.exp (-(t / 2)) * f σ t) ≤
        contact ⟨liftProf (resHom L E) f, hf⟩ ⟨liftProf (resHom L E) f, hf⟩
  /-- Cross bound by the pair kernels `1/(2|x-y|)` on one label and `1/(2(x+y))` across labels.
  An inequality with slack, not an identity: polarizing the fixed gamma form gives these
  kernels with coefficient `1/4`, the sum kernel only between conjugate labels. -/
  arch_cross : ∀ u v : Adm (E ≃ₐ[ℚ] E), IsStep u.1 → IsStep v.1 →
      (∀ g t, 0 ≤ u.1 g t) → (∀ g t, 0 ≤ v.1 g t) →
      (∀ g t, u.1 g t * v.1 g t = 0) →
      ENNReal.ofReal |arch u v| ≤ ∑ g, ∑ g', ∫⁻ s, ∫⁻ t,
        ENNReal.ofReal (u.1 g s * v.1 g' t * archKernel (g = g') s t)
  /-- Local contact rule on a common carry, grouped by rational primes. -/
  contact_carry : ∀ A β X : ℝ, 0 < A → 0 < β → ∀ hD : IsAdm (carryProf (G := E ≃ₐ[ℚ] E) A β X),
      ∃ (Pl : Type) (primes : Finset ℕ) (places : ℕ → Finset Pl) (n δv : Pl → ℝ)
        (localCost : ℕ → Pl → ℝ),
        (∀ p ∈ primes, ∑ v ∈ places p, n v = 1) ∧
        deltaE E = ∑ p ∈ primes, ∑ v ∈ places p, n v * δv v ∧
        (∀ p ∈ primes, ∀ v ∈ places p, localCost p v =
          absDeg E * primeContactQ (carryQ A β X) p +
            absDeg E * δv v * ratMass (fun t => carryQ A β X t * carryQ A β X t) / 2) ∧
        ∑ p ∈ primes, primeContactQ (carryQ A β X) p = ratContact (carryQ A β X) ∧
        contact ⟨_, hD⟩ ⟨_, hD⟩ = ∑ p ∈ primes, ∑ v ∈ places p, n v * localCost p v

variable {E L}

/-- Use only the fixed comparison and classical local rules. -/
def comparison {K : ℕ} (R : Rules E L K) (h : SC E) :
    ScalarFilteredJetComparison L E K rationalGamma where
  totally_imaginary := R.totally_imaginary
  arch := R.arch
  contact := R.contact
  delta := deltaE E
  arch_symm := R.arch_symm
  contact_symm := R.contact_symm
  compare := by
    intro I _ _ m Z c d rows out hi hm hc hs hd hb ht hz ho hp
    have hfix := h I m Z c d rows out hi hm hc hs hd hb ht hz ho hp
    have hl (i : I) (a : Fin Z) := R.infinite_eq (d i a) (hd i a)
    have hf (i : I) (a : Fin Z) := R.finite_eq (d i a) (hd i a)
    have hout (j) := R.finite_eq (out j) (ho j)
    have hpk (i : I) := R.finite_eq (∑ a, d i a) (by
      rw [Submodule.coe_sum]
      exact IsStep.sum _ fun a _ => hd i a)
    simp only [Stage3f.ScalarComparison, hl, hf, hout, hpk]
    exact hfix
  contact_frobenius := R.contact_frobenius
  arch_interval := fun g t₀ β hβ _ =>
    haveI := R.totally_imaginary
    arch_interval_from_infinite_eq E R.arch R.infinite_eq g t₀ β hβ
  arch_cross := R.arch_cross
  arch_carry := fun A β X hA hβ hD =>
    arch_carry_from_infinite_eq E R.arch R.infinite_eq A β X hA hβ hD
  contact_carry := R.contact_carry

/-- The explicit formula with the genuine involution and complete multiplicities. -/
def FullCarry : Prop :=
  ∀ A β : ℝ, 0 < A → 0 < β → β ≤ 1 / 8 →
    ∃ (r : ℕ → Finset ℕ) (z w : ℕ → ℕ → ℂ) (C : ℝ),
      (∀ k : ℕ, Stage3e.Sample (Stage3e.slopeU A β) (Stage3e.slopeV A β) (C * (k + 1)) k (r k)
        (z k)) ∧
      (∀ k : ℕ, Stage3e.Sample (Stage3e.slopeU A β) (Stage3e.slopeV A β) (C * (k + 1)) k (r k)
        (w k)) ∧
      (∀ k, ∀ i ∈ r k, w k i = 1 - starRingEnd ℂ (z k i)) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 →
        Nat.card {u : ℕ × ℕ // u.2 ∈ r u.1 ∧ z u.1 u.2 = ρ} = analyticOrderNatAt riemannZeta ρ) ∧
      ∀ᶠ X in atTop, ratEnergy rationalGamma (carryQ A β X) =
        (∑' k, Stage3e.bucket (Stage3e.slopeU A β) (Stage3e.slopeV A β) X (r k) (z k)
          (w k)).re / 2

theorem FullCarry.input (h : FullCarry) : CarryZeroInput rationalGamma := by
  intro A β ha hb hb'
  obtain ⟨r,z,w,C,hz,hw,he,-,hf⟩ := h A β ha hb hb'
  exact ⟨r,z,w,C,hz,hw,fun k i hi => by rw [he k i hi]; simp, hf⟩

/-- In this version the comparison has no free forms. -/
def FixedAll : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (_ : Algebra M F) (_ : IsScalarTower ℚ M F) (K : ℕ), SC F ∧ Nonempty (Rules F M K)

theorem FixedAll.toComparisonAll (h : FixedAll) (hc : FullCarry) : ComparisonAll := by
  intro M _ _ _
  obtain ⟨F, _, _, _, _, _, K, hs, ⟨R⟩⟩ := h M
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    K, rationalGamma, ⟨comparison R hs⟩, hc.input⟩

/-- The indicator consequence now stated for the specific arithmetic forms. -/
theorem indicator_nonneg {K : ℕ} (R : Rules E L K) (h : SC E) (d : Profile E)
    (hs : IsStep d.1) (hd : ∀ g t, d.1 g t = 0 ∨ d.1 g t = 1) :
    0 ≤ gammaE E d + deltaE E / 2 * sqForm d d + width d * mass d / absDeg E - finiteE E d := by
  have hx := (comparison R h).indicator_nonneg d hs hd
  rw [ScalarFilteredJetComparison.energy_diag] at hx
  rw [← R.infinite_eq d hs, ← R.finite_eq d hs]
  exact hx

theorem riemannHypothesis {K : ℕ} (R : Rules E ℚ K) (h : SC E) (hc : FullCarry) :
    RiemannHypothesis :=
  riemannHypothesis_of_comparison (comparison R h) hc.input

theorem regularizedArtin (h : FixedAll) (hc : FullCarry) (a : Stage3h.ClassicalArtinMeromorphy)
    (r : Stage3g.ArtinInductionToRat) :
    Stage3g.RegularizedArtinGRH ∧ Stage3g.RegularizedArtinHolomorphy :=
  ⟨regularizedArtinGRH_of_comparison (h.toComparisonAll hc) a r,
   regularizedArtinHolomorphy_of_comparison (h.toComparisonAll hc) a r⟩

end Shtukas.Tier1.Concrete
