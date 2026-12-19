module

public import Shtukas.FrontBGroupPosDef
public import Shtukas.FrontBGammaOrders

@[expose] public section

/-!
# Front B — Brauer order data, meromorphic GRH and holomorphy core

Provenance: `meromorphicArtinGRH` ↔ raw `w942415` (`P/M29129.lean:197`), `artinHolomorphyCore` ↔ raw `w991658` (`P/M29129.lean:87`), `entire_of_signedOrder_nonneg` is a de-obfuscated transcription of raw `w725925` (`P/M30959.lean:15`). `Xi_nonzero` is the Hecke/Dedekind-GRH seam.
Several proofs are de-obfuscated transcriptions of the Alpöge archive proofs cited above.
-/

/-! The analytic input interface is the family of entire completed Hecke factors, with
zero-free complement of the critical line. The Euler products, Hecke continuation, and
the deduction of that interface from Dedekind GRH are not assumed as global axioms. -/

open scoped Classical BigOperators

namespace Shtukas.FrontB

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

/-- The one-dimensional character induced from a subgroup, with the usual normalization. -/
noncomputable def inducedCharacter (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0

/-- Pole-removal exponent of the Hecke L-function. -/
noncomputable def trivialIndicator {H : Subgroup G} (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

theorem groupAverage_inducedCharacter (H : Subgroup G) (ψ : H →* ℂˣ) :
    groupAverage (inducedCharacter H ψ) = (trivialIndicator ψ : ℂ) := by
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have inner (x : G) : (∑ g : G, if h : x⁻¹ * g * x ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0) =
      ∑ y : H, (ψ y : ℂ) := by
    let conj : G ≃ G := ⟨fun g => x⁻¹ * g * x, fun g => x * g * x⁻¹,
      fun g => by simp [mul_assoc], fun g => by simp [mul_assoc]⟩
    have perm := Equiv.sum_comp conj (fun y => if h : y ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0)
    simp only [conj, Equiv.coe_fn_mk] at perm
    rw [perm, ← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ H)]
    have zero : ∑ y : {y // ¬ y ∈ H}, (if h : (y : G) ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => dite_eq_right y.2
    rw [zero, add_zero]
    exact Finset.sum_congr rfl fun y _ => dite_eq_left y.2
  have hsum : ∑ y : H, (ψ y : ℂ) = if ψ = 1 then (Nat.card H : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, Nat.card_eq_fintype_card]
    · have ht' : (Units.coeHom ℂ).comp ψ ≠ 1 := by
        intro heq
        apply ht
        ext a
        simpa using congrArg (fun f => f a) heq
      simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp ψ) ht'
  unfold groupAverage inducedCharacter trivialIndicator
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, ← Nat.card_eq_fintype_card]
  split_ifs
  · rw [mul_comm (Nat.card G : ℂ), ← mul_assoc ((Nat.card H : ℂ))⁻¹, inv_mul_cancel₀ hH,
      one_mul, inv_mul_cancel₀ hG, Nat.cast_one]
  · simp

/-- A Brauer decomposition with the analytic properties available after the Hecke/GRH step. -/
structure BrauerOrderData (G ι : Type*) [Group G] [Fintype G] where
  H : ι → Subgroup G
  ψ : ∀ i, H i →* ℂˣ
  n : ι → ℤ
  conjugation : G
  involution : conjugation * conjugation = 1
  a : ι → ℕ
  b : ι → ℕ
  plus_eigenspace : ∀ i, (a i : ℂ) =
    (inducedCharacter (H i) (ψ i) 1 + inducedCharacter (H i) (ψ i) conjugation) / 2
  minus_eigenspace : ∀ i, (b i : ℂ) =
    (inducedCharacter (H i) (ψ i) 1 - inducedCharacter (H i) (ψ i) conjugation) / 2
  F : ι → ℂ → ℂ
  Xi : ι → ℂ → ℂ
  entire_F : ∀ i, Differentiable ℂ (F i)
  entire_Xi : ∀ i, Differentiable ℂ (Xi i)
  completed : ∀ i s, 0 < (s : ℂ).re → Xi i s = s ^ trivialIndicator (ψ i) *
    Complex.Gammaℝ s ^ a i * Complex.Gammaℝ (s + 1) ^ b i * F i s
  Xi_nonzero : ∀ i s, (s : ℂ).re ≠ 1 / 2 → Xi i s ≠ 0

namespace BrauerOrderData

variable (P : BrauerOrderData G ι)

noncomputable def character (g : G) : ℂ := ∑ i, (P.n i : ℂ) * inducedCharacter (P.H i) (P.ψ i) g

noncomputable def signed (k : ι → ℕ) : ℤ := ∑ i, P.n i * (k i : ℤ)

noncomputable def signedOrder (z : ℂ) : ℤ := P.signed (fun i => analyticOrderNatAt (P.F i) z)

noncomputable def signedProduct (s : ℂ) : ℂ := ∏ i, P.F i s ^ P.n i

theorem average_eq_signed_indicator :
    groupAverage P.character = (P.signed (fun i => trivialIndicator (P.ψ i)) : ℂ) := by
  unfold groupAverage character signed
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact congrArg ((P.n i : ℂ) * ·) (groupAverage_inducedCharacter (P.H i) (P.ψ i))

/-- Signed multiplicities of the two archimedean eigenspaces. -/
theorem signed_eigenspaces :
    (P.signed P.a : ℂ) = (P.character 1 + P.character P.conjugation) / 2 ∧
    (P.signed P.b : ℂ) = (P.character 1 - P.character P.conjugation) / 2 := by
  constructor
  · unfold signed character
    push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [P.plus_eigenspace]; ring
  · unfold signed character
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [P.minus_eigenspace]; ring

theorem signed_archimedean_nonneg (hpos : PositivePairing P.character) {m : ℕ}
    (hm : groupAverage P.character = (m : ℂ)) :
    (m : ℤ) ≤ P.signed P.a ∧ 0 ≤ P.signed P.b := by
  obtain ⟨hminus, hplus⟩ := involution_inequalities _ hpos _ P.involution
  obtain ⟨ha, hb⟩ := P.signed_eigenspaces
  rw [← ha, hm, Complex.sub_re, Complex.intCast_re, Complex.natCast_re] at hplus
  rw [← hb, Complex.intCast_re] at hminus
  exact ⟨by exact_mod_cast (sub_nonneg.mp hplus), by exact_mod_cast hminus⟩

/-- Exact signed order identity, valid at all off-line points (including `1` for the
*pole-removed* factors). The indicators make the cancellation at `0` explicit. -/
theorem offLine_signedOrder (z : ℂ) (hz : z.re ≠ 1 / 2) {m : ℕ}
    (hm : groupAverage P.character = (m : ℂ)) :
    P.signedOrder z =
      (if ∃ j : ℕ, z = -(2 * j : ℂ) then (1 : ℤ) else 0) * P.signed P.a +
      (if ∃ j : ℕ, z = -(2 * j + 1 : ℂ) then (1 : ℤ) else 0) * P.signed P.b -
      (if z = 0 then (1 : ℤ) else 0) * (m : ℤ) := by
  have hInd : P.signed (fun i => trivialIndicator (P.ψ i)) = (m : ℤ) := by
    have h := P.average_eq_signed_indicator.symm.trans hm
    exact_mod_cast h
  rw [← hInd]
  unfold signedOrder signed
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [order_from_completion _ _ _ _ _ (P.entire_F i) (P.entire_Xi i) (P.completed i) z (P.Xi_nonzero i z hz)]
  split_ifs <;> ring

theorem offLine_signedOrder_nonneg (hpos : PositivePairing P.character) {m : ℕ}
    (hm : groupAverage P.character = (m : ℂ)) (z : ℂ) (hz : z.re ≠ 1 / 2) :
    0 ≤ P.signedOrder z := by
  rw [P.offLine_signedOrder z hz hm]
  obtain ⟨ha, hb⟩ := P.signed_archimedean_nonneg hpos hm
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  by_cases hz0 : z = 0
  · have heven : ∃ j : ℕ, z = -(2 * j : ℂ) := ⟨0, by simp [hz0]⟩
    simp only [ite_eq_left hz0, ite_eq_left heven, one_mul]
    split_ifs <;> omega
  · simp only [ite_eq_right hz0, zero_mul, sub_zero]
    split_ifs <;> omega

private theorem orderedPow_split (x : ι → ℂ) (hx : ∀ i, x i ≠ 0) (n : ι → ℤ) :
    (∏ i, x i ^ (n i).toNat) / (∏ i, x i ^ (-n i).toNat) = ∏ i, x i ^ n i := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i), Int.toNat_sub_toNat_neg]

omit [Fintype ι] in
private theorem prod_same_base (x : ℂ) (hx : x ≠ 0) (n : ι → ℤ) (S : Finset ι) :
    ∏ i ∈ S, x ^ n i = x ^ ∑ i ∈ S, n i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hx]

private theorem prod_signed_nat_pow (x : ℂ) (hx : x ≠ 0) (k : ι → ℕ) :
    ∏ i, (x ^ k i) ^ P.n i = x ^ P.signed k := by
  rw [signed, ← prod_same_base x hx]
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_mul, mul_comm]

omit [Fintype ι] in
theorem factors_nonzero_on_right (i : ι) {s : ℂ} (hs : 0 < s.re) (hline : s.re ≠ 1 / 2) :
    P.F i s ≠ 0 := by
  intro h0
  exact P.Xi_nonzero i s hline (by rw [P.completed i s hs, h0, mul_zero])

/-- Meromorphic GRH core. No `θ` or critical-line positivity assumption is used.
The hypothesis `hpos : PositivePairing P.character` is *genuineness* of the Artin character
(discharged by `character_positivePairing` for an actual representation, as in `artinEntireCore`);
raw `w942415` uses natural-number dimension data instead.
The sign split is performed on the *completed* factors; undoing the signed gamma factors
with an entire correction cancels all the off-line gamma divisors. -/
theorem meromorphicArtinGRH (hpos : PositivePairing P.character) (m : ℕ)
    (hm : groupAverage P.character = (m : ℂ)) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ g 2 ≠ 0 ∧
      (∀ s, g s = 0 → s.re = 1 / 2) ∧
      (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s, 1 < s.re → P.signedProduct s / (s - 1) ^ m = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ P.n i) → g = 1) := by
  have hInd : P.signed (fun i => trivialIndicator (P.ψ i)) = (m : ℤ) := by
    have h := P.average_eq_signed_indicator.symm.trans hm
    exact_mod_cast h
  obtain ⟨ha, hb⟩ := P.signed_archimedean_nonneg hpos hm
  let A := (P.signed P.a).toNat
  let B := (P.signed P.b).toNat
  have hA : (A : ℤ) = P.signed P.a := Int.toNat_of_nonneg (by omega)
  have hB : (B : ℤ) = P.signed P.b := Int.toNat_of_nonneg hb
  have hAm : m ≤ A := by omega
  let pos (s : ℂ) := ∏ i, P.Xi i s ^ (P.n i).toNat
  let neg (s : ℂ) := ∏ i, P.Xi i s ^ (-P.n i).toNat
  have hd (k : ι → ℕ) : Differentiable ℂ (fun s => ∏ i, P.Xi i s ^ k i) :=
    Differentiable.fun_finsetProd (fun i _ => (P.entire_Xi i).pow (k i))
  have hnz (k : ι → ℕ) (s : ℂ) (hs : s.re ≠ 1 / 2) : ∏ i, P.Xi i s ^ k i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (P.Xi_nonzero i s hs)
  refine ⟨fun s => pos s * gammaCorrection m A B s, neg,
    (hd _).mul (differentiable_gammaCorrection m A B), hd _, hnz _ 2 (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_contra hn
    exact hnz _ s hn hs
  · intro s hs h0
    by_contra hn
    exact mul_ne_zero (hnz _ s hn) (gammaCorrection_on_right (b := B) hAm hs).2 h0
  · intro s hs
    have hsR : 0 < s.re := by linarith
    have hline : s.re ≠ 1 / 2 := by intro h; linarith
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have hG := Complex.Gammaℝ_ne_zero_of_re_pos hsR
    have hG' : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have factor : ∏ i, P.Xi i s ^ P.n i =
        s ^ m * Complex.Gammaℝ s ^ A * Complex.Gammaℝ (s + 1) ^ B * P.signedProduct s := by
      simp_rw [fun i => P.completed i s hsR, mul_zpow]
      simp only [Finset.prod_mul_distrib]
      rw [P.prod_signed_nat_pow s hs0, P.prod_signed_nat_pow _ hG, P.prod_signed_nat_pow _ hG',
        hInd, ← hA, ← hB]
      simp [signedProduct]
    have hratio : pos s / neg s = ∏ i, P.Xi i s ^ P.n i :=
      orderedPow_split _ (fun i => P.Xi_nonzero i s hline) P.n
    have hc := (gammaCorrection_on_right (b := B) hAm hsR).1
    have hfactor0 : s ^ m * Complex.Gammaℝ s ^ A * Complex.Gammaℝ (s + 1) ^ B ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hG)) (pow_ne_zero _ hG')
    change _ = (pos s * _) / (neg s * _)
    rw [show (pos s * gammaCorrection m A B s) / (neg s * (s - 1) ^ m) =
      (pos s / neg s) * gammaCorrection m A B s / (s - 1) ^ m by simp [div_eq_mul_inv]; ring,
      hratio, factor, hc, mul_right_comm, mul_inv_cancel₀ hfactor0, one_mul]
  · intro h
    funext s
    change ∏ i, P.Xi i s ^ (-P.n i).toNat = 1
    exact Finset.prod_eq_one fun i _ => by rw [show (-P.n i).toNat = 0 by have := h i; omega, pow_zero]

/-- At a fixed critical height, residues of the class log derivatives pair exactly with
the signed character. The assumed identity is the arithmetic residue lemma. -/
theorem onLine_order_pairing (γ : ℝ) (θ : G → ℂ)
    (hOrder : ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, θ g * inducedCharacter (P.H i) (P.ψ i) g) :
    (P.signedOrder (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, θ g * P.character g := by
  unfold signedOrder signed character
  push_cast
  simp_rw [hOrder, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem onLine_signedOrder_nonneg (hpos : PositivePairing P.character) (γ : ℝ) (θ : G → ℂ)
    (hθ : IsPosDef θ)
    (hOrder : ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, θ g * inducedCharacter (P.H i) (P.ψ i) g) :
    0 ≤ P.signedOrder (1 / 2 + γ * Complex.I) := by
  have h := hpos θ hθ
  rw [← P.onLine_order_pairing γ θ hOrder, Complex.intCast_re] at h
  exact_mod_cast h

private theorem entire_of_signedOrder_nonneg (hZ : ∀ z, 0 ≤ P.signedOrder z) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s, (∀ i, P.F i s ≠ 0) → f s = P.signedProduct s := by
  have han i z : AnalyticAt ℂ (P.F i) z := (P.entire_F i).analyticAt z
  have hfin i z : analyticOrderAt (P.F i) z ≠ ⊤ := by
    intro htop
    have hAll : AnalyticOnNhd ℂ (P.F i) Set.univ := fun x _ => han i x
    have h0 : Set.EqOn (P.F i) 0 Set.univ :=
      hAll.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
        (analyticOrderAt_eq_top.mp htop)
    exact P.factors_nonzero_on_right i (s := 2) (by norm_num) (by norm_num) (h0 (Set.mem_univ _))
  have hmi i z : MeromorphicAt (fun x => P.F i x ^ P.n i) z := (han i z).meromorphicAt.zpow (P.n i)
  have hgm : MeromorphicOn P.signedProduct Set.univ := fun z _ =>
    MeromorphicAt.fun_prod (fun i _ => hmi i z)
  refine ⟨toMeromorphicNFOn P.signedProduct Set.univ, ?_, ?_⟩
  · intro z
    have hNF := meromorphicNFOn_toMeromorphicNFOn P.signedProduct Set.univ (Set.mem_univ z)
    have heq : meromorphicOrderAt (toMeromorphicNFOn P.signedProduct Set.univ) z =
        meromorphicOrderAt P.signedProduct z :=
      meromorphicOrderAt_congr (hgm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))
    have hOrder i : meromorphicOrderAt (fun x => P.F i x ^ P.n i) z =
        ((P.n i * (analyticOrderNatAt (P.F i) z : ℤ) : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt (P.F i ^ P.n i) z = _
      rw [meromorphicOrderAt_zpow (han i z).meromorphicAt,
        (han i z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hfin i z)]
      simp
    have hnonneg : 0 ≤ meromorphicOrderAt P.signedProduct z := by
      unfold signedProduct
      rw [meromorphicOrderAt_fun_prod (fun i _ => hmi i z)]
      simp_rw [hOrder]
      rw [← WithTop.coe_sum]
      exact_mod_cast hZ z
    exact (hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp (heq ▸ hnonneg)).differentiableAt
  · intro s hs
    have hprod : AnalyticAt ℂ (∏ i ∈ Finset.univ, P.F i ^ P.n i) s :=
      Finset.analyticAt_prod _ (fun i _ => (han i s).zpow (hs i))
    have hg : AnalyticAt ℂ P.signedProduct s := by
      convert hprod using 1
      ext x
      simp [signedProduct, Finset.prod_apply]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hgm (Set.mem_univ s), toMeromorphicNFAt_eq_self.mpr hg.meromorphicNFAt]

/-- Global cancellation of nonnegative orders, followed by value agreement on `Re > 1`. -/
theorem artinHolomorphyCore (hpos : PositivePairing P.character) (m : ℕ)
    (hm : groupAverage P.character = (m : ℂ)) (θ : ℝ → G → ℂ) (hθ : ∀ γ, IsPosDef (θ γ))
    (hOrder : ∀ γ : ℝ, ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, θ γ g * inducedCharacter (P.H i) (P.ψ i) g) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s, 1 < s.re → P.signedProduct s / (s - 1) ^ m = f s / (s - 1) ^ m) := by
  have hZ z : 0 ≤ P.signedOrder z := by
    by_cases hz : (z : ℂ).re = 1 / 2
    · have heq : z = 1 / 2 + z.im * Complex.I := Complex.ext (by simp [hz]) (by simp)
      rw [heq]
      exact P.onLine_signedOrder_nonneg hpos z.im (θ z.im) (hθ z.im) (hOrder z.im)
    · exact P.offLine_signedOrder_nonneg hpos hm z hz
  obtain ⟨f, hf, heq⟩ := P.entire_of_signedOrder_nonneg hZ
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs hz
    by_contra hline
    rw [heq s fun i => P.factors_nonzero_on_right i hs hline] at hz
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (P.factors_nonzero_on_right i hs hline)) hz
  · intro s hs
    rw [heq s fun i => P.factors_nonzero_on_right i (by linarith) (by intro h; linarith)]

end BrauerOrderData

omit [Fintype G] in
/-- Nontrivial irreducibles have no invariant vectors, so the possible pole at `1` disappears. -/
theorem multiplicity_zero_of_irreducible_nontrivial {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible)
    (hnt : ∃ g, ρ g ≠ 1) : Module.finrank ℂ ρ.invariants = 0 := by
  let : IsSimpleOrder (Subrepresentation ρ) := hirr
  let invSub : Subrepresentation ρ := ⟨ρ.invariants, fun g v hv => by
    rw [(Representation.mem_invariants ρ v).mp hv g]; exact hv⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top invSub with hbot | htop
  · have h : ρ.invariants = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    simp [h]
  · exfalso
    obtain ⟨g, hg⟩ := hnt
    have h : ρ.invariants = ⊤ := congrArg Subrepresentation.toSubmodule htop
    apply hg
    ext v
    exact (Representation.mem_invariants ρ v).mp (h ▸ Submodule.mem_top) g

/-- Entire Artin L-function in the nontrivial irreducible case of the abstract interface. -/
theorem artinEntireCore {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : BrauerOrderData G ι) (ρ : Representation ℂ G V) (hχ : P.character = ρ.character)
    (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) (θ : ℝ → G → ℂ) (hθ : ∀ γ, IsPosDef (θ γ))
    (hOrder : ∀ γ : ℝ, ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, θ γ g * inducedCharacter (P.H i) (P.ψ i) g) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s, 1 < s.re → P.signedProduct s = f s) := by
  have hpos : PositivePairing P.character := hχ ▸ character_positivePairing ρ
  have hm : groupAverage P.character = ((0 : ℕ) : ℂ) := by
    rw [hχ, groupAverage_character, multiplicity_zero_of_irreducible_nontrivial ρ hirr hnt]
  simpa using P.artinHolomorphyCore hpos 0 hm θ hθ hOrder

end Shtukas.FrontB
