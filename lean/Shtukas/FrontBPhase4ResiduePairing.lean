module

public import Shtukas.FrontBPrimeCorrelation
public import Shtukas.FrontBBrauerOrderCore

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The logarithmic-derivative residue seam (`P/M28572`, `P/M87396`). We clear
entire denominators before using the identity theorem, and take punctured-neighborhood
limits; no assumptions on a choice of values of a meromorphic function at a pole. -/

open Complex Filter Topology
open scoped BigOperators Classical

namespace Shtukas.FrontB.Phase4

private theorem finite_order_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : f 2 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro ht
  have h : f = (fun _ => 0) := AnalyticOnNhd.eq_of_eventuallyEq
    (fun w _ => hf.analyticAt w) (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp ht)
  exact hn (congrFun h 2)

/-- Residue of an entire nonzero germ's logarithmic derivative, including order zero. -/
theorem tendsto_logDeriv_residue {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfin : analyticOrderAt f z ≠ ⊤) :
    Tendsto (fun s => (s - z) * logDeriv f s) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt f z : ℂ)) := by
  obtain ⟨g, hg, hg0, he⟩ := hf.analyticOrderAt_ne_top.mp hfin
  let n := analyticOrderNatAt f z
  have hEq : f =ᶠ[𝓝 z] (fun s => (s - z) ^ n) * g := by
    exact he.mono fun s hs => by simpa only [Pi.mul_apply, smul_eq_mul, n] using hs
  have hc : ContinuousAt (fun s => (n : ℂ) + (s - z) * logDeriv g s) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.div hg.continuousAt hg0))
  have ht : Tendsto (fun s => (n : ℂ) + (s - z) * logDeriv g s) (𝓝[≠] z) (𝓝 (n : ℂ)) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
  refine ht.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hEq, nhdsWithin_le_nhds hEq.eventuallyEq_nhds,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin (s := {z}ᶜ)] with
    s hs hs' hgs hag hsz
  have hs0 : s - z ≠ 0 := sub_ne_zero.mpr hsz
  have hpow : HasDerivAt (fun w => (w - z) ^ n) ((n : ℂ) * (s - z) ^ (n - 1)) s := by
    simpa only [id, mul_one] using ((hasDerivAt_id s).sub_const z).fun_pow n
  have hp : logDeriv (fun w => (w - z) ^ n) s = (n : ℂ) / (s - z) := by
    rw [logDeriv_apply, hpow.deriv]
    cases n with
    | zero => simp
    | succ j => rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have hl : logDeriv f s = logDeriv ((fun w => (w - z) ^ n) * g) s := by
    rw [logDeriv_apply, logDeriv_apply, hs'.deriv_eq, hs]
  rw [hl, logDeriv_mul (f := fun w => (w - z) ^ n) s (pow_ne_zero _ hs0) hgs
    hpow.differentiableAt hag.differentiableAt, hp, mul_add]
  field_simp

private theorem entire_quotient_germ_eq {a b c d : ℂ → ℂ}
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hc : Differentiable ℂ c)
    (hd : Differentiable ℂ d) (hb2 : b 2 ≠ 0) (hd2 : d 2 ≠ 0)
    (hEq : ∀ s, 1 < s.re → a s * d s = c s * b s) (z : ℂ) :
    (fun s => a s / b s) =ᶠ[𝓝[≠] z] fun s => c s / d s := by
  have h : a * d = c * b := AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (2 : ℂ))
    (fun x _ => (ha.mul hd).analyticAt x) (fun x _ => (hc.mul hb).analyticAt x)
    (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)) (fun s hs => hEq s hs))
  have hn (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf2 : f 2 ≠ 0) :
      ∀ᶠ s in 𝓝[≠] z, f s ≠ 0 :=
    (hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => finite_order_of_entire hf hf2 z (analyticOrderAt_eq_top.mpr he))
  filter_upwards [hn b hb hb2, hn d hd hd2] with s hbs hds
  exact (div_eq_div_iff hbs hds).mpr (congrFun h s)

private noncomputable def logNumerator {ι : Type*} [Fintype ι]
    (U : ι → ℂ → ℂ) (b : ι → ℂ) (s : ℂ) : ℂ :=
  ∑ k, b k * deriv (U k) s * ∏ j ∈ Finset.univ.erase k, U j s

private noncomputable def logDenominator {ι : Type*} [Fintype ι]
    (U : ι → ℂ → ℂ) (s : ℂ) : ℂ := ∏ k, U k s

private theorem logNumerator_entire {ι : Type*} [Fintype ι]
    {U : ι → ℂ → ℂ} (hU : ∀ k, Differentiable ℂ (U k)) (b : ι → ℂ) :
    Differentiable ℂ (logNumerator U b) := by
  refine Differentiable.fun_sum fun k _ => ((differentiable_const _).mul ?_).mul
    (Differentiable.fun_finsetProd fun j _ => hU j)
  exact fun s => ((hU k).analyticAt s).deriv.differentiableAt

private theorem logDenominator_entire {ι : Type*} [Fintype ι]
    {U : ι → ℂ → ℂ} (hU : ∀ k, Differentiable ℂ (U k)) :
    Differentiable ℂ (logDenominator U) := Differentiable.fun_finsetProd fun j _ => hU j

private theorem logNumerator_eq {ι : Type*} [Fintype ι] (U : ι → ℂ → ℂ) (b : ι → ℂ)
    {s : ℂ} (hn : ∀ k, U k s ≠ 0) :
    logNumerator U b s = (∑ k, b k * logDeriv (U k) s) * logDenominator U s := by
  unfold logNumerator logDenominator
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => U j s) (Finset.mem_univ k), logDeriv_apply]
  field_simp [hn k]

private theorem entire_family_eventually_ne {ι : Type*} [Finite ι] (f : ι → ℂ → ℂ)
    (hf : ∀ k, Differentiable ℂ (f k)) (h2 : ∀ k, f k 2 ≠ 0) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, ∀ k, f k s ≠ 0 :=
  Filter.eventually_all.mpr fun k =>
    ((hf k).analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => finite_order_of_entire (hf k) (h2 k) z (analyticOrderAt_eq_top.mpr he))

private theorem logSum_tendsto {ι : Type*} [Fintype ι] (U : ι → ℂ → ℂ) (b : ι → ℂ)
    (hU : ∀ k, Differentiable ℂ (U k)) (hn : ∀ k, U k 2 ≠ 0) (z : ℂ) :
    Tendsto (fun s => (s - z) * ∑ k, b k * logDeriv (U k) s) (𝓝[≠] z)
      (𝓝 (∑ k, b k * (analyticOrderNatAt (U k) z : ℂ))) := by
  refine (tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_logDeriv_residue ((hU k).analyticAt z) (finite_order_of_entire (hU k) (hn k) z)).const_mul
      (b k)).congr fun s => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem logSum_germ_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℂ → ℂ) (V : κ → ℂ → ℂ) (a : ι → ℂ) (b : κ → ℂ)
    (hU : ∀ k, Differentiable ℂ (U k)) (hV : ∀ k, Differentiable ℂ (V k))
    (hu : ∀ k s, 1 < s.re → U k s ≠ 0) (hv : ∀ k s, 1 < s.re → V k s ≠ 0)
    (h : ∀ s, 1 < s.re → ∑ k, a k * logDeriv (U k) s = ∑ k, b k * logDeriv (V k) s) (z : ℂ) :
    (fun s => ∑ k, a k * logDeriv (U k) s) =ᶠ[𝓝[≠] z] fun s => ∑ k, b k * logDeriv (V k) s := by
  have hnU k : U k 2 ≠ 0 := hu k _ (by norm_num)
  have hnV k : V k 2 ≠ 0 := hv k _ (by norm_num)
  have he := entire_quotient_germ_eq (logNumerator_entire hU a) (logDenominator_entire hU)
    (logNumerator_entire hV b) (logDenominator_entire hV)
    (Finset.prod_ne_zero_iff.mpr fun k _ => hnU k) (Finset.prod_ne_zero_iff.mpr fun k _ => hnV k)
    (fun s hs => by
      rw [logNumerator_eq U a (fun k => hu k s hs), logNumerator_eq V b (fun k => hv k s hs), h s hs]
      ring) z
  filter_upwards [he, entire_family_eventually_ne U hU hnU z,
    entire_family_eventually_ne V hV hnV z] with s hs hsU hsV
  change logNumerator U a s / logDenominator U s = logNumerator V b s / logDenominator V s at hs
  rwa [logNumerator_eq _ _ hsU, logNumerator_eq _ _ hsV,
    mul_div_cancel_right₀ _ (show logDenominator U s ≠ 0 from Finset.prod_ne_zero_iff.mpr fun k _ => hsU k),
    mul_div_cancel_right₀ _ (show logDenominator V s ≠ 0 from Finset.prod_ne_zero_iff.mpr fun k _ => hsV k)] at hs

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

/-- A character-weighted entire log-derivative identity on `Re s > 1` gives the exact
residue pairing. The nonvanishing auxiliary Euler factor at the evaluation point costs no order. -/
theorem residue_pairing (D : ClassLogDerivatives sh) (χ : G → ℂ) (F E : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hE : Differentiable ℂ E)
    (hn : ∀ s, 1 < s.re → (F * E) s ≠ 0) (γ : ℝ)
    (hEn : E (1 / 2 + γ * I) ≠ 0)
    (hlog : ∀ s, 1 < s.re → logDeriv (F * E) s =
      ∑ k, (∑ σ, χ σ * D.coef σ k) * logDeriv (D.fn k) s) :
    (analyticOrderNatAt F (1 / 2 + γ * I) : ℂ) = ∑ σ, D.theta γ σ * χ σ := by
  let z : ℂ := 1 / 2 + γ * I
  let b : D.index → ℂ := fun k => ∑ σ, χ σ * D.coef σ k
  have hnU k s (hs : 1 < s.re) : D.fn k s ≠ 0 := D.nonzero k s (by linarith)
  have h := logSum_germ_eq (fun _ : Unit => F * E) D.fn (fun _ => 1) b
    (fun _ => hF.mul hE) D.entire (fun _ => hn) hnU (by simpa [b] using hlog) z
  have h' : (fun s => logDeriv (F * E) s) =ᶠ[𝓝[≠] z] fun s => ∑ k, b k * logDeriv (D.fn k) s := by
    simpa using h
  have ht : Tendsto (fun s => (s - z) * ∑ k, b k * logDeriv (D.fn k) s) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt (F * E) z : ℂ)) :=
    (tendsto_logDeriv_residue ((hF.mul hE).analyticAt z)
    (finite_order_of_entire (hF.mul hE) (hn _ (by norm_num)) z)).congr' <|
      h'.mono fun _ hs => congrArg (_ * ·) hs
  have heq := tendsto_nhds_unique ht (logSum_tendsto D.fn b D.entire (fun k => hnU k _ (by norm_num)) z)
  have hord : analyticOrderNatAt (F * E) z = analyticOrderNatAt F z := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul (hF.analyticAt z) (hE.analyticAt z),
      (hE.analyticAt z).analyticOrderAt_eq_zero.mpr hEn, add_zero]
  rw [hord] at heq
  change (analyticOrderNatAt F z : ℂ) = _
  rw [heq]
  simp only [ClassLogDerivatives.theta, b, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Derive the right-half-plane identity used in `residue_pairing` from the
twisted Euler identity. The two simple-pole terms cancel *exactly*, using the
average of the induced character (`P/M28572:23–29,61–91`). -/
theorem induced_logDeriv_of_euler (D : ClassLogDerivatives sh) (H : Subgroup G) (ψ : H →* ℂˣ)
    (F E : ℂ → ℂ) (hF : Differentiable ℂ F) (hE : Differentiable ℂ E)
    {s : ℂ} (hs : 1 < s.re) (hFn : F s ≠ 0) (hEn : E s ≠ 0)
    (hEuler : logDeriv F s + logDeriv E s = (trivialIndicator ψ : ℂ) / (s - 1) -
      ∑ σ, inducedCharacter H ψ σ * ∑' pj, classSeriesTerm sh σ s pj) :
    logDeriv (F * E) s = ∑ k, (∑ σ, inducedCharacter H ψ σ * D.coef σ k) * logDeriv (D.fn k) s := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv := groupAverage_inducedCharacter H ψ
  unfold groupAverage at hv
  rw [Nat.card_eq_fintype_card] at hv
  have hsum : ∑ σ, inducedCharacter H ψ σ = (Fintype.card G : ℂ) * trivialIndicator ψ := by
    calc _ = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ σ, inducedCharacter H ψ σ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
      _ = _ := by rw [hv]
  rw [logDeriv_mul s hFn hEn (hF s) (hE s), hEuler]
  simp_rw [(D.logDerivative _ s hs).tsum_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum]
  have hcancel : (Fintype.card G : ℂ) * trivialIndicator ψ * (1 / ((Fintype.card G : ℂ) * (s - 1))) =
      (trivialIndicator ψ : ℂ) / (s - 1) := by
    have h1 : s - 1 ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he] at hs
      norm_num at hs
    field_simp
  rw [← mul_sub, hcancel, sub_sub_cancel]
  simp only [Finset.mul_sum, Finset.sum_mul, logDeriv_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The Brauer packet uses actual orders, not rounded real numbers. -/
theorem signed_residue_pairing {ι : Type*} [Fintype ι] (D : ClassLogDerivatives sh)
    (P : BrauerOrderData G ι) (γ : ℝ) (E : ι → ℂ → ℂ)
    (hE : ∀ i, Differentiable ℂ (E i)) (hn : ∀ i s, 1 < s.re → E i s ≠ 0)
    (hEn : ∀ i, E i (1 / 2 + γ * I) ≠ 0)
    (hlog : ∀ i s, 1 < s.re → logDeriv (P.F i * E i) s =
      ∑ k, (∑ σ, inducedCharacter (P.H i) (P.ψ i) σ * D.coef σ k) * logDeriv (D.fn k) s) :
    ∑ σ, D.theta γ σ * P.character σ = (P.signedOrder (1 / 2 + γ * I) : ℂ) := by
  symm
  apply P.onLine_order_pairing γ (D.theta γ)
  intro i
  exact residue_pairing D _ _ _ (P.entire_F i) (hE i)
    (fun s hs => mul_ne_zero (P.factors_nonzero_on_right i (by linarith) (by intro h; linarith))
      (hn i s hs)) γ (hEn i) (hlog i)

/-- Central coefficients suffice but are not required (cyclic-subgroup indexing can
make the individual coefficients noncentral). -/
theorem theta_central_of_coef (D : ClassLogDerivatives sh)
    (hc : ∀ g σ k, D.coef (g * σ * g⁻¹) k = D.coef σ k) (γ : ℝ) (g σ : G) :
    D.theta γ (g * σ * g⁻¹) = D.theta γ σ := by
  simp only [ClassLogDerivatives.theta, hc]

/-- It is enough for the Dirichlet series themselves to be central on their
half-plane of absolute convergence. -/
theorem theta_central_of_series (D : ClassLogDerivatives sh)
    (hc : ∀ g σ (s : ℂ), 1 < s.re → (∑' pj, classSeriesTerm sh (g * σ * g⁻¹) s pj) =
      ∑' pj, classSeriesTerm sh σ s pj) (γ : ℝ) (g σ : G) :
    D.theta γ (g * σ * g⁻¹) = D.theta γ σ := by
  let z : ℂ := 1 / 2 + γ * I
  have hn k s (hs : 1 < s.re) : D.fn k s ≠ 0 := D.nonzero k s (by linarith)
  have he := logSum_germ_eq D.fn D.fn (D.coef (g * σ * g⁻¹)) (D.coef σ) D.entire D.entire hn hn
    (fun s hs => by
      have h := hc g σ s hs
      rw [(D.logDerivative _ s hs).tsum_eq, (D.logDerivative _ s hs).tsum_eq] at h
      exact sub_right_injective h) z
  exact tendsto_nhds_unique ((logSum_tendsto D.fn _ D.entire (fun k => hn k _ (by norm_num)) z).congr'
    (he.mono fun _ hs => congrArg (_ * ·) hs)) (logSum_tendsto D.fn _ D.entire (fun k => hn k _ (by norm_num)) z)

/-- Uniform weights on each Frobenius conjugacy class give central series. -/
theorem theta_central_of_weights (D : ClassLogDerivatives sh)
    (hc : ∀ g c p, sh (g * c * g⁻¹) p = sh c p) (γ : ℝ) (g σ : G) :
    D.theta γ (g * σ * g⁻¹) = D.theta γ σ := by
  apply theta_central_of_series D (γ := γ) (g := g) (σ := σ)
  intro a t s _
  congr 1
  funext pj
  unfold classSeriesTerm
  split_ifs <;> try rfl
  congr 3
  rw [Finset.sum_filter, Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (MulAut.conj a).toEquiv _ _ fun c => ?_
  change (if c ^ pj.2 = t then sh c pj.1 else 0) =
    if (MulAut.conj a c) ^ pj.2 = a * t * a⁻¹ then sh (a * c * a⁻¹) pj.1 else 0
  rw [← map_pow, show a * t * a⁻¹ = MulAut.conj a t by rfl, (MulAut.conj a).injective.eq_iff, hc]

/-- Hermitian symmetry uses the promoted coefficient relation, not centrality. -/
theorem theta_inverse (D : ClassLogDerivatives sh) (γ : ℝ) (σ : G) :
    D.theta γ σ⁻¹ = starRingEnd ℂ (D.theta γ σ) := by
  simp only [ClassLogDerivatives.theta, D.hermitian, map_sum, map_mul, map_natCast]
  rfl

private theorem classSeriesTerm_conj (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    classSeriesTerm sh σ (starRingEnd ℂ s) pj = starRingEnd ℂ (classSeriesTerm sh σ s pj) := by
  unfold classSeriesTerm
  split_ifs
  · rw [map_mul, Complex.conj_ofReal]
    congr 1
    rw [show -((pj.2 : ℂ) * starRingEnd ℂ s) = starRingEnd ℂ (-((pj.2 : ℂ) * s)) by
        simp only [map_neg, map_mul, map_natCast],
      Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne), Complex.conj_natCast]
  · simp

/-- The height conjugation identity follows from real Dirichlet coefficients even
when the individual entire factors do not have real coefficients. -/
theorem theta_conjugate (D : ClassLogDerivatives sh) (γ : ℝ) (σ : G) :
    D.theta (-γ) σ = starRingEnd ℂ (D.theta γ σ) := by
  let U := D.fn
  let a := D.coef σ
  let z : ℂ := 1 / 2 + γ * I
  let J := starRingEnd ℂ
  let V (k : D.index) : ℂ → ℂ := J ∘ U k ∘ J
  have hV k : Differentiable ℂ (V k) := fun s => by
    simpa [V, J] using (D.entire k (J s)).conj_conj
  have hn k s (hs : 1 < s.re) : U k s ≠ 0 := D.nonzero k s (by linarith)
  have hnV k s (hs : 1 < s.re) : V k s ≠ 0 :=
    (map_ne_zero J).mpr (hn k (J s) (by simpa [J] using hs))
  have heval s : ∑ k, J (a k) * logDeriv (V k) s = J (∑ k, a k * logDeriv (U k) (J s)) := by
    simp only [logDeriv_apply, V, J, deriv_conj_conj, Function.comp_apply, map_sum, map_mul, map_div₀]
  have he := logSum_germ_eq U V a (J ∘ a) D.entire hV hn hnV (fun s hs => by
    change (∑ k, a k * logDeriv (U k) s) = ∑ k, J (a k) * logDeriv (V k) s
    rw [heval]
    have h1 := D.logDerivative σ (J s) (by simpa [J] using hs)
    have h2 := D.logDerivative σ s hs
    have h3 := Complex.hasSum_conj'.2 h1
    simp only [← classSeriesTerm_conj, J, map_sub, map_div₀, map_mul, map_natCast, map_one,
      Complex.conj_conj] at h3
    exact sub_right_injective (h2.unique h3)) (J z)
  have ht : Tendsto (fun s => J s) (𝓝[≠] (J z)) (𝓝[≠] z) := by
    have hh := (Complex.continuous_conj.continuousWithinAt (s := {J z}ᶜ)
      (x := J z)).tendsto_nhdsWithin (t := {z}ᶜ) (fun s hs heq => hs (by
        change s = J z
        change J s = z at heq
        rw [← heq]; simp [J]))
    simpa [J] using hh
  have hplus := (Complex.continuous_conj.tendsto _).comp
    ((logSum_tendsto U a D.entire (fun k => hn k _ (by norm_num)) z).comp ht)
  have hminus := logSum_tendsto U a D.entire (fun k => hn k _ (by norm_num)) (J z)
  have h := tendsto_nhds_unique hminus (hplus.congr' (he.mono fun s hs => by
    simp only [Function.comp_apply]
    change J ((J s - z) * ∑ k, a k * logDeriv (U k) (J s)) = _
    rw [map_mul, map_sub, show J (J s) = s by simp [J], ← heval]
    exact congrArg (_ * ·) hs.symm))
  have hz : (1 / 2 + (-γ : ℝ) * I : ℂ) = J z := by
    simp only [z, J, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simpa only [ClassLogDerivatives.theta, hz, U, a, J] using h

/-- In particular the zero-height residue kernel is real. -/
theorem theta_zero_real (D : ClassLogDerivatives sh) (σ : G) : D.theta 0 σ = (D.theta 0 σ).re := by
  apply Complex.ext (by simp)
  have h := congrArg Complex.im (theta_conjugate D 0 σ)
  simp only [neg_zero, Complex.conj_im] at h
  simp only [Complex.ofReal_im]
  linarith

end Shtukas.FrontB.Phase4
