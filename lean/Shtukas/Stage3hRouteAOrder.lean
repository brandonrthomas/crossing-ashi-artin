module

public import Shtukas.Stage3hRouteAResidue
public import Shtukas.Stage3hRouteALocation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 7.1, Route A: nonnegative orders on the critical line

For a nontrivial irreducible `σ` with character `χ`, the backward-shell bound applied to the
two-phase convolved profiles gives, after the limit `Y → ∞`,
`N Re J_ε(Q₀)(0) + s Re J_ε(Q_χ)(γ) ≤ C (1 + G₀(ε))`, where `Q_χ = ∑_c χ(c) Lap(J_c)`.
Near `1/2 + iγ`, `Q_χ(r + iγ) = -W(iγ) m / r + O(1)` with `m = ord L(·, σ)` (Laurent form of
`-L'/L`), and `Q₀` is bounded on `r > 0` (`ζ(1/2) ≠ 0`, Stage 3e
`zeta_ne_zero_real_unit_interval`). Stage 3e's damped harmonic pole exclusion gives `m ≥ 0`.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology ComplexConjugate
open Shtukas.Tier1
open Shtukas.Stage3e (harm G₀ ray Lap damp Qsum J weight W window centered)
open Shtukas.Stage3g (frobeniusWeight)

/-- `W(iγ) = |window(1/2 + iγ)|²` is real. -/
theorem W_imag_real (β γ : ℝ) : W β (γ * Complex.I) = ((W β (γ * Complex.I)).re : ℂ) := by
  have hp : 0 < ((1 / 2 : ℂ) + γ * Complex.I).re := by norm_num
  have hn : ((1 / 2 : ℂ) + γ * Complex.I) ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl _ hp
  have hm : ((1 / 2 : ℂ) - γ * Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h : window β (1 / 2 - γ * Complex.I) = conj (window β (1 / 2 + γ * Complex.I)) := by
    rw [Shtukas.Stage3e.window_formula β hm, Shtukas.Stage3e.window_formula β hn]
    simp [← Complex.exp_conj, sub_eq_add_neg, map_ofNat]
  have e : W β (γ * Complex.I) = (Complex.normSq (window β (1 / 2 + γ * Complex.I)) : ℂ) := by
    unfold W; rw [h, Complex.mul_conj]
  rw [e, Complex.ofReal_re]

section Shell

variable {G : Type} [Group G] [Fintype G] {β : ℝ} (S : ShellUpper G β) (hβ : 0 < β)
  (hβ2 : β ≤ 1 / 2)
include S hβ hβ2

theorem ShellUpper.Lap_J (c : G) {z : ℂ} (hz : 1 / 2 < z.re) :
    Lap (Jfun β S.K S.sh c) z =
      Lap (qfun β S.K S.sh c) z - (B0 β / Fintype.card G : ℝ) * (1 / (z + 1 / 2)) := by
  have he : Jfun β S.K S.sh c = fun x => qfun β S.K S.sh c x -
      B0 β / Fintype.card G * Real.exp (-x / 2) := rfl
  rw [he, Lap_sub (S.lapInt_q hβ hβ2 c hz) ((lapInt_of_damp (by fun_prop)
      (integrable_damp_exp_neg_half (by linarith))).const_mul _),
    Lap_const_mul, Lap_exp_neg_half (by linarith)]

theorem ShellUpper.Qsum_J (χ : G → ℂ) {z : ℂ} (hz : 1 / 2 < z.re) :
    Qsum χ (Jfun β S.K S.sh) z = Qsum χ (qfun β S.K S.sh) z -
      (∑ c, χ c) * (B0 β / Fintype.card G : ℝ) * (1 / (z + 1 / 2)) := by
  unfold Qsum
  simp_rw [S.Lap_J hβ hβ2 _ hz, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The trivial-character term is bounded on `r > 0`** (`ζ(1/2) ≠ 0`, Stage 3e
`zeta_ne_zero_real_unit_interval`; the pole of `-ζ'/ζ` at `1` cancels against the baseline). -/
theorem ShellUpper.trivial_bound :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ r : ℝ, 0 < r → ‖Qsum (fun _ => (1 : ℂ)) (Jfun β S.K S.sh) r‖ ≤ M₀ := by
  set R₀ : ℂ → ℂ := fun z => W β z * (-deriv riemannZeta (1 / 2 + z) / riemannZeta (1 / 2 + z) -
      smallPrimes S.K (1 / 2 + z)) - (B0 β : ℂ) * (1 / (z - 1 / 2)) -
        (B0 β : ℂ) * (1 / (z + 1 / 2)) with hR₀
  have hζm : ∀ s, MeromorphicAt riemannZeta s := meromorphicAt_riemannZeta
  have hR₀m : MeromorphicOn R₀ {z | 0 < z.re} := by
    intro z hz
    have hz' : (0 : ℝ) < z.re := hz
    have h1 : MeromorphicAt (fun w => -deriv riemannZeta (1 / 2 + w) / riemannZeta (1 / 2 + w)) z :=
      ((hζm _).deriv.neg.div (hζm _)).comp_analyticAt (by fun_prop)
    have h2 : MeromorphicAt (fun w => smallPrimes S.K (1 / 2 + w)) z :=
      ((smallPrimes_analyticAt S.K (show 0 < (1 / 2 + z).re by simp; linarith)).comp
        (by fun_prop)).meromorphicAt
    have h3 : MeromorphicAt (fun w : ℂ => (B0 β : ℂ) * (1 / (w - 1 / 2))) z := by fun_prop
    have h4 : MeromorphicAt (fun w : ℂ => (B0 β : ℂ) * (1 / (w + 1 / 2))) z := by fun_prop
    exact ((((Shtukas.Stage3e.W_entire β).analyticAt z).meromorphicAt.mul
      (h1.sub h2)).sub h3).sub h4
  have hQR : ∀ z : ℂ, 1 / 2 < z.re → Qsum (fun _ => (1 : ℂ)) (Jfun β S.K S.sh) z = R₀ z := by
    intro z hz
    have hs : 1 < (1 / 2 + z).re := by simp; linarith
    rw [S.Qsum_J hβ hβ2 _ hz, S.Qsum_q hβ hβ2 _ hz]
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [ppSeries_congr (b := fun _ _ => 1) (fun p j hp hK _ => by
      rw [← Complex.ofReal_sum, sum_powerMassRe, S.mass_one p hp hK, Complex.ofReal_one])]
    have hζ := neg_logDeriv_zeta_eq S.K hs
    have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hR₀]
    simp only
    rw [hζ]
    push_cast
    field_simp
    ring
  have hzeta : riemannZeta (1 / 2 + 0 : ℂ) ≠ 0 := by
    have h := Shtukas.Stage3e.zeta_ne_zero_real_unit_interval (t := 1 / 2)
      (by norm_num) (by norm_num)
    rw [add_zero]; push_cast at h; exact h
  have hζa : AnalyticAt ℂ riemannZeta (1 / 2 + 0 : ℂ) :=
    analyticAt_riemannZeta (by norm_num)
  have hH : AnalyticAt ℂ R₀ (((0 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, zero_mul]
    have h1 : AnalyticAt ℂ (fun w => -deriv riemannZeta (1 / 2 + w) / riemannZeta (1 / 2 + w))
        0 := (hζa.deriv.neg.div hζa hzeta).comp (by fun_prop)
    have h2 : AnalyticAt ℂ (fun w => smallPrimes S.K (1 / 2 + w)) 0 :=
      (smallPrimes_analyticAt S.K (show 0 < (1 / 2 + (0 : ℂ)).re by norm_num)).comp
        (by fun_prop)
    have h3 : AnalyticAt ℂ (fun w : ℂ => (B0 β : ℂ) * (1 / (w - 1 / 2))) 0 := by
      refine analyticAt_const.mul (analyticAt_const.div (by fun_prop) (by norm_num))
    have h4 : AnalyticAt ℂ (fun w : ℂ => (B0 β : ℂ) * (1 / (w + 1 / 2))) 0 := by
      refine analyticAt_const.mul (analyticAt_const.div (by fun_prop) (by norm_num))
    exact ((((Shtukas.Stage3e.W_entire β).analyticAt 0).mul (h1.sub h2)).sub h3).sub h4
  obtain ⟨M, hM, hb⟩ := residue_bound (fun _ => (1 : ℂ)) (measurable_Jfun β S.K S.sh)
    (fun c v hv => S.integrable_damp_J hβ hβ2 c hv) hR₀m hQR (γ := 0) (a := 0) hH
    (Eventually.of_forall fun z => by rw [zero_div, zero_add])
  refine ⟨M, hM, fun r hr => ?_⟩
  have h := hb r hr
  simpa using h

end Shell

section Artin

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (M ≃ₐ[ℚ] M) V} (A : ClassicalArtinData σ)
  {β : ℝ} (S : ShellUpper (M ≃ₐ[ℚ] M) β)
  (hsh : S.sh = fun p c => frobeniusWeight M c p) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)

include A S hsh hβ hβ2 in
/-- **The residue of `Q_χ` at `iγ`**: `Q_χ(r + iγ) = -W(iγ) m / r + O(1)` on `r > 0`. -/
theorem ClassicalArtinData.residue_line (hirr : σ.IsIrreducible) (hnt : ∃ g, σ g ≠ 1)
    (γ : ℝ) {m : ℤ} (hm : meromorphicOrderAt A.L (1 / 2 + γ * Complex.I) = m) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ r : ℝ, 0 < r →
      ‖Qsum σ.character (Jfun β S.K S.sh) (r + γ * Complex.I) -
        (↑(-(W β (γ * Complex.I)).re * m) : ℂ) / r‖ ≤ M₁ := by
  obtain ⟨Dbad, hDan, hDeq⟩ := A.logDeriv_series S.K
  have hLm : ∀ s, MeromorphicAt A.L s := fun s => A.meromorphic s (mem_univ s)
  set R : ℂ → ℂ := fun z => W β z * (-deriv A.L (1 / 2 + z) / A.L (1 / 2 + z) -
    Dbad (1 / 2 + z)) with hR
  have hRm : MeromorphicOn R {z | 0 < z.re} := by
    intro z hz
    have hz' : (0 : ℝ) < z.re := hz
    have h1 : MeromorphicAt (fun w => -deriv A.L (1 / 2 + w) / A.L (1 / 2 + w)) z :=
      ((hLm _).deriv.neg.div (hLm _)).comp_analyticAt (by fun_prop)
    have h2 : MeromorphicAt (fun w => Dbad (1 / 2 + w)) z :=
      ((hDan _ (show 0 < (1 / 2 + z).re by simp; linarith)).comp (by fun_prop)).meromorphicAt
    exact ((Shtukas.Stage3e.W_entire β).analyticAt z).meromorphicAt.mul (h1.sub h2)
  have hsum := sum_character_eq_zero σ hirr hnt
  have hQR : ∀ z : ℂ, 1 / 2 < z.re → Qsum σ.character (Jfun β S.K S.sh) z = R z := by
    intro z hz
    have hs : 1 < (1 / 2 + z).re := by simp; linarith
    rw [S.Qsum_J hβ hβ2 _ hz, S.Qsum_q hβ hβ2 _ hz, hsum]
    have hc : (fun p j => ∑ c, σ.character c * (powerMassRe S.sh p j c : ℂ)) =
        frobTrace M σ := by
      funext p j; rw [hsh]; exact sum_character_powerMassRe p j
    rw [hc, hR]
    simp only
    rw [hDeq _ hs]
    ring
  set s₀ : ℂ := 1 / 2 + γ * Complex.I with hs₀
  obtain ⟨h, hh, hev⟩ := laurent_neg_logDeriv (hLm s₀) hm
  have htend : Tendsto (fun z : ℂ => 1 / 2 + z) (𝓝[≠] ((γ : ℂ) * Complex.I)) (𝓝[≠] s₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun z : ℂ => 1 / 2 + z := by fun_prop
      exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h'
      apply hz
      rw [Set.mem_singleton_iff, hs₀] at h'
      exact Set.mem_singleton_iff.mpr (add_left_cancel h')
  have hev' := htend.eventually hev
  set H : ℂ → ℂ := fun z => -(m : ℂ) * dslope (W β) (γ * Complex.I) z +
    W β z * (h (1 / 2 + z) - Dbad (1 / 2 + z)) with hHdef
  have hH : AnalyticAt ℂ H (γ * Complex.I) := by
    have h1 := ((Shtukas.Stage3e.W_entire β).analyticAt ((γ : ℂ) * Complex.I)).dslope
      ((γ : ℂ) * Complex.I)
    have h2 : AnalyticAt ℂ (fun z : ℂ => h (1 / 2 + z)) (γ * Complex.I) :=
      AnalyticAt.comp (f := fun z : ℂ => 1 / 2 + z) (x := (γ : ℂ) * Complex.I) hh (by fun_prop)
    have h3 : AnalyticAt ℂ (fun z : ℂ => Dbad (1 / 2 + z)) (γ * Complex.I) :=
      AnalyticAt.comp (f := fun z : ℂ => 1 / 2 + z) (x := (γ : ℂ) * Complex.I)
        (hDan s₀ (by rw [hs₀]; norm_num)) (by fun_prop)
    exact (analyticAt_const.mul h1).add
      (((Shtukas.Stage3e.W_entire β).analyticAt _).mul (h2.sub h3))
  have hloc : ∀ᶠ z in 𝓝[≠] ((γ : ℂ) * Complex.I),
      R z = (↑(-(W β (γ * Complex.I)).re * m) : ℂ) / (z - γ * Complex.I) + H z := by
    filter_upwards [hev', self_mem_nhdsWithin] with z hz hne
    have hne' : z - γ * Complex.I ≠ 0 := sub_ne_zero.mpr hne
    have hsz : 1 / 2 + z - s₀ = z - γ * Complex.I := by rw [hs₀]; ring
    rw [hR, hHdef]
    simp only
    rw [hz, hsz, dslope_of_ne _ hne, slope_def_field]
    push_cast
    rw [← W_imag_real]
    field_simp
    ring
  exact residue_bound σ.character (measurable_Jfun β S.K S.sh)
    (fun c v hv => S.integrable_damp_J hβ hβ2 c hv) hRm hQR hH hloc

include A S hsh hβ hβ2 in
/-- **Section 7.1, Route A.** The backward-shell bound gives nonnegative orders of `L(s, σ)` on
the critical line: Stage 3d `two_phase` and Schur's lemma for the phase average, Stage 3e
`J_of_Lap` (`harmonic_kernel_laplace`), `residue_extraction`, `B_log_bound` and
`damped_harmonic_pole_exclusion` for the contradiction. -/
theorem ClassicalArtinData.order_nonneg_on_line [DecidableEq (M ≃ₐ[ℚ] M)]
    {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (T : ℝ) (Lmax : ℕ) (P : ShellProfile (G := M ≃ₐ[ℚ] M) T Lmax),
      primePowerCorr S.sh S.K P.F - uniformBaseline P.F ≤
        C * ∑ ℓ ∈ Finset.range Lmax, (1 + (ℓ : ℝ)) * (P.A ℓ) ^ 2)
    (hirr : σ.IsIrreducible) (hnt : ∃ g, σ g ≠ 1) (γ : ℝ) :
    0 ≤ meromorphicOrderAt A.L (1 / 2 + γ * Complex.I) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (A.order_ne_top (1 / 2 + γ * Complex.I))
  rw [← hm]
  suffices h : (0 : ℝ) ≤ m by
    have h' : 0 ≤ m := by exact_mod_cast h
    exact_mod_cast h'
  set χ := σ.character with hχ
  set N : ℝ := (Fintype.card (M ≃ₐ[ℚ] M) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Mχ : ℝ := 1 + ∑ τ, ‖χ τ‖ with hMχ
  have hMpos : 0 < Mχ := by positivity
  set ψ : (M ≃ₐ[ℚ] M) → ℂ := fun τ => χ τ / Mχ with hψdef
  have hψ : ∀ τ, ‖ψ τ‖ ≤ 1 := fun τ => by
    simp only [ψ, norm_div, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
    rw [div_le_one hMpos]
    have := Finset.single_le_sum (fun τ _ => norm_nonneg (χ τ)) (Finset.mem_univ τ)
    linarith
  have hψ0 : ∑ τ, ψ τ = 0 := by
    simp only [ψ, ← Finset.sum_div, hχ, sum_character_eq_zero σ hirr hnt, zero_div]
  set κ := schurConst σ with hκdef
  have hκ : 0 < κ := schurConst_pos σ hnt
  set s : ℝ := κ / (2 * Mχ ^ 2) with hsdef
  have hs : 0 < s := by positivity
  have hlam : ∀ c, ∑ τ, ψ τ * conj (ψ (c * τ)) = ((2 * s : ℝ) : ℂ) * conj (χ c) := by
    intro c
    have h := congrArg conj (sum_conj_character_mul σ hirr hnt c)
    simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal] at h
    simp only [ψ, map_div₀, Complex.conj_ofReal]
    have e : ∀ τ, χ τ / (Mχ : ℂ) * (conj (χ (c * τ)) / (Mχ : ℂ)) =
        (χ τ * conj (χ (c * τ))) / (Mχ : ℂ) ^ 2 := fun τ => by ring
    simp_rw [e, ← Finset.sum_div]
    rw [hχ, h, hsdef]
    have hM0 : (Mχ : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    push_cast
    field_simp
    rw [hκdef]
    ring
  have hJ : ∀ ε, 0 < ε → ∀ c, Integrable (damp (Jfun β S.K S.sh c) ε) ray :=
    fun ε hε c => S.integrable_damp_J hβ hβ2 c hε
  set C' := 2304 * C with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hu : ∀ ε, 0 < ε → ε ≤ 1 / 8 →
      N * (J ε (Qsum (fun _ => (1 : ℂ)) (Jfun β S.K S.sh)) 0).re +
        s * (J ε (Qsum χ (Jfun β S.K S.sh)) γ).re ≤ C' * (1 + G₀ ε) := by
    intro ε hε hε'
    have hle : ∀ n : ℕ, ∫ z : ℝ × ℝ, hY n ε z.1 * hY n ε z.2 *
        phiFun β S.K S.sh (fun c => ∑ τ, ψ τ * conj (ψ (c * τ))) γ (z.1 - z.2) ≤
          C * (2304 * (1 + G₀ ε)) :=
      fun n => average_le hC hS S.powerMass_abs hβ hβ2 hε hε' hψ hψ0
    have h := routeA_limit (hJ ε hε) hε hle
    rw [J_combo (hJ ε hε) hε hlam] at h
    rw [hC']
    linarith
  obtain ⟨M₁, hM₁, hr⟩ := A.residue_line S hsh hβ hβ2 hirr hnt γ hm.symm
  obtain ⟨M₀, hM₀, hr₀⟩ := S.trivial_bound hβ hβ2
  have hmQ : Measurable fun r : ℝ => Qsum χ (Jfun β S.K S.sh) (r + γ * Complex.I) :=
    measurable_Qsum_line χ (measurable_Jfun β S.K S.sh) _
  have hmQ₀ : Measurable fun r : ℝ => Qsum (fun _ => (1 : ℂ)) (Jfun β S.K S.sh) r := by
    simpa using measurable_Qsum_line (fun _ => (1 : ℂ)) (measurable_Jfun β S.K S.sh) 0
  refine Shtukas.Stage3e.damped_harmonic_pole_exclusion (C := (2 * C' + N * M₀) / s)
    hmQ hM₁ (Shtukas.Stage3e.W_imag_pos hβ γ) hr ?_
  have ht : Tendsto (fun e : ℝ => Real.log (1 / e)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop)
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)), ht.eventually (eventually_ge_atTop 3)]
    with e he he' hl
  have h1 : 1 ≤ G₀ e := by
    linarith [(abs_le.mp (Shtukas.Stage3e.B_log_bound he (by linarith))).1]
  have hreg : ‖J e (Qsum (fun _ => (1 : ℂ)) (Jfun β S.K S.sh)) 0‖ ≤ M₀ := by
    simpa using Shtukas.Stage3e.residue_extraction (γ := 0) (a := 0)
      (Q := Qsum (fun _ => (1 : ℂ)) (Jfun β S.K S.sh)) he (by simpa using hmQ₀) hM₀
      (by simpa using hr₀)
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans hreg)).1
  have h := hu e he he'
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [h, mul_le_mul_of_nonneg_left hlow hN0, mul_le_mul_of_nonneg_left h1 hC'0,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hN0 hM₀)]

end Artin

end Shtukas.Stage3h
