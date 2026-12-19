module

public import Shtukas.Stage3hZeta
public import Shtukas.Stage3hCharAlgebra

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 6: critical-line location for Artin L-functions

`ClassicalArtinData σ` collects the classical, unconditional analytic facts about the Artin
L-function of a nontrivial irreducible representation `σ` of `Gal(M/ℚ)` (meromorphic
continuation, Euler product, Frobenius-trace logarithmic derivative, nonvanishing on
`Re s ≥ 1`, and the two consequences of the functional equation that are used). It contains no
zero-location, no holomorphy and no Riemann-hypothesis-type statement.

From the Section 6 shell data the open strip divisor is located on `Re s = 1/2`
(`ClassicalArtinData.order_eq_zero_of_re_ne_half`). Together with nonnegative orders on the
critical line (Section 7, Route A) this gives the regularized-product conclusion of
the Stage 3g host (`ClassicalArtinData.regularizedProduct`).
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology NumberField IsDedekindDomain
open Shtukas.Tier1
open Shtukas.Stage3e (W window ray Lap damp Qsum centered)
open Shtukas.Stage3g (frobeniusWeight eulerFactor RegularizedProduct)

/-- The Frobenius trace coefficient `∑_c w_p(c) χ(c^j)` of `p^j`: for an unramified prime `p`
the weights `w_p` are uniform on the Frobenius class, so this is `χ(Frob_p^j)`; for a ramified
prime it is `0`. -/
def frobTrace (M : Type) [Field M] [NumberField M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (M ≃ₐ[ℚ] M) V) (p j : ℕ) : ℂ :=
  ∑ c, (frobeniusWeight M c p : ℂ) * σ.character (c ^ j)

/-- **Classical analytic input for one Artin L-function** `L(s, σ)`, `σ` nontrivial
irreducible. Every field is an unconditional classical theorem (Artin, Brauer, Hecke). -/
structure ClassicalArtinData {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (M ≃ₐ[ℚ] M) V) where
  /-- The meromorphic continuation of `L(s, σ)`. -/
  L : ℂ → ℂ
  /-- Brauer: `L(s, σ)` is meromorphic on `ℂ`. -/
  meromorphic : MeromorphicOn L univ
  /-- Artin's Euler product on `Re s > 1`. -/
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (eulerFactor σ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (L s)
  /-- The absolutely convergent Euler product is holomorphic on `Re s > 1`. -/
  analytic_of_one_lt : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s
  /-- Brauer–Hecke: for nontrivial irreducible `σ`, `L(s, σ)` is holomorphic and nonzero on
  `Re s ≥ 1`. -/
  order_eq_zero_of_one_le : ∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt L s = 0
  /-- Logarithmic derivative of the Euler product: the Frobenius trace series over `p > K₁`
  plus the finitely many omitted and ramified Euler terms, holomorphic on `Re s > 0`. -/
  logDeriv_series : ∀ K₁ : ℕ, ∃ D : ℂ → ℂ, (∀ s : ℂ, 0 < s.re → AnalyticAt ℂ D s) ∧
    ∀ s : ℂ, 1 < s.re → -deriv L s / L s = ppSeries K₁ (frobTrace M σ) s + D s
  /-- Functional equation `(s, σ) ↔ (1 - s, σ̄)` with nonvanishing gamma and conductor factors
  in `0 < Re s < 1`, and `L(s̄, σ̄) = conj L(s, σ)`: the open-strip divisor is symmetric about
  the critical line. -/
  order_reflect : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    meromorphicOrderAt L s = meromorphicOrderAt L (1 - starRingEnd ℂ s)
  /-- Functional equation: `L(s, σ)` has no poles in `Re s ≤ 0` (the dual is holomorphic on
  `Re s ≥ 1` and the reciprocal gamma factor is entire). -/
  order_nonneg_of_re_nonpos : ∀ s : ℂ, s.re ≤ 0 → 0 ≤ meromorphicOrderAt L s

/-- **The classical Artin input**, for every nontrivial irreducible representation of every
finite Galois group over `ℚ`. -/
def ClassicalArtinMeromorphy : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (σ : Representation ℂ (M ≃ₐ[ℚ] M) V),
    σ.IsIrreducible → (∃ g, σ g ≠ 1) → Nonempty (ClassicalArtinData σ)

section Data

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (M ≃ₐ[ℚ] M) V} (A : ClassicalArtinData σ)

theorem ClassicalArtinData.order_ne_top (s : ℂ) : meromorphicOrderAt A.L s ≠ ⊤ := by
  have h2 : meromorphicOrderAt A.L 2 ≠ ⊤ := by
    rw [A.order_eq_zero_of_one_le 2 (by norm_num)]; simp
  exact A.meromorphic.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 2) (mem_univ s) h2

omit [IsGalois ℚ M] [FiniteDimensional ℂ V] in
/-- The twisted Laplace coefficient is the Frobenius trace. -/
theorem sum_character_powerMassRe (p j : ℕ) :
    ∑ c, σ.character c * (powerMassRe (fun p c => frobeniusWeight M c p) p j c : ℂ) =
      frobTrace M σ p j := by
  simp_rw [ofReal_powerMassRe, mul_comm (σ.character _)]
  rw [Shtukas.Stage3d.powerMass_pair]
  rfl

variable {β : ℝ} (S : ShellUpper (M ≃ₐ[ℚ] M) β)
  (hsh : S.sh = fun p c => frobeniusWeight M c p) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
include A S hsh hβ hβ2

/-- **Section 6.** The Artin L-function has neither zeros nor poles in `1/2 < Re s < 1`
(Stage 3e `continuation_pole_free`). -/
theorem ClassicalArtinData.order_eq_zero_right_strip (hirr : σ.IsIrreducible)
    (hnt : ∃ g, σ g ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) (hs' : s.re < 1) :
    meromorphicOrderAt A.L s = 0 := by
  obtain ⟨Dbad, hDan, hDeq⟩ := A.logDeriv_series S.K
  set z := s - 1 / 2 with hzdef
  have hz : 0 < z.re := by simp [z]; linarith
  have hz' : z.re < 1 / 2 := by simp [z]; linarith
  have hzs : z + 1 / 2 = s := by simp [z]
  let Af : ℂ → ℂ := fun w => W β w * Dbad (1 / 2 + w)
  have hanA : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ Af w := fun w hw =>
    ((Shtukas.Stage3e.W_entire β).analyticAt w).mul
      ((hDan _ (by simp; linarith)).comp (by fun_prop))
  have hmA : MeromorphicOn Af {w | 0 < w.re} := fun w hw => (hanA w hw).meromorphicAt
  have hmD : MeromorphicOn (shiftedNegLogDeriv A.L) {w | 0 < w.re} :=
    fun w _ => meromorphicAt_shiftedNegLogDeriv (A.meromorphic _ (mem_univ _))
  have hsum := sum_character_eq_zero σ hirr hnt
  have he : shiftedNegLogDeriv A.L =ᶠ[𝓝[≠] (1 : ℂ)]
      fun w => (Qsum σ.character (qfun β S.K S.sh) w + Af w) / W β w := by
    have hopen : {w : ℂ | 1 / 2 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hopen] with w hw
    have hw' : 1 / 2 < w.re := hw
    have hs1 : 1 < (1 / 2 + w).re := by simp; linarith
    rw [S.Qsum_q hβ hβ2 _ hw', hsum, zero_mul, zero_mul, sub_zero]
    have hc : (fun p j => ∑ c, σ.character c * (powerMassRe S.sh p j c : ℂ)) =
        frobTrace M σ := by
      funext p j; rw [hsh]; exact sum_character_powerMassRe p j
    rw [hc]
    have hW := W_ne_zero_of_half_lt hβ hw'
    have hL := hDeq _ hs1
    simp only [shiftedNegLogDeriv, logDeriv_apply, Af]
    rw [show w + 1 / 2 = 1 / 2 + w by ring, ← neg_div, hL]
    field_simp
  have hord := Shtukas.Stage3e.continuation_pole_free (χ := σ.character)
    (fun c => measurable_qfun β S.K S.sh c) (fun c v hv => S.integrable_damp_q_pos hβ hβ2 c hv)
    hβ hmD hmA (p := 1) (by norm_num) he hz hz' (hanA z hz)
  rw [meromorphicOrderAt_shiftedNegLogDeriv, hzs] at hord
  exact order_eq_zero_of_logDeriv (A.order_ne_top s) hord

/-- **Section 6 with reflection.** Off the critical line, `L(s, σ)` has neither zeros nor
poles in `Re s > 0` (Stage 3e `reflected_location` pattern via `order_reflect`). -/
theorem ClassicalArtinData.order_eq_zero_of_re_ne_half (hirr : σ.IsIrreducible)
    (hnt : ∃ g, σ g ≠ 1) {s : ℂ} (hs : 0 < s.re) (hs' : s.re ≠ 1 / 2) :
    meromorphicOrderAt A.L s = 0 := by
  rcases lt_or_gt_of_ne hs' with hlt | hgt
  · rw [A.order_reflect s hs (by linarith)]
    exact A.order_eq_zero_right_strip S hsh hβ hβ2 hirr hnt (by simp; linarith)
      (by simp; linarith)
  · rcases lt_or_ge s.re 1 with h1 | h1
    · exact A.order_eq_zero_right_strip S hsh hβ hβ2 hirr hnt hgt h1
    · exact A.order_eq_zero_of_one_le s h1

end Data

section Assembly

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (M ≃ₐ[ℚ] M) V} (A : ClassicalArtinData σ)

/-- **Assembly.** Nonnegative orders everywhere and order zero off the critical line in
`Re s > 0` give the regularized product with an entire function whose zeros in `Re s > 0`
lie on the critical line. -/
theorem ClassicalArtinData.regularizedProduct (hirr : σ.IsIrreducible) (hnt : ∃ g, σ g ≠ 1)
    (hord : ∀ s : ℂ, 0 ≤ meromorphicOrderAt A.L s)
    (hzero : ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → meromorphicOrderAt A.L s = 0)
    {Z : (ℂ → ℂ) → Prop}
    (hZ : ∀ f : ℂ → ℂ, Differentiable ℂ f → Shtukas.Stage3g.ZerosOnCriticalLine f → Z f) :
    RegularizedProduct Z σ := by
  rw [Shtukas.Stage3g.regularizedProduct_iff]
  set f := toMeromorphicNFOn A.L univ with hfdef
  have hNF : MeromorphicNFOn f univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hordf : ∀ s, meromorphicOrderAt f s = meromorphicOrderAt A.L s := fun s =>
    meromorphicOrderAt_toMeromorphicNFOn A.meromorphic (mem_univ s)
  have han : ∀ s, AnalyticAt ℂ f s := fun s =>
    ((hNF (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt).mp ((hordf s).symm ▸ hord s)
  have hdiff : Differentiable ℂ f := fun s => (han s).differentiableAt
  have hval : ∀ s : ℂ, 1 < s.re → f s = A.L s := by
    intro s hs
    rw [hfdef, toMeromorphicNFOn_eq_toMeromorphicNFAt A.meromorphic (mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (A.analytic_of_one_lt s hs).meromorphicNFAt]
  refine ⟨f, hdiff, hZ f hdiff ?_, fun s hs => ?_⟩
  · intro s hs h0
    by_contra hne
    have h := hzero s hs hne
    rw [← hordf] at h
    exact ((hNF (mem_univ s)).meromorphicOrderAt_eq_zero_iff.mp h) h0
  · rw [Shtukas.Stage3g.finrank_invariants_eq_zero_of_isIrreducible hirr hnt, pow_zero,
      div_one, hval s hs]
    exact A.euler s hs

/-- The orders needed by the assembly, from Section 6 and nonnegativity on the critical line. -/
theorem ClassicalArtinData.order_nonneg_of_line {β : ℝ} (S : ShellUpper (M ≃ₐ[ℚ] M) β)
    (hsh : S.sh = fun p c => frobeniusWeight M c p) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
    (hirr : σ.IsIrreducible) (hnt : ∃ g, σ g ≠ 1)
    (hline : ∀ γ : ℝ, 0 ≤ meromorphicOrderAt A.L (1 / 2 + γ * Complex.I)) (s : ℂ) :
    0 ≤ meromorphicOrderAt A.L s := by
  rcases le_or_gt s.re 0 with h0 | h0
  · exact A.order_nonneg_of_re_nonpos s h0
  · by_cases hh : s.re = 1 / 2
    · have hs : s = 1 / 2 + (s.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hh]
      rw [hs]; exact hline s.im
    · rw [A.order_eq_zero_of_re_ne_half S hsh hβ hβ2 hirr hnt h0 hh]

end Assembly

end Shtukas.Stage3h
