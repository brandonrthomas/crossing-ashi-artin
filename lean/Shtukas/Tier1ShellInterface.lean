module

public import Shtukas.Stage3gArtinEulerFactors
public import Shtukas.Stage3gArtinHostBridge
public import Shtukas.Stage3dHarmonicPoleContradiction

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The shared backward-shell interface

The definitions `primePowerCorr`, `expMassPlus`, `expMassMinus`, `uniformBaseline`,
`ShellProfile` and `BackwardShellBound` of the shared Tier-1 interface.

Two call sites of the interface text are not type correct as written and are repaired
minimally (names, binders and the argument order `sh p c` of `primePowerCorr` are kept):

* `Stage3d.powerMass` takes a complex weight `G → ℂ`, so the power pushforward of the
  real weights `sh p` is `(powerMass (fun d => (sh p d : ℂ)) j c).re`
  (`powerMassRe_eq` shows it is the real sum `∑ d with d ^ j = c, sh p d`);
* `Stage3g.frobeniusWeight L` takes the group element first (`frobeniusWeight L c p`), so
  `BackwardShellBound` uses `sh := fun p c => frobeniusWeight L c p`.
-/

noncomputable section

namespace Shtukas.Tier1

open MeasureTheory Set

/-- The real power pushforward `∑_{d ^ j = c} sh p d` of the weights at `p`. -/
def powerMassRe {G : Type*} [Group G] [Fintype G] (sh : ℕ → G → ℝ) (p j : ℕ) (c : G) : ℝ :=
  (Shtukas.Stage3d.powerMass (fun d => (sh p d : ℂ)) j c).re

/-- Prime-power correlation for `F : G → ℝ → ℝ` with cutoff `K` and weights `sh`. -/
def primePowerCorr {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (sh : ℕ → G → ℝ) (K : ℕ) (F : G → ℝ → ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ K < p then
    ∑' j : ℕ, if 1 ≤ j then
      (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
        ∑ c : G, powerMassRe sh p j c *
          ∑ τ : G, ∫ t : ℝ, F τ t * F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
    else 0
  else 0

def expMassPlus {G : Type*} [Fintype G] (F : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ t : ℝ, Real.exp (t / 2) * F τ t

def expMassMinus {G : Type*} [Fintype G] (F : G → ℝ → ℝ) : ℝ :=
  ∑ τ : G, ∫ t : ℝ, Real.exp (-(t / 2)) * F τ t

def uniformBaseline {G : Type*} [Fintype G] (F : G → ℝ → ℝ) : ℝ :=
  expMassPlus F * expMassMinus F / (Fintype.card G : ℝ)

/-- Admissible compactly supported nonnegative piecewise-BV profile on `(T - Lmax, T]`
with unit-shell sup+variation majorants `A : ℕ → ℝ`. -/
structure ShellProfile {G : Type*} [Fintype G] (T : ℝ) (Lmax : ℕ) where
  F : G → ℝ → ℝ
  A : ℕ → ℝ
  nonneg : ∀ τ t, 0 ≤ F τ t
  support : ∀ τ t, t ∉ Set.Ioc (T - (Lmax : ℝ)) T → F τ t = 0
  measurable : ∀ τ, Measurable (F τ)
  right_cont : ∀ τ, ∀ t ∈ Set.Ioc (T - (Lmax : ℝ)) T,
    ContinuousWithinAt (F τ) (Set.Ici t) t
  A_nonneg : ∀ ℓ, 0 ≤ A ℓ
  shell_bound : ∀ τ, ∀ ℓ < Lmax,
    (∀ t ∈ Set.Ioc (T - (ℓ : ℝ) - 1) (T - (ℓ : ℝ)), F τ t ≤ A ℓ) ∧
    (∃ (evar : ℝ), 0 ≤ evar ∧
      eVariationOn (F τ) (Set.Ioc (T - (ℓ : ℝ) - 1) (T - (ℓ : ℝ))) ≤ ENNReal.ofReal evar ∧
      (∀ t ∈ Set.Ioc (T - (ℓ : ℝ) - 1) (T - (ℓ : ℝ)), F τ t + evar ≤ A ℓ))

open Classical in
/-- Eq. (1): backward-shell correlation inequality for `L/ℚ` with the Frobenius weights. -/
def BackwardShellBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ K : ℕ,
    (∀ p : ℕ, p.Prime → K < p →
      ∑ c : (L ≃ₐ[ℚ] L), Shtukas.Stage3g.frobeniusWeight L c p = 1) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ℝ) (Lmax : ℕ) (P : ShellProfile (G := L ≃ₐ[ℚ] L) T Lmax),
        primePowerCorr (fun p c => Shtukas.Stage3g.frobeniusWeight L c p) K P.F -
          uniformBaseline P.F
        ≤ C * ∑ ℓ ∈ Finset.range Lmax, (1 + (ℓ : ℝ)) * (P.A ℓ) ^ 2

/-! ### Basic facts -/

section Basic

variable {G : Type*} [Group G] [Fintype G]

open Classical in
/-- The repaired power mass is the real pushforward sum. -/
theorem powerMassRe_eq (sh : ℕ → G → ℝ) (p j : ℕ) (c : G) :
    powerMassRe sh p j c = ∑ d with d ^ j = c, sh p d := by
  unfold powerMassRe Shtukas.Stage3d.powerMass
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem ofReal_powerMassRe (sh : ℕ → G → ℝ) (p j : ℕ) (c : G) :
    (powerMassRe sh p j c : ℂ) = Shtukas.Stage3d.powerMass (fun d => (sh p d : ℂ)) j c := by
  classical
  rw [powerMassRe_eq]
  unfold Shtukas.Stage3d.powerMass
  push_cast
  congr 1

theorem powerMassRe_nonneg {sh : ℕ → G → ℝ} (hsh : ∀ p d, 0 ≤ sh p d) (p j : ℕ) (c : G) :
    0 ≤ powerMassRe sh p j c := by
  classical
  rw [powerMassRe_eq]
  exact Finset.sum_nonneg fun d _ => hsh p d

theorem sum_powerMassRe (sh : ℕ → G → ℝ) (p j : ℕ) :
    ∑ c, powerMassRe sh p j c = ∑ d, sh p d := by
  have h := Shtukas.Stage3d.powerMass_pair (fun d => (sh p d : ℂ)) (fun _ => 1) j
  simp only [mul_one] at h
  have h' := congrArg Complex.re h
  rw [Complex.re_sum, Complex.re_sum] at h'
  simpa [powerMassRe] using h'

theorem powerMassRe_le_one {sh : ℕ → G → ℝ} (hsh : ∀ p d, 0 ≤ sh p d)
    {p : ℕ} (hp : ∑ d, sh p d ≤ 1) (j : ℕ) (c : G) : powerMassRe sh p j c ≤ 1 := by
  calc powerMassRe sh p j c ≤ ∑ c, powerMassRe sh p j c :=
        Finset.single_le_sum (fun c _ => powerMassRe_nonneg hsh p j c) (Finset.mem_univ c)
    _ = ∑ d, sh p d := sum_powerMassRe sh p j
    _ ≤ 1 := hp

end Basic

/-! ### Finiteness of the prime-power correlation on a window -/

section Finite

variable {G : Type*} [Group G] [Fintype G]

omit [Group G] [Fintype G] in
/-- A translate correlation vanishes once the delay exceeds the window length. -/
theorem corr_eq_zero_of_window {F : G → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ τ t, t ∉ Set.Ioc a b → F τ t = 0) {v : ℝ} (hv : b - a ≤ v) (τ σ : G) :
    ∫ t : ℝ, F τ t * F σ (t + v) = 0 := by
  have : (fun t => F τ t * F σ (t + v)) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ Set.Ioc a b
    · rw [hF σ (t + v) (fun h => by linarith [ht.1, h.2]), mul_zero]
    · rw [hF τ t ht, zero_mul]
  rw [this, integral_zero]

variable [DecidableEq G]

omit [DecidableEq G] in
/-- The inner prime-power sum at a fixed prime, as a finite sum over `j < J`. -/
theorem inner_tsum_eq_finset {sh : ℕ → G → ℝ} {F : G → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ τ t, t ∉ Set.Ioc a b → F τ t = 0) {p : ℕ} (hp : p.Prime) {J : ℕ}
    (hJ : b - a ≤ (J : ℝ) * Real.log 2) :
    (∑' j : ℕ, if 1 ≤ j then
      (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
        ∑ c : G, powerMassRe sh p j c *
          ∑ τ : G, ∫ t : ℝ, F τ t * F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
    else 0) =
    ∑ j ∈ Finset.range J, if 1 ≤ j then
      (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
        ∑ c : G, powerMassRe sh p j c *
          ∑ τ : G, ∫ t : ℝ, F τ t * F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
    else 0 := by
  apply tsum_eq_sum
  intro j hj
  rw [Finset.mem_range, not_lt] at hj
  have hl2 : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hv : b - a ≤ (j : ℝ) * Real.log p :=
    hJ.trans (mul_le_mul (by exact_mod_cast hj) hl2 (Real.log_nonneg (by norm_num))
      (Nat.cast_nonneg j))
  split_ifs
  · simp [corr_eq_zero_of_window hF hv]
  · rfl

/-- **Finiteness.** On a window of length `b - a`, the prime-power correlation is a finite
sum over primes `p < P` and powers `j < J` as soon as `exp (b - a) < P` and
`b - a ≤ J log 2`. -/
theorem primePowerCorr_eq_finset {sh : ℕ → G → ℝ} {K : ℕ} {F : G → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ τ t, t ∉ Set.Ioc a b → F τ t = 0) {P J : ℕ} (hP : Real.exp (b - a) ≤ P)
    (hJ : b - a ≤ (J : ℝ) * Real.log 2) :
    primePowerCorr sh K F =
      ∑ p ∈ Finset.range P, if p.Prime ∧ K < p then
        ∑ j ∈ Finset.range J, if 1 ≤ j then
          (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
            ∑ c : G, powerMassRe sh p j c *
              ∑ τ : G, ∫ t : ℝ, F τ t * F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
        else 0
      else 0 := by
  unfold primePowerCorr
  rw [tsum_congr fun p => (show (if p.Prime ∧ K < p then
      ∑' j : ℕ, if 1 ≤ j then
        (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
          ∑ c : G, powerMassRe sh p j c *
            ∑ τ : G, ∫ t : ℝ, F τ t * F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
      else 0
    else 0) = (if p.Prime ∧ K < p then
      ∑ j ∈ Finset.range J, if 1 ≤ j then
        (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
          ∑ c : G, powerMassRe sh p j c *
            ∑ τ : G, ∫ t : ℝ, F τ t * F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
      else 0
    else 0) from by
      split_ifs with h
      · exact inner_tsum_eq_finset hF h.1 hJ
      · rfl)]
  apply tsum_eq_sum
  intro p hp
  rw [Finset.mem_range, not_lt] at hp
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hlog : b - a ≤ Real.log p := by
      rw [← Real.log_exp (b - a)]
      exact Real.log_le_log (Real.exp_pos _) (hP.trans (by exact_mod_cast hp))
    split_ifs with hj
    · have hv : b - a ≤ (j : ℝ) * Real.log p := by
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast h.1.one_lt.le)]
      simp [corr_eq_zero_of_window hF hv]
    · rfl
  · rfl

/-- The finiteness statement for an admissible shell profile. -/
theorem ShellProfile.primePowerCorr_eq_finset {T : ℝ} {Lmax : ℕ}
    (Pr : ShellProfile (G := G) T Lmax) (sh : ℕ → G → ℝ) (K : ℕ) {P J : ℕ}
    (hP : Real.exp Lmax ≤ P) (hJ : (Lmax : ℝ) ≤ (J : ℝ) * Real.log 2) :
    primePowerCorr sh K Pr.F =
      ∑ p ∈ Finset.range P, if p.Prime ∧ K < p then
        ∑ j ∈ Finset.range J, if 1 ≤ j then
          (Real.log (p : ℝ) / ((p : ℝ) ^ ((j : ℝ) / 2))) *
            ∑ c : G, powerMassRe sh p j c *
              ∑ τ : G, ∫ t : ℝ, Pr.F τ t * Pr.F (c * τ) (t + (j : ℝ) * Real.log (p : ℝ))
        else 0
      else 0 :=
  Shtukas.Tier1.primePowerCorr_eq_finset (a := T - Lmax) (b := T) Pr.support (by simpa using hP)
    (by simpa using hJ)

end Finite

end Shtukas.Tier1
