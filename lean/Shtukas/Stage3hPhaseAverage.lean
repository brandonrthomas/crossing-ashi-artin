module

public import Shtukas.Stage3hLaplaceTools

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The two-phase Route A weights

`g^ω_τ(u) = 1_{[0,Y]}(u) h_ε(u) (1 + Re(ω ψ(τ) e^{iγu}))` for `ω ∈ {1, i}` and a mean-zero
twist `ψ` with `‖ψ‖ ≤ 1`. Averaging the two phases (Stage 3d `two_phase`) leaves
`h_ε(u) h_ε(u') (N + Re(λ_c e^{iγ(u-u')})/2)` against `J_c^+(u - u')`, where
`λ_c = ∑_τ ψ(τ) conj ψ(cτ)`.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology ComplexConjugate
open Shtukas.Tier1
open Shtukas.Stage3e (harm G₀ ray Lap damp Qsum J weight centered)

/-- The unimodular phase `e^{iγx}`. -/
def ephase (γ x : ℝ) : ℂ := Complex.exp (↑(γ * x) * Complex.I)

theorem norm_ephase (γ x : ℝ) : ‖ephase γ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ephase_mul_conj (γ a b : ℝ) : ephase γ a * conj (ephase γ b) = ephase γ (a - b) := by
  unfold ephase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem measurable_ephase (γ : ℝ) : Measurable (ephase γ) := by
  unfold ephase; fun_prop

section Weights

variable {G : Type} [Group G] [Fintype G]

/-- **Route A phase weights.** -/
def phaseW (Y ε γ : ℝ) (ψ : G → ℂ) (ω : ℂ) (τ : G) (u : ℝ) : ℝ :=
  (Icc 0 Y).indicator (fun u => harm ε u * (1 + (ω * (ψ τ * ephase γ u)).re)) u

/-- The truncated harmonic profile `1_{[0,Y]} h_ε`. -/
def hY (Y ε : ℝ) (u : ℝ) : ℝ := (Icc 0 Y).indicator (harm ε) u

omit [Group G] [Fintype G] in
theorem abs_re_phase_le {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {ω : ℂ} (hω : ‖ω‖ ≤ 1) (γ : ℝ)
    (τ : G) (u : ℝ) : |(ω * (ψ τ * ephase γ u)).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_ephase, mul_one]
  calc ‖ω‖ * ‖ψ τ‖ ≤ 1 * 1 := mul_le_mul hω (hψ τ) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

omit [Group G] [Fintype G] in
theorem phaseW_admissible {Y ε γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {ω : ℂ}
    (hω : ‖ω‖ ≤ 1) (τ : G) : ConvAdmissible Y ε (phaseW Y ε γ ψ ω τ) where
  meas := by
    unfold phaseW
    refine Measurable.indicator ?_ measurableSet_Icc
    have := measurable_ephase γ
    unfold harm
    fun_prop
  nonneg := fun u => by
    unfold phaseW
    refine indicator_nonneg (fun v (hv : v ∈ Icc 0 Y) => mul_nonneg (harm_nonneg _ _ hv.1) ?_) u
    linarith [(abs_le.mp (abs_re_phase_le hψ hω γ τ v)).1]
  supp := fun u hu => by unfold phaseW; rw [indicator_of_notMem hu]
  le_harm := fun u hu0 => by
    unfold phaseW
    by_cases hu : u ∈ Icc 0 Y
    · rw [indicator_of_mem hu]
      have h := (abs_le.mp (abs_re_phase_le hψ hω γ τ u)).2
      have hh := harm_nonneg ε u hu0
      nlinarith
    · rw [indicator_of_notMem hu]; linarith [harm_nonneg ε u hu0]

omit [Group G] in
/-- The two-phase identity summed over the labels. -/
theorem phase_sum (A B : G → ℂ) (hA : ∑ τ, A τ = 0) (hB : ∑ τ, B τ = 0) :
    (∑ τ, (1 + (1 * A τ).re) * (1 + (1 * B τ).re) +
      ∑ τ, (1 + (Complex.I * A τ).re) * (1 + (Complex.I * B τ).re)) / 2 =
      Fintype.card G + (∑ τ, A τ * conj (B τ)).re / 2 := by
  have hp : ∀ τ, (1 + (1 * A τ).re) * (1 + (1 * B τ).re) +
      (1 + (Complex.I * A τ).re) * (1 + (Complex.I * B τ).re) =
      2 + (A τ).re + (Complex.I * A τ).re + (B τ).re + (Complex.I * B τ).re +
        (A τ * conj (B τ)).re := fun τ => by
    have := Shtukas.Stage3d.two_phase (A τ) (B τ)
    simp only [one_mul]
    linear_combination 2 * this
  have s1 : ∑ τ, (A τ).re = 0 := by rw [← Complex.re_sum, hA, Complex.zero_re]
  have s2 : ∑ τ, (Complex.I * A τ).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hA, mul_zero, Complex.zero_re]
  have s3 : ∑ τ, (B τ).re = 0 := by rw [← Complex.re_sum, hB, Complex.zero_re]
  have s4 : ∑ τ, (Complex.I * B τ).re = 0 := by
    rw [← Complex.re_sum, ← Finset.mul_sum, hB, mul_zero, Complex.zero_re]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun τ _ => hp τ]
  simp only [Finset.sum_add_distrib, s1, s2, s3, s4, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Complex.re_sum]
  ring

/-- **Pointwise phase average.** -/
theorem phaseW_average {Y ε γ : ℝ} {ψ : G → ℂ} (hψ0 : ∑ τ, ψ τ = 0) (c : G) (a b : ℝ) :
    (∑ τ, phaseW Y ε γ ψ 1 τ a * phaseW Y ε γ ψ 1 (c * τ) b +
      ∑ τ, phaseW Y ε γ ψ Complex.I τ a * phaseW Y ε γ ψ Complex.I (c * τ) b) / 2 =
      hY Y ε a * hY Y ε b * (Fintype.card G +
        ((∑ τ, ψ τ * conj (ψ (c * τ))) * ephase γ (a - b)).re / 2) := by
  by_cases ha : a ∈ Icc 0 Y
  · by_cases hb : b ∈ Icc 0 Y
    · unfold phaseW hY
      simp only [indicator_of_mem ha, indicator_of_mem hb]
      have e : ∀ ω : ℂ, ∑ τ, harm ε a * (1 + (ω * (ψ τ * ephase γ a)).re) *
          (harm ε b * (1 + (ω * (ψ (c * τ) * ephase γ b)).re)) =
          harm ε a * harm ε b * ∑ τ, (1 + (ω * (ψ τ * ephase γ a)).re) *
            (1 + (ω * (ψ (c * τ) * ephase γ b)).re) := fun ω => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
      rw [e, e, ← mul_add, mul_div_assoc]
      congr 1
      have hA : ∑ τ, ψ τ * ephase γ a = 0 := by rw [← Finset.sum_mul, hψ0, zero_mul]
      have hB : ∑ τ, ψ (c * τ) * ephase γ b = 0 := by
        rw [← Finset.sum_mul, show ∑ τ, ψ (c * τ) = ∑ τ, ψ τ from Equiv.sum_comp (Equiv.mulLeft c) ψ,
          hψ0, zero_mul]
      rw [phase_sum _ _ hA hB]
      congr 3
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← ephase_mul_conj, map_mul]
      ring
    · have h0 : ∀ ω τ, phaseW Y ε γ ψ ω τ b = 0 := fun ω τ => by
        unfold phaseW; rw [indicator_of_notMem hb]
      simp [h0, hY, indicator_of_notMem hb]
  · have h0 : ∀ ω τ, phaseW Y ε γ ψ ω τ a = 0 := fun ω τ => by
      unfold phaseW; rw [indicator_of_notMem ha]
    simp [h0, hY, indicator_of_notMem ha]

end Weights

section Integrated

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- `Φ(x) = ∑_c J_c^+(x) (N + Re(λ_c e^{iγx})/2)`. -/
def phiFun (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (lam : G → ℂ) (γ x : ℝ) : ℝ :=
  ∑ c, Jpos β K sh c x * (Fintype.card G + (lam c * ephase γ x).re / 2)

omit [DecidableEq G] in
theorem measurable_phiFun (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (lam : G → ℂ) (γ : ℝ) :
    Measurable (phiFun β K sh lam γ) := by
  unfold phiFun
  have := measurable_ephase γ
  refine Finset.measurable_sum _ fun c _ => (measurable_Jpos β K sh c).mul ?_
  fun_prop

omit [DecidableEq G] in
theorem abs_Jpos_le {β : ℝ} (K : ℕ) {sh : ℕ → G → ℝ} (hsh : ∀ p j c, |powerMassRe sh p j c| ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (c : G) {Y x : ℝ} (hx : x ∈ Icc (-Y) Y) :
    |Jpos β K sh c x| ≤ (∑ p ∈ Finset.range (Pw Y), ∑ _j ∈ Finset.range (Jw Y), Real.log p) +
      2 * (|B0 β / Fintype.card G| * Real.exp (Y / 2)) := by
  have hS0 : 0 ≤ ∑ p ∈ Finset.range (Pw Y), ∑ _j ∈ Finset.range (Jw Y), Real.log p :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun _ _ => log_nonneg_nat p
  unfold Jpos
  split_ifs
  · unfold Jfun centered qfun
    have hS := abs_primeSum_le hβ K (fun p j => hsh p j c) (x := x) (P := Pw Y) (J := Jw Y)
      (by linarith [log_Pw Y, hx.2]) (by linarith [Jw_spec Y, hx.2])
    have e1 : Real.exp (x / 2) ≤ Real.exp (Y / 2) := Real.exp_le_exp.mpr (by linarith [hx.2])
    have e2 : Real.exp (-x / 2) ≤ Real.exp (Y / 2) := Real.exp_le_exp.mpr (by linarith [hx.1])
    have hb := abs_nonneg (B0 β / Fintype.card G)
    have t1 : |B0 β / Fintype.card G * Real.exp (x / 2)| ≤
        |B0 β / Fintype.card G| * Real.exp (Y / 2) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_left e1 hb
    have t2 : |B0 β / Fintype.card G * Real.exp (-x / 2)| ≤
        |B0 β / Fintype.card G| * Real.exp (Y / 2) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul_of_nonneg_left e2 hb
    calc _ ≤ |primeSum β K (fun p j => powerMassRe sh p j c) x -
          B0 β / Fintype.card G * Real.exp (x / 2)| +
          |B0 β / Fintype.card G * Real.exp (-x / 2)| := abs_sub _ _
      _ ≤ |primeSum β K (fun p j => powerMassRe sh p j c) x| +
          |B0 β / Fintype.card G * Real.exp (x / 2)| +
          |B0 β / Fintype.card G * Real.exp (-x / 2)| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  · rw [abs_zero]; positivity

variable {β Y ε γ : ℝ} {K : ℕ} {sh : ℕ → G → ℝ}

/-- **The phase-averaged centered read.** -/
theorem average_corr (hsh : ∀ p j c, |powerMassRe sh p j c| ≤ 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hβ2 : β ≤ 1 / 2) (hε : 0 ≤ ε) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hψ0 : ∑ τ, ψ τ = 0) :
    ((primePowerCorr sh K (fun τ => convF β Y (phaseW Y ε γ ψ 1 τ)) -
        uniformBaseline (fun τ => convF β Y (phaseW Y ε γ ψ 1 τ))) +
      (primePowerCorr sh K (fun τ => convF β Y (phaseW Y ε γ ψ Complex.I τ)) -
        uniformBaseline (fun τ => convF β Y (phaseW Y ε γ ψ Complex.I τ)))) / 2 =
      ∫ z : ℝ × ℝ, hY Y ε z.1 * hY Y ε z.2 *
        phiFun β K sh (fun c => ∑ τ, ψ τ * conj (ψ (c * τ))) γ (z.1 - z.2) := by
  have hadm : ∀ ω : ℂ, ‖ω‖ ≤ 1 → ∀ τ, ConvAdmissible Y ε (phaseW Y ε γ ψ ω τ) :=
    fun ω hω τ => phaseW_admissible hψ hω τ
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hI : ‖Complex.I‖ ≤ 1 := by simp
  have hint : ∀ ω : ℂ, ‖ω‖ ≤ 1 → Integrable fun z : ℝ × ℝ => ∑ c, ∑ τ,
      phaseW Y ε γ ψ ω τ z.1 * phaseW Y ε γ ψ ω (c * τ) z.2 * Jpos β K sh c (z.1 - z.2) :=
    fun ω hω => integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun τ _ =>
      integrable_gg (hadm ω hω) hε τ (c * τ)
        ((measurable_Jpos β K sh c).comp (measurable_fst.sub measurable_snd))
        fun z hz => abs_Jpos_le K hsh hβ hβ1 c (Y := Y)
          ⟨by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩
  rw [corr_sub_baseline_convF (hadm 1 h1) hε hβ hβ1 sh K hsh hβ2,
    corr_sub_baseline_convF (hadm Complex.I hI) hε hβ hβ1 sh K hsh hβ2,
    ← integral_add (hint 1 h1) (hint Complex.I hI), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  unfold phiFun
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e := phaseW_average (Y := Y) (ε := ε) (γ := γ) hψ0 c z.1 z.2
  simp only [← Finset.sum_mul]
  rw [← add_mul, mul_div_right_comm, e]
  ring

/-- The shell bound for a Route A profile. -/
theorem shell_convF {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (T : ℝ) (Lmax : ℕ) (P : ShellProfile (G := G) T Lmax),
      primePowerCorr sh K P.F - uniformBaseline P.F ≤
        C * ∑ ℓ ∈ Finset.range Lmax, (1 + (ℓ : ℝ)) * (P.A ℓ) ^ 2)
    {g : G → ℝ → ℝ} (hg : ∀ τ, ConvAdmissible Y ε (g τ)) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hβ1 : β < 1) :
    primePowerCorr sh K (fun τ => convF β Y (g τ)) - uniformBaseline (fun τ => convF β Y (g τ)) ≤
      C * (2304 * (1 + G₀ ε)) := by
  have h := hS _ _ (convProfile g hg hε hε' hβ1)
  rw [convProfile_F, convProfile_A] at h
  exact h.trans (mul_le_mul_of_nonneg_left (convProfile_majorant hε _) hC)

/-- **The truncated Route A inequality.** -/
theorem average_le {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (T : ℝ) (Lmax : ℕ) (P : ShellProfile (G := G) T Lmax),
      primePowerCorr sh K P.F - uniformBaseline P.F ≤
        C * ∑ ℓ ∈ Finset.range Lmax, (1 + (ℓ : ℝ)) * (P.A ℓ) ^ 2)
    (hsh : ∀ p j c, |powerMassRe sh p j c| ≤ 1) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hψ0 : ∑ τ, ψ τ = 0) :
    ∫ z : ℝ × ℝ, hY Y ε z.1 * hY Y ε z.2 *
        phiFun β K sh (fun c => ∑ τ, ψ τ * conj (ψ (c * τ))) γ (z.1 - z.2) ≤
      C * (2304 * (1 + G₀ ε)) := by
  have hβ1 : β < 1 := by linarith
  rw [← average_corr hsh hβ hβ1 hβ2 hε.le hψ hψ0]
  have h1 := shell_convF hC hS (fun τ => phaseW_admissible (Y := Y) (ε := ε) (γ := γ) hψ
    (ω := 1) (by simp) τ) hε hε' hβ1
  have hI := shell_convF hC hS (fun τ => phaseW_admissible (Y := Y) (ε := ε) (γ := γ) hψ
    (ω := Complex.I) (by simp) τ) hε hε' hβ1
  linarith

end Integrated

end Shtukas.Stage3h
