module

public import Shtukas.Stage3hTwoBump

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Landau step of Section 6

For labels `c` put `q_c(x) = S_c(x) - (B₀/N) e^{x/2}` with `S_c` the delayed prime sum with the
Frobenius power masses at `c`, and `U(x) = ∑_c (C (1 + x) - q_c(x))`. From the one-sided bound
`q_c ≤ C (1 + x)` the function `U` is nonnegative; its Laplace transform is the rational germ of
Stage 3e (`landau_rational`), so every `U`, `q_c` and `J_c = q_c - (B₀/N) e^{-x/2}` has an
absolutely convergent damped Laplace integral at every positive parameter.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Tier1
open Shtukas.Stage3e (W window ray Lap damp Qsum centered)

/-! ### Laplace plumbing -/

section Plumbing

/-- Absolute integrability of the Laplace integrand at `z`. -/
def LapInt (f : ℝ → ℝ) (z : ℂ) : Prop :=
  Integrable (fun x : ℝ => (f x : ℂ) * Complex.exp (-z * x)) ray

theorem lapInt_of_damp {f : ℝ → ℝ} (hm : Measurable f) {z : ℂ}
    (hi : Integrable (damp f z.re) ray) : LapInt f z :=
  Shtukas.Stage3e.Lap_int hm hi

theorem Lap_add {f g : ℝ → ℝ} {z : ℂ} (hf : LapInt f z) (hg : LapInt g z) :
    Lap (fun x => f x + g x) z = Lap f z + Lap g z := by
  unfold Lap
  rw [← integral_add hf hg]
  congr 1; funext x; push_cast; ring

theorem Lap_sub {f g : ℝ → ℝ} {z : ℂ} (hf : LapInt f z) (hg : LapInt g z) :
    Lap (fun x => f x - g x) z = Lap f z - Lap g z := by
  unfold Lap
  rw [← integral_sub hf hg]
  congr 1; funext x; push_cast; ring

theorem Lap_const_mul (a : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    Lap (fun x => a * f x) z = a * Lap f z := by
  unfold Lap
  rw [← integral_const_mul]
  congr 1; funext x; push_cast; ring

theorem LapInt.const_mul {f : ℝ → ℝ} {z : ℂ} (hf : LapInt f z) (a : ℝ) :
    LapInt (fun x => a * f x) z := by
  unfold LapInt at hf ⊢
  refine (hf.const_mul (a : ℂ)).congr (ae_of_all _ fun x => ?_)
  push_cast; ring

theorem LapInt.add {f g : ℝ → ℝ} {z : ℂ} (hf : LapInt f z) (hg : LapInt g z) :
    LapInt (fun x => f x + g x) z := by
  unfold LapInt at hf hg ⊢
  refine (hf.add hg).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]; push_cast; ring

theorem LapInt.sub {f g : ℝ → ℝ} {z : ℂ} (hf : LapInt f z) (hg : LapInt g z) :
    LapInt (fun x => f x - g x) z := by
  unfold LapInt at hf hg ⊢
  refine (hf.sub hg).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply]; push_cast; ring

theorem Lap_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {z : ℂ}
    (h : ∀ i ∈ s, LapInt (f i) z) :
    Lap (fun x => ∑ i ∈ s, f i x) z = ∑ i ∈ s, Lap (f i) z := by
  unfold Lap
  rw [← integral_finsetSum s h]
  congr 1; funext x; push_cast; rw [Finset.sum_mul]

theorem LapInt.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {z : ℂ}
    (h : ∀ i ∈ s, LapInt (f i) z) : LapInt (fun x => ∑ i ∈ s, f i x) z := by
  unfold LapInt at h ⊢
  refine (integrable_finsetSum s h).congr (ae_of_all _ fun x => ?_)
  push_cast; rw [Finset.sum_mul]

theorem damp_add (f g : ℝ → ℝ) (v : ℝ) :
    damp (fun x => f x + g x) v = fun x => damp f v x + damp g v x := by
  funext x; unfold damp; ring

theorem damp_sub (f g : ℝ → ℝ) (v : ℝ) :
    damp (fun x => f x - g x) v = fun x => damp f v x - damp g v x := by
  funext x; unfold damp; ring

theorem damp_const_mul (a : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    damp (fun x => a * f x) v = fun x => a * damp f v x := by
  funext x; unfold damp; ring

theorem damp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (v : ℝ) :
    damp (fun x => ∑ i ∈ s, f i x) v = fun x => ∑ i ∈ s, damp (f i) v x := by
  funext x; unfold damp; rw [Finset.sum_mul]

theorem integrable_damp_zero (v : ℝ) : Integrable (damp (fun _ => (0 : ℝ)) v) ray := by
  have : damp (fun _ => (0 : ℝ)) v = fun _ => 0 := by funext x; simp [damp]
  rw [this]; exact integrable_zero _ _ _

/-- The linear majorant `1 + x` has a damped Laplace integral at every positive parameter. -/
theorem integrable_damp_one_add {v : ℝ} (hv : 0 < v) :
    Integrable (damp (fun x => 1 + x) v) ray :=
  Shtukas.Stage3e.abs_laplace (U := fun _ => 0) (C := 1) (by fun_prop)
    (fun x hx => by rw [abs_of_nonneg (by linarith)]; linarith)
    (fun v _ => integrable_damp_zero v) hv

theorem integrable_damp_exp_half {v : ℝ} (hv : 1 / 2 < v) :
    Integrable (damp (fun x => Real.exp (x / 2)) v) ray := by
  have h := integrableOn_exp_mul_Ioi (show 1 / 2 - v < 0 by linarith) 0
  refine (h : Integrable _ ray).congr (ae_of_all _ fun x => ?_)
  simp only [damp, ← Real.exp_add]
  congr 1; ring

theorem integrable_damp_exp_neg_half {v : ℝ} (hv : -(1 / 2) < v) :
    Integrable (damp (fun x => Real.exp (-x / 2)) v) ray := by
  have h := integrableOn_exp_mul_Ioi (show -(1 / 2) - v < 0 by linarith) 0
  refine (h : Integrable _ ray).congr (ae_of_all _ fun x => ?_)
  simp only [damp, ← Real.exp_add]
  congr 1; ring

theorem Lap_exp_half {z : ℂ} (hz : 1 / 2 < z.re) :
    Lap (fun x => Real.exp (x / 2)) z = 1 / (z - 1 / 2) := by
  unfold Lap
  have h : ∀ x : ℝ, ((Real.exp (x / 2) : ℝ) : ℂ) * Complex.exp (-z * x) =
      Complex.exp ((1 / 2 - z) * x) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [h]
  have hre : (1 / 2 - z).re < 0 := by simp; linarith
  have hne : (1 / 2 - z) ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  rw [integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div, ← div_neg, neg_sub]

theorem Lap_exp_neg_half {z : ℂ} (hz : -(1 / 2) < z.re) :
    Lap (fun x => Real.exp (-x / 2)) z = 1 / (z + 1 / 2) := by
  unfold Lap
  have h : ∀ x : ℝ, ((Real.exp (-x / 2) : ℝ) : ℂ) * Complex.exp (-z * x) =
      Complex.exp ((-(1 / 2) - z) * x) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [h]
  have hre : (-(1 / 2) - z).re < 0 := by simp; linarith
  have hne : (-(1 / 2) - z) ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  rw [integral_exp_mul_complex_Ioi hre 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div, ← div_neg]
  congr 1; ring

end Plumbing

/-! ### Coefficient congruences -/

section Congr

theorem ppSeries_congr {K : ℕ} {a b : ℕ → ℕ → ℂ}
    (h : ∀ p j, p.Prime → K < p → 1 ≤ j → a p j = b p j) (s : ℂ) :
    ppSeries K a s = ppSeries K b s := by
  unfold ppSeries
  refine tsum_congr fun pj => ?_
  split_ifs with hc
  · rw [h _ _ hc.1 hc.2.1 hc.2.2]
  · rfl

theorem primeSum_congr {β : ℝ} {K : ℕ} {a b : ℕ → ℕ → ℝ}
    (h : ∀ p j, p.Prime → K < p → 1 ≤ j → a p j = b p j) (x : ℝ) :
    primeSum β K a x = primeSum β K b x := by
  unfold primeSum
  refine tsum_congr fun pj => ?_
  split_ifs with hc
  · rw [h _ _ hc.1 hc.2.1 hc.2.2]
  · rfl

end Congr

/-! ### The functions `q_c`, `J_c` and `U` -/

section Functions

variable {G : Type} [Group G] [Fintype G]

/-- `B₀ = W(1/2) = β (1 - e^{-β})`. -/
def B0 (β : ℝ) : ℝ := β * (1 - Real.exp (-β))

/-- `q_c(x) = S_c(x) - (B₀/N) e^{x/2}`. -/
def qfun (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (c : G) (x : ℝ) : ℝ :=
  primeSum β K (fun p j => powerMassRe sh p j c) x - B0 β / Fintype.card G * Real.exp (x / 2)

/-- `J_c = q_c - (B₀/N) e^{-x/2}`, Stage 3e's `centered`. -/
def Jfun (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (c : G) : ℝ → ℝ :=
  centered (qfun β K sh c) (B0 β / Fintype.card G)

/-- `U(x) = ∑_c (C (1 + x) - q_c(x))`. -/
def Ufun (C β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (x : ℝ) : ℝ :=
  ∑ c : G, (C * (1 + x) - qfun β K sh c x)

theorem B0_pos {β : ℝ} (hβ : 0 < β) : 0 < B0 β :=
  mul_pos hβ (by linarith [Real.exp_lt_one_iff.mpr (show -β < 0 by linarith)])

theorem B0_eq_W (β : ℝ) : ((B0 β : ℝ) : ℂ) = W β (1 / 2) := by
  rw [(Shtukas.Stage3e.W_half β).1, B0]
  push_cast; rfl

theorem measurable_qfun (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (c : G) :
    Measurable (qfun β K sh c) :=
  (measurable_primeSum _).sub (measurable_const.mul (by fun_prop))

theorem measurable_Jfun (β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) (c : G) :
    Measurable (Jfun β K sh c) := by
  unfold Jfun centered
  exact (measurable_qfun β K sh c).sub (measurable_const.mul (by fun_prop))

theorem measurable_Ufun (C β : ℝ) (K : ℕ) (sh : ℕ → G → ℝ) : Measurable (Ufun C β K sh) := by
  unfold Ufun
  exact Finset.measurable_sum _ fun c _ => (by fun_prop : Measurable fun x : ℝ => C * (1 + x)).sub
    (measurable_qfun β K sh c)

end Functions

/-! ### The data delivered by the shell bound -/

/-- The output of the two-bump argument for a finite group `G` with weights `sh`. -/
structure ShellUpper (G : Type) [Group G] [Fintype G] (β : ℝ) where
  K : ℕ
  sh : ℕ → G → ℝ
  C : ℝ
  C_nonneg : 0 ≤ C
  sh_nonneg : ∀ p d, 0 ≤ sh p d
  mass_le_one : ∀ p, ∑ d, sh p d ≤ 1
  mass_one : ∀ p, p.Prime → K < p → ∑ d, sh p d = 1
  upper : ∀ c x, 0 ≤ x → qfun β K sh c x ≤ C * (1 + x)

open Classical in
/-- **Section 6, the two-bump step.** The backward-shell bound gives `ShellUpper`. -/
def shellUpper_of_shell {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hS : BackwardShellBound L) {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) :
    ShellUpper (L ≃ₐ[ℚ] L) β where
  K := hS.choose
  sh := fun p c => Shtukas.Stage3g.frobeniusWeight L c p
  C := 144 * hS.choose_spec.2.choose + 3
  C_nonneg := by linarith [hS.choose_spec.2.choose_spec.1]
  sh_nonneg := fun p d => Shtukas.Stage3g.frobeniusWeight_nonneg d p
  mass_le_one := fun p => Shtukas.Stage3g.sum_frobeniusWeight_le_one p
  mass_one := hS.choose_spec.1
  upper := fun c x hx =>
    twoBump_bound hS.choose_spec.2.choose_spec.1 hS.choose_spec.2.choose_spec.2 hβ hβ2 c hx

section Upper

variable {G : Type} [Group G] [Fintype G] {β : ℝ} (S : ShellUpper G β)

include S in
theorem ShellUpper.powerMass_abs (p j : ℕ) (c : G) : |powerMassRe S.sh p j c| ≤ 1 := by
  rw [abs_of_nonneg (powerMassRe_nonneg S.sh_nonneg p j c)]
  exact powerMassRe_le_one S.sh_nonneg (S.mass_le_one p) j c

theorem ShellUpper.powerMass_norm (p j : ℕ) (c : G) :
    ‖(powerMassRe S.sh p j c : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact S.powerMass_abs p j c

theorem ShellUpper.U_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Ufun S.C β S.K S.sh x :=
  Finset.sum_nonneg fun c _ => by linarith [S.upper c x hx]

theorem ShellUpper.abs_q_le (c : G) (x : ℝ) (hx : 0 ≤ x) :
    |qfun β S.K S.sh c x| ≤ S.C * (1 + x) + Ufun S.C β S.K S.sh x := by
  have hU : S.C * (1 + x) - qfun β S.K S.sh c x ≤ Ufun S.C β S.K S.sh x :=
    Finset.single_le_sum (f := fun c => S.C * (1 + x) - qfun β S.K S.sh c x)
      (fun c _ => by linarith [S.upper c x hx]) (Finset.mem_univ c)
  have hU0 := S.U_nonneg x hx
  have hq := S.upper c x hx
  have hC := mul_nonneg S.C_nonneg (show 0 ≤ 1 + x by linarith)
  rw [abs_le]; constructor <;> linarith

variable (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
include hβ hβ2

theorem ShellUpper.integrable_damp_q (c : G) {v : ℝ} (hv : 1 / 2 < v) :
    Integrable (damp (qfun β S.K S.sh c) v) ray := by
  have h1 := integrable_damp_primeSum (K := S.K) hβ (by linarith [log_two_gt])
    (fun p j => S.powerMass_abs p j c) hv
  have h2 := (integrable_damp_exp_half hv).const_mul (B0 β / Fintype.card G)
  unfold qfun
  rw [damp_sub, damp_const_mul]
  exact h1.sub h2

theorem ShellUpper.Lap_q (c : G) {z : ℂ} (hz : 1 / 2 < z.re) :
    Lap (qfun β S.K S.sh c) z =
      W β z * ppSeries S.K (fun p j => (powerMassRe S.sh p j c : ℂ)) (1 / 2 + z) -
        (B0 β / Fintype.card G : ℝ) * (1 / (z - 1 / 2)) := by
  unfold qfun
  rw [Lap_sub (lapInt_of_damp (measurable_primeSum _) (integrable_damp_primeSum hβ
      (by linarith [log_two_gt]) (fun p j => S.powerMass_abs p j c) hz))
    ((lapInt_of_damp (by fun_prop) (integrable_damp_exp_half hz)).const_mul _),
    Lap_const_mul, Lap_exp_half hz,
    Lap_primeSum hβ (by linarith [log_two_gt]) (fun p j => S.powerMass_abs p j c) hz]

theorem ShellUpper.lapInt_q (c : G) {z : ℂ} (hz : 1 / 2 < z.re) :
    LapInt (qfun β S.K S.sh c) z :=
  lapInt_of_damp (measurable_qfun β S.K S.sh c) (S.integrable_damp_q hβ hβ2 c hz)

/-- The twisted Laplace sum of the `q_c` on the Euler half-plane. -/
theorem ShellUpper.Qsum_q (χ : G → ℂ) {z : ℂ} (hz : 1 / 2 < z.re) :
    Qsum χ (qfun β S.K S.sh) z =
      W β z * ppSeries S.K (fun p j => ∑ c, χ c * (powerMassRe S.sh p j c : ℂ)) (1 / 2 + z) -
        (∑ c, χ c) * (B0 β / Fintype.card G : ℝ) * (1 / (z - 1 / 2)) := by
  unfold Qsum
  simp_rw [S.Lap_q hβ hβ2 _ hz]
  have hs : 1 < (1 / 2 + z).re := by simp; linarith
  rw [← sum_ppSeries Finset.univ χ (fun c p j => S.powerMass_norm p j c) hs]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun c _ => by ring

theorem ShellUpper.integrable_damp_U_one :
    Integrable (damp (Ufun S.C β S.K S.sh) 1) ray := by
  unfold Ufun
  rw [damp_sum]
  refine integrable_finsetSum _ fun c _ => ?_
  rw [damp_sub, damp_const_mul]
  exact ((integrable_damp_one_add one_pos).const_mul S.C).sub
    (S.integrable_damp_q hβ hβ2 c (by norm_num))

theorem ShellUpper.Lap_U {z : ℂ} (hz : 1 / 2 < z.re) :
    Lap (Ufun S.C β S.K S.sh) z =
      (Fintype.card G * S.C : ℝ) * Lap (fun x => 1 + x) z -
        W β z * ppSeries S.K (fun _ _ => 1) (1 / 2 + z) + (B0 β : ℂ) * (1 / (z - 1 / 2)) := by
  have hz0 : 0 < z.re := by linarith
  have hl : LapInt (fun x => 1 + x) z :=
    lapInt_of_damp (by fun_prop) (integrable_damp_one_add hz0)
  unfold Ufun
  rw [Lap_sum _ _ fun c _ => (hl.const_mul S.C).sub (S.lapInt_q hβ hβ2 c hz)]
  simp_rw [Lap_sub (hl.const_mul S.C) (S.lapInt_q hβ hβ2 _ hz), Lap_const_mul]
  rw [Finset.sum_sub_distrib]
  have hQ := S.Qsum_q hβ hβ2 (fun _ => 1) hz
  unfold Qsum at hQ
  simp only [one_mul] at hQ
  rw [hQ, ppSeries_congr (b := fun _ _ => 1) (fun p j hp hK _ => by
    rw [← Complex.ofReal_sum, sum_powerMassRe, S.mass_one p hp hK, Complex.ofReal_one])]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  ring

/-- **Section 6, the Landau step.** `U` has a damped Laplace integral at every positive
parameter: Stage 3e `landau_abscissa_zero` applied to the continuation of `Lap U` through
`(s - 1) ζ(s)`, which is analytic on the positive reals by Stage 3e
`zeta_ne_zero_real_unit_interval` (the argument of Stage 3e `landau_rational`). -/
theorem ShellUpper.integrable_damp_U : ∀ t > 0, Integrable (damp (Ufun S.C β S.K S.sh) t) ray := by
  have hlin : ∀ t : ℝ, 0 < t → AnalyticAt ℂ (Lap fun x => 1 + x) t := fun t ht =>
    Shtukas.Stage3e.Lap_analytic (U := fun x => 1 + x) (s := 0) (by fun_prop)
      (fun x hx => by linarith) (fun v hv => integrable_damp_one_add hv) (by simpa using ht)
  set E : ℂ → ℂ := fun z => (Fintype.card G * S.C : ℝ) * Lap (fun x => 1 + x) z +
      W β z * smallPrimes S.K (1 / 2 + z) with hEdef
  have hE : ∀ t : ℝ, 0 < t → AnalyticAt ℂ E t := fun t ht => by
    refine (analyticAt_const.mul (hlin t ht)).add
      (((Shtukas.Stage3e.W_entire β).analyticAt _).mul ?_)
    exact (smallPrimes_analyticAt S.K (show 0 < (1 / 2 + (t : ℂ)).re by simp; linarith)).comp
      (by fun_prop)
  have he : Lap (Ufun S.C β S.K S.sh) =ᶠ[𝓝 ((2 : ℝ) : ℂ)] fun z => E z +
      W β z * (deriv riemannZeta (1 / 2 + z) / riemannZeta (1 / 2 + z)) +
        W β (1 / 2) / (z - 1 / 2) := by
    have hopen : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 ((2 : ℝ) : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with z hz
    have hs : 1 < (1 / 2 + z).re := by simp; linarith [show 1 / 2 < z.re from hz]
    have hζ := neg_logDeriv_zeta_eq S.K hs
    rw [S.Lap_U hβ hβ2 hz, ← B0_eq_W]
    have hp : ppSeries S.K (fun _ _ => 1) (1 / 2 + z) =
        -(deriv riemannZeta (1 / 2 + z) / riemannZeta (1 / 2 + z)) -
          smallPrimes S.K (1 / 2 + z) := by
      rw [← neg_div, hζ]; ring
    rw [hp, hEdef]
    ring
  let F : ℂ → ℂ := fun z => E z +
    W β z * (deriv riemannZeta₁ (1 / 2 + z) / riemannZeta₁ (1 / 2 + z)) - dslope (W β) (1 / 2) z
  have hz : ∀ {s : ℂ}, riemannZeta s ≠ 0 → riemannZeta₁ s ≠ 0 := by
    intro s h
    by_cases h1 : s = 1
    · rw [h1, riemannZeta₁_one]; exact one_ne_zero
    intro hh; apply h; rw [riemannZeta_eq_inv_sub_mul h1, hh, mul_zero]
  refine Shtukas.Stage3e.landau_abscissa_zero (measurable_Ufun _ _ _ _) S.U_nonneg one_pos
    (S.integrable_damp_U_one hβ hβ2) (F := F) ?_ (c := 2) (by norm_num) ?_
  · intro t ht
    have hn : riemannZeta₁ (1 / 2 + (t : ℂ)) ≠ 0 := by
      apply hz
      rw [show (1 / 2 + (t : ℂ)) = (↑(1 / 2 + t : ℝ) : ℂ) by push_cast; rfl]
      by_cases h : 1 / 2 + t < 1
      · exact Shtukas.Stage3e.zeta_ne_zero_real_unit_interval (by linarith) h
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h)
    have h1 := differentiable_riemannZeta₁.analyticAt (1 / 2 + (t : ℂ))
    have h2 := (h1.deriv.div h1 hn).comp
      (show AnalyticAt ℂ (fun z => 1 / 2 + z) (t : ℂ) by fun_prop)
    have hw := (Shtukas.Stage3e.W_entire β).analyticAt (t : ℂ)
    exact ((hE t ht).add (hw.mul h2)).sub (hw.dslope (1 / 2))
  · filter_upwards [he, Complex.continuous_re.continuousAt (lt_mem_nhds
      (show (1 : ℝ) / 2 < ((2 : ℝ) : ℂ).re by norm_num))] with z he' h
    change 1 / 2 < z.re at h
    have h1 : 1 < ((1 : ℂ) / 2 + z).re := by norm_num; linarith
    have h2 : (1 : ℂ) / 2 + z ≠ 1 := by intro e; rw [e] at h1; exact lt_irrefl _ h1
    have h3 : z ≠ 1 / 2 := by intro e; apply h2; rw [e]; ring
    have hn := hz (riemannZeta_ne_zero_of_one_lt_re h1)
    rw [he']
    simp only [F]
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add h2, riemannZeta_eq_inv_sub_mul h2,
      dslope_of_ne _ h3, slope_def_field, show (1 : ℂ) / 2 + z - 1 = z - 1 / 2 by ring]
    have := sub_ne_zero.mpr h3
    generalize (z - 1 / 2) = d at this ⊢
    generalize riemannZeta₁ (1 / 2 + z) = v at hn ⊢
    field_simp
    ring

theorem ShellUpper.integrable_damp_q_pos (c : G) {v : ℝ} (hv : 0 < v) :
    Integrable (damp (qfun β S.K S.sh c) v) ray :=
  Shtukas.Stage3e.abs_laplace (measurable_qfun β S.K S.sh c)
    (S.abs_q_le c) (S.integrable_damp_U hβ hβ2) hv

/-- **Section 6.** Every `J_c` has an absolutely convergent Laplace integral on `Re z > 0`
(Stage 3e `centered_int`). -/
theorem ShellUpper.integrable_damp_J (c : G) {v : ℝ} (hv : 0 < v) :
    Integrable (damp (Jfun β S.K S.sh c) v) ray :=
  Shtukas.Stage3e.centered_int (measurable_qfun β S.K S.sh c)
    (S.abs_q_le c) (S.integrable_damp_U hβ hβ2) _ hv

end Upper

end Shtukas.Stage3h
