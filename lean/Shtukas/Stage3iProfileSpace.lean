module

public import Shtukas.Stage3iBVRandomizationToShell
public import Shtukas.Stage3eUnshiftedScalarCarry

@[expose] public section

/-!
# Admissible labelled profiles (Section 4.1)

Profiles are functions of a label and the log-frequency `t = log x`. With `dx/x = dt` and
`dx/x² = e^{-t} dt` the width, mass and squared mass of Section 4.1 read

`b(q) = ∑_g ∫ q(g,t) dt`, `r(q) = ∑_g ∫ q(g,t) e^{-t} dt`, `r(uv) = ∑_g ∫ u v e^{-t} dt`,

linear (bilinear) on the space `Adm G` of bounded measurable profiles with bounded support.
The marked intervals `[t₀, t₀ + β)` on one label and the binary Nyman–Beurling carry
`D_X(e^t)` lifted to all labels are admissible.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter

noncomputable section

section Adm

variable {G : Type*}

/-- Bounded measurable labelled profiles with bounded support. -/
def IsAdm (f : G → ℝ → ℝ) : Prop :=
  (∀ g, Measurable (f g)) ∧ (∃ M, ∀ g t, |f g t| ≤ M) ∧
    ∃ lo hi : ℝ, ∀ g t, t ∉ Icc lo hi → f g t = 0

theorem isAdm_zero : IsAdm (0 : G → ℝ → ℝ) :=
  ⟨fun _ => measurable_const, ⟨0, by simp⟩, ⟨0, 0, by simp⟩⟩

theorem IsAdm.add {f f' : G → ℝ → ℝ} (hf : IsAdm f) (hf' : IsAdm f') : IsAdm (f + f') := by
  obtain ⟨m, ⟨M, hM⟩, lo, hi, hs⟩ := hf
  obtain ⟨m', ⟨M', hM'⟩, lo', hi', hs'⟩ := hf'
  refine ⟨fun g => (m g).add (m' g), ⟨M + M', fun g t => ?_⟩, min lo lo', max hi hi', fun g t ht => ?_⟩
  · simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hM g t) (hM' g t))
  · simp only [Pi.add_apply]
    rw [hs g t (fun h => ht ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩),
      hs' g t (fun h => ht ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩), add_zero]

theorem IsAdm.smul {f : G → ℝ → ℝ} (hf : IsAdm f) (c : ℝ) : IsAdm (c • f) := by
  obtain ⟨m, ⟨M, hM⟩, lo, hi, hs⟩ := hf
  refine ⟨fun g => (m g).const_mul c, ⟨|c| * M, fun g t => ?_⟩, lo, hi, fun g t ht => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM g t) (abs_nonneg c)
  · simp only [Pi.smul_apply, smul_eq_mul, hs g t ht, mul_zero]

theorem IsAdm.mul {f f' : G → ℝ → ℝ} (hf : IsAdm f) (hf' : IsAdm f') :
    IsAdm (fun g t => f g t * f' g t) := by
  obtain ⟨m, ⟨M, hM⟩, lo, hi, hs⟩ := hf
  obtain ⟨m', ⟨M', hM'⟩, -, -, -⟩ := hf'
  refine ⟨fun g => (m g).mul (m' g), ⟨M * M', fun g t => ?_⟩, lo, hi, fun g t ht => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hM g t) (hM' g t) (abs_nonneg _) ((abs_nonneg _).trans (hM g t))
  · show f g t * f' g t = 0
    rw [hs g t ht, zero_mul]

/-- An admissible profile times a continuous weight is integrable. -/
theorem IsAdm.integrable_mul {f : G → ℝ → ℝ} (hf : IsAdm f) (g : G) {w : ℝ → ℝ}
    (hw : Continuous w) : Integrable fun t => f g t * w t := by
  obtain ⟨m, ⟨M, hM⟩, lo, hi, hs⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_bound_of_continuousOn
    hw.continuousOn
  refine integrable_of_bounded_support ((m g).mul hw.measurable) (M := M * max C 0) (lo := lo)
    (hi := hi) (fun t => ?_) (fun t ht => by rw [hs g t ht, zero_mul])
  by_cases ht : t ∈ Icc lo hi
  · rw [abs_mul]
    have h1 := hC t ht
    rw [Real.norm_eq_abs] at h1
    exact mul_le_mul (hM g t) (h1.trans (le_max_left _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hM g t))
  · rw [hs g t ht, zero_mul, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hM g 0)) (le_max_right _ _)

theorem IsAdm.integrable {f : G → ℝ → ℝ} (hf : IsAdm f) (g : G) : Integrable (f g) := by
  simpa using hf.integrable_mul g continuous_const (w := fun _ => (1 : ℝ))

theorem IsAdm.integrable_exp {f : G → ℝ → ℝ} (hf : IsAdm f) (g : G) :
    Integrable fun t => f g t * Real.exp (-t) :=
  hf.integrable_mul g (Real.continuous_exp.comp continuous_neg)

variable (G) in
/-- The space of admissible labelled profiles. -/
def Adm : Submodule ℝ (G → ℝ → ℝ) where
  carrier := {f | IsAdm f}
  zero_mem' := isAdm_zero
  add_mem' := fun ha hb => IsAdm.add ha hb
  smul_mem' := fun c _ hf => IsAdm.smul hf c

theorem adm_isAdm (f : Adm G) : IsAdm f.1 := f.2

variable [Fintype G]

/-- `b(q) = ∑_g ∫ q(g,t) dt`. -/
def width : Adm G →ₗ[ℝ] ℝ where
  toFun f := ∑ g, ∫ t, f.1 g t
  map_add' f f' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact integral_add ((adm_isAdm f).integrable g) ((adm_isAdm f').integrable g)
  map_smul' c f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      integral_const_mul, Finset.mul_sum]

/-- `r(q) = ∑_g ∫ q(g,t) e^{-t} dt`. -/
def mass : Adm G →ₗ[ℝ] ℝ where
  toFun f := ∑ g, ∫ t, f.1 g t * Real.exp (-t)
  map_add' f f' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add ((adm_isAdm f).integrable_exp g) ((adm_isAdm f').integrable_exp g)
  map_smul' c f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      integral_const_mul, Finset.mul_sum]

omit [Fintype G] in
theorem integrable_prod_exp (u v : Adm G) (g : G) :
    Integrable fun t => u.1 g t * v.1 g t * Real.exp (-t) :=
  ((adm_isAdm u).mul (adm_isAdm v)).integrable_exp g

/-- The squared-mass form `r(uv) = ∑_g ∫ u v e^{-t} dt`. -/
def sqForm : Adm G →ₗ[ℝ] Adm G →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ∑ g, ∫ t, u.1 g t * v.1 g t * Real.exp (-t))
    (fun u u' v => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_prod_exp u v g) (integrable_prod_exp u' v g))
    (fun c u v => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
        Finset.mul_sum])
    (fun u v v' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Submodule.coe_add, Pi.add_apply, mul_add, add_mul]
      exact integral_add (integrable_prod_exp u v g) (integrable_prod_exp u v' g))
    (fun c u v => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← integral_const_mul]
      congr 1; funext t; ring)

theorem sqForm_apply (u v : Adm G) :
    sqForm u v = ∑ g, ∫ t, u.1 g t * v.1 g t * Real.exp (-t) := rfl

theorem sqForm_symm (u v : Adm G) : sqForm u v = sqForm v u := by
  simp only [sqForm_apply, mul_comm (u.1 _ _)]

theorem width_apply (f : Adm G) : width f = ∑ g, ∫ t, f.1 g t := rfl

theorem mass_apply (f : Adm G) : mass f = ∑ g, ∫ t, f.1 g t * Real.exp (-t) := rfl

end Adm

section Profiles

variable {G : Type*}

open Classical in
/-- The marked interval `[t₀, t₀ + β)` on the label `g₀`. -/
def intervalProf (g₀ : G) (t₀ β : ℝ) : G → ℝ → ℝ := fun g t =>
  if g = g₀ then (Ico t₀ (t₀ + β)).indicator (fun _ => (1 : ℝ)) t else 0

theorem intervalProf_mem (g₀ : G) (t₀ β : ℝ) : IsAdm (intervalProf g₀ t₀ β) := by
  classical
  refine ⟨fun g => ?_, ⟨1, fun g t => ?_⟩, t₀, t₀ + β, fun g t ht => ?_⟩
  · unfold intervalProf
    by_cases hg : g = g₀
    · simp only [hg, ↓reduceIte]
      exact measurable_const.indicator measurableSet_Ico
    · simp only [hg, ↓reduceIte]; exact measurable_const
  · unfold intervalProf
    split_ifs
    · by_cases h : t ∈ Ico t₀ (t₀ + β) <;> simp [h]
    · simp
  · unfold intervalProf
    split_ifs
    · exact indicator_of_notMem (show t ∉ Ico t₀ (t₀ + β) from fun h => ht ⟨h.1, h.2.le⟩) _
    · rfl

theorem intervalProf_values (g₀ : G) (t₀ β : ℝ) (g : G) (t : ℝ) :
    intervalProf g₀ t₀ β g t = 0 ∨ intervalProf g₀ t₀ β g t = 1 := by
  classical
  unfold intervalProf
  split_ifs
  · by_cases h : t ∈ Ico t₀ (t₀ + β) <;> simp [h]
  · left; rfl

theorem intervalProf_eq_one {g₀ : G} {t₀ β : ℝ} {g : G} {t : ℝ} :
    intervalProf g₀ t₀ β g t = 1 ↔ g = g₀ ∧ t ∈ Ico t₀ (t₀ + β) := by
  classical
  unfold intervalProf
  by_cases hg : g = g₀
  · by_cases h : t ∈ Ico t₀ (t₀ + β) <;> simp [hg, h]
  · simp [hg]

/-- The rational carry `D_X(e^t)` in log-frequency. -/
def carryQ (A β X : ℝ) (t : ℝ) : ℝ :=
  (Stage3e.D_X (Stage3e.slopeU A β) (Stage3e.slopeV A β) X (Real.exp t) : ℝ)

/-- The carry lifted to all labels. -/
def carryProf (A β X : ℝ) : G → ℝ → ℝ := fun _ t => carryQ A β X t

theorem carryQ_values (A β X t : ℝ) : carryQ A β X t = 0 ∨ carryQ A β X t = 1 := by
  unfold carryQ Stage3e.D_X
  split_ifs
  · rcases Stage3e.carry_mem_zero_one (Stage3e.slopeU A β) (Stage3e.slopeV A β) (Real.exp t)
      with h | h <;> simp [h]
  · simp

theorem carryQ_sq (A β X t : ℝ) : carryQ A β X t * carryQ A β X t = carryQ A β X t := by
  rcases carryQ_values A β X t with h | h <;> simp [h]

theorem measurable_carryQ (A β X : ℝ) : Measurable (carryQ A β X) := by
  unfold carryQ Stage3e.D_X
  have h1 : Measurable fun x : ℝ =>
      (if x < X then Stage3e.D_inf (Stage3e.slopeU A β) (Stage3e.slopeV A β) x else 0 : ℤ) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (Stage3e.carry_meas _ _) measurable_const
  exact (measurable_from_top.comp h1).comp Real.measurable_exp

theorem carryQ_of_lt {A β X t : ℝ} (hA : 0 < A) (hβ : 0 < β) (ht : t < Real.log A) :
    carryQ A β X t = 0 := by
  have hx : Real.exp t ∈ Ico 0 A :=
    ⟨(Real.exp_pos t).le, by rwa [← Real.exp_log hA, Real.exp_lt_exp]⟩
  unfold carryQ Stage3e.D_X
  rw [Stage3e.carry_before hA hβ hx]
  simp

theorem carryQ_of_gt {A β X t : ℝ} (ht : Real.log X < t) : carryQ A β X t = 0 := by
  unfold carryQ Stage3e.D_X
  have : ¬ Real.exp t < X := by
    intro h
    by_cases hX : 0 < X
    · rw [← Real.exp_log hX, Real.exp_lt_exp] at h; linarith
    · linarith [Real.exp_pos t]
  simp [this]

theorem carryProf_mem {A β X : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    IsAdm (carryProf (G := G) A β X) := by
  refine ⟨fun _ => measurable_carryQ A β X, ⟨1, fun g t => ?_⟩, Real.log A,
    max (Real.log A) (Real.log X), fun g t ht => ?_⟩
  · show |carryQ A β X t| ≤ 1
    rcases carryQ_values A β X t with h | h <;> simp [h]
  · show carryQ A β X t = 0
    by_cases h1 : t < Real.log A
    · exact carryQ_of_lt hA hβ h1
    · have : Real.log X < t := by
        by_contra h2
        exact ht ⟨not_lt.mp h1, le_max_of_le_right (not_lt.mp h2)⟩
      exact carryQ_of_gt this

/-- The marked interval lies under the carry. -/
theorem intervalProf_le_carry {g₀ : G} {t₀ β X : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1 / 8)
    (hX : Real.exp t₀ * Real.exp β ≤ X) (g : G) (t : ℝ) :
    intervalProf g₀ t₀ β g t ≤ carryProf (Real.exp t₀) β X g t := by
  rcases intervalProf_values g₀ t₀ β g t with h | h
  · rw [h]
    show (0 : ℝ) ≤ carryQ (Real.exp t₀) β X t
    rcases carryQ_values (Real.exp t₀) β X t with h' | h' <;> rw [h']; norm_num
  · rw [h]
    obtain ⟨-, ht⟩ := intervalProf_eq_one.mp h
    have hx : Real.exp t ∈ Ico (Real.exp t₀) (Real.exp t₀ * Real.exp β) := by
      rw [← Real.exp_add]
      exact ⟨Real.exp_le_exp.mpr ht.1, Real.exp_lt_exp.mpr ht.2⟩
    have hle := Stage3e.interval_le_carry (Real.exp_pos t₀) hβ hβ' hX (Real.exp t)
    rw [indicator_of_mem hx] at hle
    show (1 : ℝ) ≤ carryQ (Real.exp t₀) β X t
    unfold carryQ
    exact_mod_cast hle

/-- Lift of a profile along a map of labels. -/
def liftProf {G' : Type*} (res : G → G') (f : G' → ℝ → ℝ) : G → ℝ → ℝ := fun g t => f (res g) t

theorem IsAdm.lift {G' : Type*} (res : G → G') {f : G' → ℝ → ℝ} (hf : IsAdm f) :
    IsAdm (liftProf res f) := by
  obtain ⟨m, ⟨M, hM⟩, lo, hi, hs⟩ := hf
  exact ⟨fun g => m (res g), ⟨M, fun g t => hM _ _⟩, lo, hi, fun g t ht => hs _ _ ht⟩

end Profiles

section Rational

/-- Rational width, mass and prime contact of a profile in log-frequency. -/
def ratWidth (D : ℝ → ℝ) : ℝ := ∫ t, D t

def ratMass (D : ℝ → ℝ) : ℝ := ∫ t, D t * Real.exp (-t)

/-- `C_p^0(D) = ∑_{j ≥ 1} log p ∫ D(x/p^j) D(x) dx/x²`. -/
def primeContactQ (D : ℝ → ℝ) (p : ℕ) : ℝ :=
  ∑' j : ℕ, if 1 ≤ j then
    Real.log p * ∫ t, D (t - j * Real.log p) * D t * Real.exp (-t) else 0

/-- `∑_p C_p^0(D)`. -/
def ratContact (D : ℝ → ℝ) : ℝ := ∑' p : ℕ, if p.Prime then primeContactQ D p else 0

/-- The rational energy `W_ℚ(D) = A_real(D) + b_ℚ(D) r_ℚ(D) - ∑_p C_p^0(D)` for a given
rational gamma form `A_real`. -/
def ratEnergy (archQ : (ℝ → ℝ) → ℝ) (D : ℝ → ℝ) : ℝ :=
  archQ D + ratWidth D * ratMass D - ratContact D

end Rational

end

end Shtukas.Stage3i
