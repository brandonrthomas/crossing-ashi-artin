module

public import Shtukas.Stage3iProfileCalculus

@[expose] public section

/-!
# One random interval per cell

For a nonnegative function `F` on a cell `(a, b]`, right-continuous inside the cell, with
`eVariationOn F (a, b] ≤ V` and `F + V ≤ A` on the cell, the prime-side cell profile
`h(t) = e^{t/2} F(t) 1_{(a,b]}(t)` is written as a difference of two monotone functions which
vanish to the left of the cell and agree with the common mass `m ≤ e^{b/2} A` to its right.
Their right-continuous regularizations are cumulative distribution functions; the promoted
`Stage3d.common_uniform_interval` turns one uniform draw into random endpoints
`lo(u) ≤ hi(u)` in `[a, b]` with `m · Pr(lo ≤ t < hi) = h(t)` for every `t ∉ {a, b}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Filter Topology

noncomputable section

section Decomposition

/-- Variation of `F` on `(a, b] ∩ (-∞, t]`. -/
def cellVar (F : ℝ → ℝ) (a b t : ℝ) : ℝ := (eVariationOn F (Ioc a b ∩ Iic t)).toReal

variable {F : ℝ → ℝ} {a b A V : ℝ}

theorem cellVar_nonneg (t : ℝ) : 0 ≤ cellVar F a b t := ENNReal.toReal_nonneg

theorem cellVar_le (hV0 : 0 ≤ V) (hV : eVariationOn F (Ioc a b) ≤ ENNReal.ofReal V) (t : ℝ) :
    cellVar F a b t ≤ V :=
  ENNReal.toReal_le_of_le_ofReal hV0 ((eVariationOn.mono F inter_subset_left).trans hV)

theorem cellVar_step (hV : eVariationOn F (Ioc a b) ≤ ENNReal.ofReal V) {s t : ℝ}
    (hs : s ∈ Ioc a b) (hst : s ≤ t) (htb : t ≤ b) :
    cellVar F a b s + |F t - F s| ≤ cellVar F a b t := by
  have hfin : eVariationOn F (Ioc a b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have hset : Ioc a b ∩ Iic t = (Ioc a b ∩ Iic s) ∪ Icc s t := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic, mem_union, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x ≤ s
      · exact Or.inl ⟨⟨h1, h2⟩, hx⟩
      · exact Or.inr ⟨le_of_lt (not_le.mp hx), h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, h2⟩, h3.trans hst⟩
      · exact ⟨⟨hs.1.trans_le h1, h2.trans htb⟩, h2⟩
  have hU := eVariationOn.union F (s := Ioc a b ∩ Iic s) (t := Icc s t) (x := s)
    ⟨⟨hs, le_rfl⟩, fun x hx => hx.2⟩ ⟨⟨le_rfl, hst⟩, fun x hx => hx.1⟩
  have he := eVariationOn.edist_le F (s := Icc s t) (x := s) (y := t)
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  have h1 : eVariationOn F (Ioc a b ∩ Iic s) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono F inter_subset_left)
  have h2 : eVariationOn F (Icc s t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono F
      (fun x hx => ⟨hs.1.trans_le hx.1, hx.2.trans htb⟩))
  unfold cellVar
  rw [hset, hU, ENNReal.toReal_add h1 h2]
  have h3 : |F t - F s| ≤ (eVariationOn F (Icc s t)).toReal := by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal h2] at he
    rwa [abs_sub_comm]
  linarith

/-- Positive part of the decomposition before the exponential weight. -/
def cellPlus0 (F : ℝ → ℝ) (a b A t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t ≤ b then (A + cellVar F a b t + F t) / 2
  else (A + cellVar F a b b + F b) / 2

/-- Negative part of the decomposition before the exponential weight. -/
def cellMinus0 (F : ℝ → ℝ) (a b A t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t ≤ b then (A + cellVar F a b t - F t) / 2
  else (A + cellVar F a b b + F b) / 2

/-- The weight `e^{t/2}` clamped to `[a, b]`. -/
def clampExp (a b t : ℝ) : ℝ := Real.exp (max a (min t b) / 2)

def cellPlus (F : ℝ → ℝ) (a b A t : ℝ) : ℝ := clampExp a b t * cellPlus0 F a b A t

def cellMinus (F : ℝ → ℝ) (a b A t : ℝ) : ℝ := clampExp a b t * cellMinus0 F a b A t

/-- The common final mass of the two monotone parts. -/
def cellMass (F : ℝ → ℝ) (a b A : ℝ) : ℝ := Real.exp (b / 2) * ((A + cellVar F a b b + F b) / 2)

/-- The prime-side cell profile `e^{t/2} F(t) 1_{(a,b]}(t)`. -/
def cellProfile (F : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  (Ioc a b).indicator (fun x => Real.exp (x / 2) * F x) t

/-- Hypotheses on a cell. -/
structure CellHyp (F : ℝ → ℝ) (a b A V : ℝ) : Prop where
  lt : a < b
  nonneg : ∀ t, 0 ≤ F t
  var_nonneg : 0 ≤ V
  var : eVariationOn F (Ioc a b) ≤ ENNReal.ofReal V
  bound : ∀ t ∈ Ioc a b, F t + V ≤ A
  right_cont : ∀ t ∈ Ioo a b, ContinuousWithinAt F (Ici t) t

namespace CellHyp

variable (H : CellHyp F a b A V)
include H

theorem b_mem : b ∈ Ioc a b := ⟨H.lt, le_rfl⟩

theorem A_nonneg : 0 ≤ A := by
  have := H.bound b H.b_mem
  linarith [H.nonneg b, H.var_nonneg]

theorem F_le {t : ℝ} (ht : t ∈ Ioc a b) : F t ≤ A - V := by
  have := H.bound t ht; linarith

theorem plus0_mono : Monotone (cellPlus0 F a b A) := by
  intro s t hst
  have hb := H.b_mem
  have key : ∀ x ∈ Ioc a b, ∀ y, x ≤ y → y ≤ b →
      cellVar F a b x + F x ≤ cellVar F a b y + F y := by
    intro x hx y hxy hyb
    have := cellVar_step H.var hx hxy hyb
    linarith [neg_abs_le (F y - F x)]
  unfold cellPlus0
  by_cases hs : s ≤ a
  · rw [ite_eq_left hs]
    split_ifs with h1 h2
    · exact le_rfl
    · linarith [H.A_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) t, H.nonneg t]
    · linarith [H.A_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) b, H.nonneg b]
  rw [ite_eq_right hs, ite_eq_right (fun h => hs (hst.trans h))]
  by_cases hsb : s ≤ b
  · rw [ite_eq_left hsb]
    split_ifs with htb
    · linarith [key s ⟨not_le.mp hs, hsb⟩ t hst htb]
    · linarith [key s ⟨not_le.mp hs, hsb⟩ b hsb le_rfl]
  · rw [ite_eq_right hsb, ite_eq_right (fun h => hsb (hst.trans h))]

theorem minus0_mono : Monotone (cellMinus0 F a b A) := by
  intro s t hst
  have hb := H.b_mem
  have key : ∀ x ∈ Ioc a b, ∀ y, x ≤ y → y ≤ b →
      cellVar F a b x - F x ≤ cellVar F a b y - F y := by
    intro x hx y hxy hyb
    have := cellVar_step H.var hx hxy hyb
    linarith [le_abs_self (F y - F x)]
  unfold cellMinus0
  by_cases hs : s ≤ a
  · rw [ite_eq_left hs]
    split_ifs with h1 h2
    · exact le_rfl
    · have := H.F_le ⟨not_le.mp h1, h2⟩
      linarith [H.var_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) t]
    · linarith [H.A_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) b, H.nonneg b]
  rw [ite_eq_right hs, ite_eq_right (fun h => hs (hst.trans h))]
  by_cases hsb : s ≤ b
  · rw [ite_eq_left hsb]
    split_ifs with htb
    · linarith [key s ⟨not_le.mp hs, hsb⟩ t hst htb]
    · linarith [key s ⟨not_le.mp hs, hsb⟩ b hsb le_rfl, H.nonneg b]
  · rw [ite_eq_right hsb, ite_eq_right (fun h => hsb (hst.trans h))]

theorem plus0_nonneg (t : ℝ) : 0 ≤ cellPlus0 F a b A t := by
  unfold cellPlus0
  split_ifs
  · exact le_rfl
  · linarith [H.A_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) t, H.nonneg t]
  · linarith [H.A_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) b, H.nonneg b]

theorem minus0_nonneg (t : ℝ) : 0 ≤ cellMinus0 F a b A t := by
  unfold cellMinus0
  split_ifs with h1 h2
  · exact le_rfl
  · have := H.F_le ⟨not_le.mp h1, h2⟩
    linarith [H.var_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) t]
  · linarith [H.A_nonneg, cellVar_nonneg (F := F) (a := a) (b := b) b, H.nonneg b]

end CellHyp

theorem clampExp_mono (a b : ℝ) : Monotone (clampExp a b) := by
  intro s t hst
  unfold clampExp
  apply Real.exp_le_exp.mpr
  have : min s b ≤ min t b := min_le_min_right b hst
  have : max a (min s b) ≤ max a (min t b) := max_le_max_left a this
  linarith

theorem clampExp_pos (a b t : ℝ) : 0 < clampExp a b t := Real.exp_pos _

theorem clampExp_of_mem {a b t : ℝ} (ht : t ∈ Icc a b) : clampExp a b t = Real.exp (t / 2) := by
  unfold clampExp
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem clampExp_le {a b t : ℝ} (hab : a ≤ b) : clampExp a b t ≤ Real.exp (b / 2) := by
  unfold clampExp
  apply Real.exp_le_exp.mpr
  have : max a (min t b) ≤ b := max_le hab (min_le_right t b)
  linarith

theorem clampExp_of_gt {a b t : ℝ} (hab : a ≤ b) (ht : b < t) :
    clampExp a b t = Real.exp (b / 2) := by
  unfold clampExp
  rw [min_eq_right ht.le, max_eq_right hab]

private theorem mono_mul {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) : Monotone fun x => f x * g x :=
  fun _ _ h => mul_le_mul (hf h) (hg h) (hg0 _) (hf0 _)

namespace CellHyp

variable (H : CellHyp F a b A V)
include H

theorem plus_mono : Monotone (cellPlus F a b A) :=
  mono_mul (clampExp_mono a b) H.plus0_mono (fun _ => (clampExp_pos _ _ _).le) H.plus0_nonneg

theorem minus_mono : Monotone (cellMinus F a b A) :=
  mono_mul (clampExp_mono a b) H.minus0_mono (fun _ => (clampExp_pos _ _ _).le) H.minus0_nonneg

omit H in
theorem plus_sub_minus (t : ℝ) : cellPlus F a b A t - cellMinus F a b A t = cellProfile F a b t := by
  unfold cellPlus cellMinus cellPlus0 cellMinus0 cellProfile
  by_cases h1 : t ≤ a
  · rw [ite_eq_left h1, ite_eq_left h1, indicator_of_notMem (fun h : t ∈ Ioc a b => absurd h.1 (not_lt.mpr h1))]
    ring
  by_cases h2 : t ≤ b
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2,
      indicator_of_mem (show t ∈ Ioc a b from ⟨not_le.mp h1, h2⟩),
      clampExp_of_mem ⟨(not_le.mp h1).le, h2⟩]
    ring
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2,
      indicator_of_notMem (fun h : t ∈ Ioc a b => h2 h.2)]
    ring

theorem cellProfile_nonneg (t : ℝ) : 0 ≤ cellProfile F a b t := by
  unfold cellProfile
  exact indicator_nonneg (fun x _ => mul_nonneg (Real.exp_pos _).le (H.nonneg x)) t

theorem minus_le_plus (t : ℝ) : cellMinus F a b A t ≤ cellPlus F a b A t := by
  have := (CellHyp.plus_sub_minus (a := a) (b := b) (F := F) (A := A)) t
  have := H.cellProfile_nonneg t
  linarith

theorem minus_nonneg (t : ℝ) : 0 ≤ cellMinus F a b A t :=
  mul_nonneg (clampExp_pos _ _ _).le (H.minus0_nonneg t)

omit H in
theorem plus_of_le {t : ℝ} (ht : t ≤ a) : cellPlus F a b A t = 0 := by
  unfold cellPlus cellPlus0; rw [ite_eq_left ht, mul_zero]

omit H in
theorem minus_of_le {t : ℝ} (ht : t ≤ a) : cellMinus F a b A t = 0 := by
  unfold cellMinus cellMinus0; rw [ite_eq_left ht, mul_zero]

theorem plus_of_gt {t : ℝ} (ht : b < t) : cellPlus F a b A t = cellMass F a b A := by
  unfold cellPlus cellPlus0 cellMass
  rw [ite_eq_right (fun h => absurd (H.lt.trans ht) (not_lt.mpr h)), ite_eq_right (not_le.mpr ht),
    clampExp_of_gt H.lt.le ht]

theorem minus_of_gt {t : ℝ} (ht : b < t) : cellMinus F a b A t = cellMass F a b A := by
  unfold cellMinus cellMinus0 cellMass
  rw [ite_eq_right (fun h => absurd (H.lt.trans ht) (not_lt.mpr h)), ite_eq_right (not_le.mpr ht),
    clampExp_of_gt H.lt.le ht]

theorem plus_le_mass (t : ℝ) : cellPlus F a b A t ≤ cellMass F a b A := by
  rcases lt_or_ge b t with ht | ht
  · rw [H.plus_of_gt ht]
  · have h1 := H.plus0_mono ht
    have h2 : cellPlus0 F a b A b = (A + cellVar F a b b + F b) / 2 := by
      unfold cellPlus0; rw [ite_eq_right (not_le.mpr H.lt), ite_eq_left le_rfl]
    unfold cellPlus cellMass
    rw [h2] at h1
    exact mul_le_mul (clampExp_le H.lt.le) h1 (H.plus0_nonneg t) (Real.exp_pos _).le

theorem mass_nonneg : 0 ≤ cellMass F a b A :=
  (H.minus_nonneg (b + 1)).trans_eq (H.minus_of_gt (by linarith))

theorem mass_le : cellMass F a b A ≤ Real.exp (b / 2) * A := by
  unfold cellMass
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have := cellVar_le (F := F) (a := a) (b := b) H.var_nonneg H.var b
  have := H.bound b H.b_mem
  linarith

end CellHyp

end Decomposition

section RightLimits

theorem rightLim_eq_of_tendsto {f : ℝ → ℝ} (hf : Monotone f) {x c : ℝ}
    (h : Tendsto f (𝓝[>] x) (𝓝 c)) : Function.rightLim f x = c :=
  tendsto_nhds_unique (hf.tendsto_rightLim x) h

/-- A right-continuous monotone function, normalized by a positive mass, satisfies the
strict right-gap condition of `Stage3d.common_uniform_interval`. -/
theorem stieltjes_right_gap (S : StieltjesFunction ℝ) {m : ℝ} (_hm : 0 < m) :
    ∀ t v, S t / m < v → ∃ y > t, S y / m < v := by
  intro t v htv
  have hc : ContinuousWithinAt (fun y => S y / m) (Ici t) t :=
    (S.right_continuous t).div_const m
  have hev : ∀ᶠ y in 𝓝[≥] t, S y / m < v := hc.eventually (gt_mem_nhds htv)
  have hev' : ∀ᶠ y in 𝓝[>] t, S y / m < v := nhdsWithin_mono t Ioi_subset_Ici_self hev
  obtain ⟨y, hy1, hy2⟩ := (hev'.and self_mem_nhdsWithin).exists
  exact ⟨y, hy2, hy1⟩

end RightLimits

section Quantile

/-- The lower quantile, extended monotonically by `a` below `(0,1]` and by `b` above it. -/
def extQuantile (Fc : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  if u ≤ 0 then a else if u ≤ 1 then Stage3d.lowerQuantile Fc u else b

/-- A cumulative distribution function supported in `[a, b]`. -/
structure CellCDF (Fc : ℝ → ℝ) (a b : ℝ) : Prop where
  mono : Monotone Fc
  low : ∀ y, y < a → Fc y = 0
  high : ∀ y, b ≤ y → Fc y = 1
  nonneg : ∀ y, 0 ≤ Fc y
  le_one : ∀ y, Fc y ≤ 1

namespace CellCDF

variable {Fc : ℝ → ℝ} {a b : ℝ} (H : CellCDF Fc a b)
include H

theorem bdd {u : ℝ} (hu : 0 < u) : BddBelow {y | u ≤ Fc y} := by
  refine ⟨a, fun y hy => ?_⟩
  by_contra h
  have := H.low y (not_le.mp h)
  simp only [mem_ofPred_eq] at hy
  linarith

theorem nonempty {u : ℝ} (hu : u ≤ 1) : {y | u ≤ Fc y}.Nonempty :=
  ⟨b, by simp only [mem_ofPred_eq]; rw [H.high b le_rfl]; exact hu⟩

theorem quantile_ge {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : a ≤ Stage3d.lowerQuantile Fc u := by
  apply le_csInf (H.nonempty hu.2)
  intro y hy
  by_contra h
  have := H.low y (not_le.mp h)
  simp only [mem_ofPred_eq] at hy
  linarith [hu.1]

theorem quantile_le {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : Stage3d.lowerQuantile Fc u ≤ b :=
  csInf_le (H.bdd hu.1) (by simp only [mem_ofPred_eq]; rw [H.high b le_rfl]; exact hu.2)

theorem quantile_mono {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (huv : u ≤ v) :
    Stage3d.lowerQuantile Fc u ≤ Stage3d.lowerQuantile Fc v :=
  csInf_le_csInf (H.bdd hu.1) (H.nonempty hv.2) (fun _y hy => huv.trans hy)

theorem ext_mono (hab : a ≤ b) : Monotone (extQuantile Fc a b) := by
  intro u v huv
  unfold extQuantile
  by_cases hu0 : u ≤ 0
  · rw [ite_eq_left hu0]
    split_ifs with h1 h2
    · exact le_rfl
    · exact H.quantile_ge ⟨not_le.mp h1, h2⟩
    · exact hab
  rw [ite_eq_right hu0, ite_eq_right (fun h => hu0 (huv.trans h))]
  by_cases hu1 : u ≤ 1
  · rw [ite_eq_left hu1]
    split_ifs with hv1
    · exact H.quantile_mono ⟨not_le.mp hu0, hu1⟩ ⟨lt_of_lt_of_le (not_le.mp hu0) huv, hv1⟩ huv
    · exact H.quantile_le ⟨not_le.mp hu0, hu1⟩
  · rw [ite_eq_right hu1, ite_eq_right (fun h => hu1 (huv.trans h))]

theorem ext_ge (hab : a ≤ b) (u : ℝ) : a ≤ extQuantile Fc a b u := by
  unfold extQuantile
  split_ifs with h1 h2
  · exact le_rfl
  · exact H.quantile_ge ⟨not_le.mp h1, h2⟩
  · exact hab

theorem ext_le (hab : a ≤ b) (u : ℝ) : extQuantile Fc a b u ≤ b := by
  unfold extQuantile
  split_ifs with h1 h2
  · exact hab
  · exact H.quantile_le ⟨not_le.mp h1, h2⟩
  · exact le_rfl

end CellCDF

theorem extQuantile_of_mem {Fc : ℝ → ℝ} {a b u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    extQuantile Fc a b u = Stage3d.lowerQuantile Fc u := by
  unfold extQuantile
  rw [ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2]

end Quantile

/-- A random interval `[lo u, hi u)` inside `[a, b]` with mass `m`, driven by one uniform
`u ∈ (0, 1]`, whose expected profile is `h` off the two endpoints. -/
structure CellSampler (h : ℝ → ℝ) (a b : ℝ) where
  m : ℝ
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  m_nonneg : 0 ≤ m
  lo_meas : Measurable lo
  hi_meas : Measurable hi
  lo_le_hi : ∀ u, lo u ≤ hi u
  a_le_lo : ∀ u, a ≤ lo u
  hi_le_b : ∀ u, hi u ≤ b
  expect : ∀ t, t ≠ a → t ≠ b →
    m * volume.real {u ∈ Ioc (0 : ℝ) 1 | lo u ≤ t ∧ t < hi u} = h t

/-- **One random interval per cell** (Section 4.7). -/
theorem exists_cellSampler {F : ℝ → ℝ} {a b A V : ℝ} (H : CellHyp F a b A V) :
    ∃ s : CellSampler (cellProfile F a b) a b, s.m ≤ Real.exp (b / 2) * A := by
  set m := cellMass F a b A with hm_def
  have hm0 : 0 ≤ m := H.mass_nonneg
  have hab := H.lt
  -- right-continuity of the cell profile away from the endpoints
  have hrc : ∀ t, t ≠ a → t ≠ b →
      Tendsto (cellProfile F a b) (𝓝[>] t) (𝓝 (cellProfile F a b t)) := by
    intro t hta htb
    rcases lt_or_gt_of_ne hta with h1 | h1
    · have hEq : cellProfile F a b =ᶠ[𝓝[>] t] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT h1] with y hy
        unfold cellProfile
        exact indicator_of_notMem (show y ∉ Ioc a b from fun h => absurd h.1 (not_lt.mpr hy.2.le)) _
      have h0 : cellProfile F a b t = 0 := by
        unfold cellProfile
        exact indicator_of_notMem (show t ∉ Ioc a b from fun h => absurd h.1 (not_lt.mpr h1.le)) _
      rw [h0]
      exact tendsto_const_nhds.congr' hEq.symm
    rcases lt_or_gt_of_ne htb with h2 | h2
    · have hEq : cellProfile F a b =ᶠ[𝓝[>] t] fun y => Real.exp (y / 2) * F y := by
        filter_upwards [Ioo_mem_nhdsGT h2] with y hy
        unfold cellProfile
        exact indicator_of_mem (show y ∈ Ioc a b from ⟨h1.trans hy.1, hy.2.le⟩) _
      have hval : cellProfile F a b t = Real.exp (t / 2) * F t := by
        unfold cellProfile
        exact indicator_of_mem (show t ∈ Ioc a b from ⟨h1, h2.le⟩) _
      rw [hval]
      refine Tendsto.congr' hEq.symm ?_
      have hF : Tendsto F (𝓝[>] t) (𝓝 (F t)) :=
        (H.right_cont t ⟨h1, h2⟩).tendsto.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
      have hE : Tendsto (fun y => Real.exp (y / 2)) (𝓝[>] t) (𝓝 (Real.exp (t / 2))) :=
        ((Real.continuous_exp.comp (continuous_id.div_const 2)).tendsto t).mono_left
          nhdsWithin_le_nhds
      exact hE.mul hF
    · have hEq : cellProfile F a b =ᶠ[𝓝[>] t] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        unfold cellProfile
        exact indicator_of_notMem (show y ∉ Ioc a b from fun h => absurd (h2.trans hy) (not_lt.mpr h.2)) _
      have h0 : cellProfile F a b t = 0 := by
        unfold cellProfile
        exact indicator_of_notMem (show t ∉ Ioc a b from fun h => absurd h2 (not_lt.mpr h.2)) _
      rw [h0]
      exact tendsto_const_nhds.congr' hEq.symm
  rcases hm0.eq_or_lt with hm | hm
  · -- zero mass: the profile vanishes
    have hzero : ∀ t, cellProfile F a b t = 0 := by
      intro t
      have h1 := (CellHyp.plus_sub_minus (a := a) (b := b) (F := F) (A := A)) t
      have h2 := H.plus_le_mass t
      have h3 := H.minus_nonneg t
      have h4 := H.minus_le_plus t
      rw [← hm_def, ← hm] at h2
      linarith
    refine ⟨⟨0, fun _ => a, fun _ => a, le_rfl, measurable_const, measurable_const,
      fun _ => le_rfl, fun _ => le_rfl, fun _ => hab.le, ?_⟩, ?_⟩
    · intro t _ _
      rw [zero_mul, hzero]
    · simp only
      exact mul_nonneg (Real.exp_pos _).le H.A_nonneg
  -- positive mass
  let SP := H.plus_mono.stieltjesFunction
  let SN := H.minus_mono.stieltjesFunction
  have hSP (t : ℝ) : SP t = Function.rightLim (cellPlus F a b A) t := rfl
  have hSN (t : ℝ) : SN t = Function.rightLim (cellMinus F a b A) t := rfl
  have hlowP : ∀ y, y < a → SP y = 0 := by
    intro y hy
    rw [hSP]
    apply rightLim_eq_of_tendsto H.plus_mono
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with z hz
    exact ((CellHyp.plus_of_le (a := a) (b := b) (F := F) (A := A)) hz.2.le).symm
  have hlowN : ∀ y, y < a → SN y = 0 := by
    intro y hy
    rw [hSN]
    apply rightLim_eq_of_tendsto H.minus_mono
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with z hz
    exact ((CellHyp.minus_of_le (a := a) (b := b) (F := F) (A := A)) hz.2.le).symm
  have hhighP : ∀ y, b ≤ y → SP y = m := by
    intro y hy
    rw [hSP]
    apply rightLim_eq_of_tendsto H.plus_mono
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (H.plus_of_gt (hy.trans_lt hz)).symm
  have hhighN : ∀ y, b ≤ y → SN y = m := by
    intro y hy
    rw [hSN]
    apply rightLim_eq_of_tendsto H.minus_mono
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (H.minus_of_gt (hy.trans_lt hz)).symm
  have hNP : ∀ y, SN y ≤ SP y := by
    intro y
    rw [hSP, hSN]
    exact le_of_tendsto_of_tendsto' (H.minus_mono.tendsto_rightLim y)
      (H.plus_mono.tendsto_rightLim y) (fun z => H.minus_le_plus z)
  have hN0 : ∀ y, 0 ≤ SN y := by
    intro y
    rw [hSN]
    exact ge_of_tendsto' (H.minus_mono.tendsto_rightLim y) (fun z => H.minus_nonneg z)
  have hPm : ∀ y, SP y ≤ m := by
    intro y
    rw [hSP]
    exact le_of_tendsto' (H.plus_mono.tendsto_rightLim y) (fun z => H.plus_le_mass z)
  have hdiff : ∀ t, t ≠ a → t ≠ b → SP t - SN t = cellProfile F a b t := by
    intro t hta htb
    have h1 := (H.plus_mono.tendsto_rightLim t).sub (H.minus_mono.tendsto_rightLim t)
    have h2 : (fun y => cellPlus F a b A y - cellMinus F a b A y) = cellProfile F a b :=
      funext (CellHyp.plus_sub_minus (a := a) (b := b) (F := F) (A := A))
    rw [h2] at h1
    rw [hSP, hSN]
    exact tendsto_nhds_unique h1 (hrc t hta htb)
  let Fp : ℝ → ℝ := fun y => SP y / m
  let Fm : ℝ → ℝ := fun y => SN y / m
  have cdfP : CellCDF Fp a b :=
    { mono := fun x y h => div_le_div_of_nonneg_right (SP.mono h) hm.le
      low := fun y hy => by simp only [Fp]; rw [hlowP y hy, zero_div]
      high := fun y hy => by simp only [Fp]; rw [hhighP y hy, div_self hm.ne']
      nonneg := fun y => div_nonneg ((hN0 y).trans (hNP y)) hm.le
      le_one := fun y => (div_le_one hm).mpr (hPm y) }
  have cdfN : CellCDF Fm a b :=
    { mono := fun x y h => div_le_div_of_nonneg_right (SN.mono h) hm.le
      low := fun y hy => by simp only [Fm]; rw [hlowN y hy, zero_div]
      high := fun y hy => by simp only [Fm]; rw [hhighN y hy, div_self hm.ne']
      nonneg := fun y => div_nonneg (hN0 y) hm.le
      le_one := fun y => (div_le_one hm).mpr ((hNP y).trans (hPm y)) }
  refine ⟨⟨m, extQuantile Fp a b, extQuantile Fm a b, hm0, (cdfP.ext_mono hab.le).measurable,
    (cdfN.ext_mono hab.le).measurable, ?_, cdfP.ext_ge hab.le, cdfN.ext_le hab.le, ?_⟩, H.mass_le⟩
  · intro u
    unfold extQuantile
    split_ifs with h1 h2
    · exact le_rfl
    · exact Stage3d.lowerQuantile_mono_cdf (fun y => div_le_div_of_nonneg_right (hNP y) hm.le)
        (cdfP.bdd (not_le.mp h1)) (cdfN.nonempty h2)
    · exact le_rfl
  · intro t hta htb
    have hset : {u ∈ Ioc (0 : ℝ) 1 | extQuantile Fp a b u ≤ t ∧ t < extQuantile Fm a b u} =
        {u ∈ Ioc (0 : ℝ) 1 | Stage3d.lowerQuantile Fp u ≤ t ∧ t < Stage3d.lowerQuantile Fm u} := by
      ext u
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hu, h⟩
        rw [extQuantile_of_mem hu, extQuantile_of_mem hu] at h
        exact ⟨hu, h⟩
      · rintro ⟨hu, h⟩
        rw [extQuantile_of_mem hu, extQuantile_of_mem hu]
        exact ⟨hu, h⟩
    rw [hset, Stage3d.common_uniform_interval cdfP.mono cdfN.mono
      (stieltjes_right_gap SP hm) (stieltjes_right_gap SN hm)
      (fun u hu => ⟨cdfP.bdd hu.1, cdfP.nonempty hu.2, cdfN.bdd hu.1, cdfN.nonempty hu.2⟩)
      cdfN.nonneg cdfP.le_one (fun y => div_le_div_of_nonneg_right (hNP y) hm.le) t]
    show m * (SP t / m - SN t / m) = cellProfile F a b t
    rw [← sub_div, hdiff t hta htb, mul_div_cancel₀ _ hm.ne']

end

end Shtukas.Stage3i
