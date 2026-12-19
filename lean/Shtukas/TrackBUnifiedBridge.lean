module

public import Shtukas.TrackBScalarMean
public import Shtukas.AlpogeStage3Arakelov
public import Shtukas.FrontAMinimalV746865
public import Shtukas.FrontAMinimalV746865Seven
public import Shtukas.FrontBGroupPosDef
public import Shtukas.FrontBQuantizedThreshold
public import Shtukas.ArtinFlow

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! # A scalar shadow of Stage 3 and the separate Artin obligation

The geometric input has a presentation comparison, not a theorem identifying
its carriers with OpenAI's placed Kronecker tensors. We forget on the free
packet monoid, and give a separate constructor for abstract tensor data.
-/

namespace Shtukas.TrackB

noncomputable section

open scoped ENNReal
open Shtukas.AlpogeCore.Stage3
open Shtukas.SevenField (MinimalV746865Seven)

/-- All prices are logarithmic. `logBudget` is the archimedean budget; in a
norm realization it is a log norm bound. No module or lattice is part of the interface. -/
structure ScalarPriceSystem (T Ω : Type*) where
  combine : T → T → T
  cold : T → ℝ
  localPrice : T → BddFun Ω
  logBudget : T → ℝ
  mean : FinAddMean Ω
  cold_sub : ∀ t u, cold (combine t u) ≤ cold t + cold u
  local_super : ∀ t u x, localPrice t x + localPrice u x ≤ localPrice (combine t u) x
  budget_sub : ∀ t u, logBudget (combine t u) ≤ logBudget t + logBudget u
  product_formula : ∀ t, cold t - mean (localPrice t) ≤ logBudget t

namespace ScalarPriceSystem

/-- Scalar averaged loss, in the `cold - local` convention. -/
def loss {T Ω : Type*} (D : ScalarPriceSystem T Ω) (t : T) : ℝ :=
  D.cold t - D.mean (D.localPrice t)

theorem loss_subadditive {T Ω : Type*} (D : ScalarPriceSystem T Ω) (t u : T) :
    D.loss (D.combine t u) ≤ D.loss t + D.loss u := by
  have h := D.mean.mono (f := D.localPrice t + D.localPrice u)
    (g := D.localPrice (D.combine t u)) (D.local_super t u)
  change D.mean.toLinearMap (D.localPrice t + D.localPrice u) ≤
    D.mean.toLinearMap (D.localPrice (D.combine t u)) at h
  rw [map_add] at h
  unfold loss
  linarith [D.cold_sub t u]

/-- Archimedean comparison in multiplicative rather than logarithmic units. -/
def archScale {T Ω : Type*} (D : ScalarPriceSystem T Ω) (t : T) : ℝ :=
  Real.exp (D.logBudget t)

theorem archScale_submultiplicative {T Ω : Type*} (D : ScalarPriceSystem T Ω) (t u : T) :
    D.archScale (D.combine t u) ≤ D.archScale t * D.archScale u := by
  unfold archScale
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (D.budget_sub t u)

theorem exp_loss_le_archScale {T Ω : Type*} (D : ScalarPriceSystem T Ω) (t : T) :
    Real.exp (D.loss t) ≤ D.archScale t :=
  Real.exp_le_exp.mpr (D.product_formula t)

/-- For exact-additive tensor data we obtain the OAI orientation of the
comparison, using the one-place case of the simultaneous mean lemma. -/
theorem exists_ofAdditiveStage2 {T Ω : Type*} (combine : T → T → T) (e : T)
    (H arch : T → ℝ) (P : T → BddFun Ω)
    (h₀ : ∀ x, arch e - (H e - P e x) ≤ 0)
    (hH : ∀ t u, H (combine t u) = H t + H u)
    (hP : ∀ t u x, P (combine t u) x = P t x + P u x)
    (ha : ∀ t u, arch (combine t u) ≤ arch t + arch u)
    (hf : ∀ t (ε : ℝ), 0 < ε → ∃ x, H t - P t x ≤ arch t + ε) :
    ∃ D : ScalarPriceSystem T Ω, D.combine = combine ∧ D.cold = H ∧
      D.localPrice = P ∧ D.logBudget = arch := by
  obtain ⟨m, hm⟩ := exists_simultaneous_loss_bound ({()} : Finset Unit) (fun _ => 1)
    (fun _ _ => zero_le_one) H arch (fun _ => P) e combine
    (fun x => by simpa [productSlack] using h₀ x) (fun t u => (hH t u).ge)
    (fun _ _ t u x => (hP t u x).le) ha (fun t ε hε => by
      obtain ⟨x, hx⟩ := hf t ε hε
      refine ⟨x, ?_⟩
      simp [productSlack]
      linarith)
  refine ⟨⟨combine, H, P, arch, m, fun t u => (hH t u).le,
    fun t u x => (hP t u x).ge, ha, fun t => ?_⟩, rfl, rfl, rfl, rfl⟩
  simpa using hm t

end ScalarPriceSystem

/-- The exact class of presentations admitted by the promoted product formula. -/
structure ArakelovPacket (A : GlobalArakelovGaussianSpace) where
  Rows : Type
  [finiteRows : Fintype Rows]
  [eqRows : DecidableEq Rows]
  n : ℕ
  generators : Rows → A.M.Sub Unit
  columns : Matrix Rows (Fin n) ℤ
  chain : ℕ → A.M.Sub Rows
  generated : ∀ j, generators j ∈ A.gens
  start : chain 0 = diagSub generators
  grow : ∀ i : Fin n, chain (i + 1) = chain i ⊔
    SubmoduleSystem.Sub.colMul (fun j => (columns j i : ℚ)) ⊤
  finish : chain n = ⊤

attribute [instance] ArakelovPacket.finiteRows ArakelovPacket.eqRows

namespace ArakelovPacket

variable {A : GlobalArakelovGaussianSpace}

/-- The matrix with initial coordinate rows and increment columns. -/
def transportMatrix (p : ArakelovPacket A) : Matrix p.Rows (p.Rows ⊕ Fin p.n) ℤ :=
  Matrix.fromCols 1 p.columns

/-- The column shares prescribed by ranks and their increments. -/
def shares (p : ArakelovPacket A) : p.Rows ⊕ Fin p.n → ℝ :=
  Sum.elim (fun j => A.M.val (p.generators j)) fun i => A.M.val (p.chain (i+1)) - A.M.val (p.chain i)

/-- The local logarithmically weighted defect. The price retains every summand
of the geometric product formula; no finite-support hypothesis is substituted. -/
def localCost (p : ArakelovPacket A) (ℓ : Nat.Primes) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin p.n, (A.pl ℓ).T.rel (A.intMap ℓ (p.chain (i+1)))
    (A.intMap ℓ (p.chain i) ⊔ SubmoduleSystem.Sub.colMul (fun j => p.columns j i) (A.pl ℓ).T.o)

/-- The archimedean log budget is the supremum of transport entropy over the
transport polytope. This scalar does not depend on a choice of witness. -/
def archBudget (p : ArakelovPacket A) : ℝ :=
  sSup { z | ∃ w, TransportPlan p.transportMatrix p.shares w ∧
    z = transportEntropy p.transportMatrix w }

private theorem weight_le_one {p : ArakelovPacket A} {w : Matrix p.Rows (p.Rows ⊕ Fin p.n) ℝ}
    (hw : TransportPlan p.transportMatrix p.shares w) (j : p.Rows) (i : p.Rows ⊕ Fin p.n) :
    w j i ≤ 1 := by
  rw [← hw.row j]
  exact Finset.single_le_sum (fun k _ => hw.nonneg j k) (Finset.mem_univ i)

private theorem nml_le_one {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | h
  · simp
  · have h' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ h.ne', mul_one] at h'
    unfold Real.negMulLog
    linarith

private theorem entropy_nonneg {p : ArakelovPacket A} {w : Matrix p.Rows (p.Rows ⊕ Fin p.n) ℝ}
    (hw : TransportPlan p.transportMatrix p.shares w) : 0 ≤ transportEntropy p.transportMatrix w := by
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro i _
  refine add_nonneg ?_ (Real.negMulLog_nonneg (hw.nonneg j i) (weight_le_one hw j i))
  by_cases hz : p.transportMatrix j i = 0
  · rw [hw.supp j i hz, zero_mul]
  · have h : (1 : ℤ) ≤ |p.transportMatrix j i| := by
      exact Int.add_one_le_iff.mpr (abs_pos.mpr hz)
    exact mul_nonneg (hw.nonneg j i) (Real.log_nonneg (by exact_mod_cast h))

private theorem entropy_bdd (p : ArakelovPacket A) :
    BddAbove { z | ∃ w, TransportPlan p.transportMatrix p.shares w ∧
      z = transportEntropy p.transportMatrix w } := by
  refine ⟨∑ j, ∑ i, (|Real.log (|(p.transportMatrix j i : ℝ)|)| + 1), ?_⟩
  rintro z ⟨w, hw, rfl⟩
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self _) (hw.nonneg j i)).trans
      (by simpa using mul_le_mul_of_nonneg_right (weight_le_one hw j i) (abs_nonneg _)))
      (nml_le_one (hw.nonneg j i))

/-- Real-valued loss on any collection of primes. The boundedness proof below
justifies `toReal`; it never maps an infinite loss to a claimed finite price. -/
def restrictedCost (p : ArakelovPacket A) (S : Set Nat.Primes) : ℝ :=
  (∑' ℓ : S, p.localCost ℓ).toReal

private theorem total_bound (p : ArakelovPacket A) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ p.archBudget ∧ (∑' ℓ, p.localCost ℓ) ≤ ENNReal.ofReal b := by
  obtain ⟨w, hw, he⟩ := A.productFormula p.n p.generators p.columns p.chain
    p.generated p.start p.grow p.finish
  exact ⟨transportEntropy p.transportMatrix w, entropy_nonneg hw,
    le_csSup (entropy_bdd p) ⟨w, hw, rfl⟩, he⟩

/-- The full geometric defect is finite. -/
theorem totalCost_ne_top (p : ArakelovPacket A) : (∑' ℓ, p.localCost ℓ) ≠ ∞ := by
  obtain ⟨b, _, _, h⟩ := total_bound p
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- Every restricted cost is real, nonnegative and below the same archimedean budget. -/
theorem restrictedCost_le (p : ArakelovPacket A) (S : Set Nat.Primes) :
    p.restrictedCost S ≤ p.archBudget := by
  obtain ⟨b, hb, hba, h⟩ := total_bound p
  have he : (∑' ℓ : S, p.localCost ℓ) ≤ ∑' ℓ, p.localCost ℓ :=
    tsum_comp_le_tsum_of_injective Subtype.val_injective _
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans h)).trans_eq
    (ENNReal.toReal_ofReal hb)).trans hba

/-- The negative of the local loss, selected by a subset of places. Zero cold
baseline is a log-price normalization on the presentation shadow. -/
def price (p : ArakelovPacket A) : BddFun (Set Nat.Primes) :=
  BddFun.ofAbsBound (fun S => -p.restrictedCost S) p.archBudget fun S =>
    (abs_neg _).trans_le ((abs_of_nonneg ENNReal.toReal_nonneg).trans_le (p.restrictedCost_le S))

@[simp] theorem price_apply (p : ArakelovPacket A) (S : Set Nat.Primes) :
    p.price S = -p.restrictedCost S := rfl

end ArakelovPacket

/-- Forget the geometry on the free monoid of presentation packets. The mean
is evaluation at the full set of places; the archimedean budget and local
readouts add exactly over independent packets. This is not an identification
of dependent tensor powers with disjoint packets. -/
def ofGlobalArakelov (A : GlobalArakelovGaussianSpace) :
    ScalarPriceSystem (List (ArakelovPacket A)) (Set Nat.Primes) where
  combine := List.append
  cold := fun _ => 0
  localPrice := fun l => (l.map ArakelovPacket.price).sum
  logBudget := fun l => (l.map ArakelovPacket.archBudget).sum
  mean := FinAddMean.evaluation Set.univ
  cold_sub := fun _ _ => by norm_num
  local_super := fun l k x => by
    change (l.map ArakelovPacket.price).sum x + (k.map ArakelovPacket.price).sum x ≤
      ((l ++ k).map ArakelovPacket.price).sum x
    rw [List.map_append, List.sum_append]
    exact le_rfl
  budget_sub := fun l k => by simp [List.sum_append]
  product_formula := by
    intro l
    simp only [FinAddMean.evaluation_apply, zero_sub]
    induction l with
    | nil => exact le_of_eq (neg_zero : -(0 : ℝ) = 0)
    | cons p l ih =>
      change -(p.price Set.univ + (l.map ArakelovPacket.price).sum Set.univ) ≤
        p.archBudget + (l.map ArakelovPacket.archBudget).sum
      rw [ArakelovPacket.price_apply, neg_add, neg_neg]
      exact add_le_add (p.restrictedCost_le _) ih

/-- Stage-3 forgetful map along the promoted seven-field equivalence. -/
def ofMinimalV746865Seven (A : MinimalV746865Seven) :
    ScalarPriceSystem (List (ArakelovPacket A.toGlobal)) (Set Nat.Primes) := ofGlobalArakelov A.toGlobal

/-- The singleton packet readout has not lost the geometric defect. -/
theorem ofMinimalV746865Seven_readout (A : MinimalV746865Seven)
    (p : ArakelovPacket A.toGlobal) :
    -((ofMinimalV746865Seven A).mean ((ofMinimalV746865Seven A).localPrice [p])) =
      (∑' ℓ, p.localCost ℓ).toReal := by
  change -((p.price + 0) Set.univ) = _
  rw [add_zero, ArakelovPacket.price_apply, neg_neg, ArakelovPacket.restrictedCost]
  exact congrArg ENNReal.toReal (Equiv.tsum_eq (Equiv.Set.univ Nat.Primes) p.localCost)

namespace Artin

open Shtukas.FrontB

variable {G : Type*} [Group G] [Fintype G]

/-- The finite Fourier/integrality input for the quantized seam. It is weaker
than asking for a geometric realization, and is not implied by scalar ERH.
A failure of positive definiteness must be detected by a quantized block. -/
def QuantizedDetector (θ : G → ℂ) (dmax : ℕ) : Prop :=
  ¬ IsPosDef θ → ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (c : ℂ),
    0 < d ∧ d ≤ dmax ∧ (∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
    (∑ g, θ g • ρ g) = c • 1 ∧ (∑ g, θ g * (ρ g).trace).re ≤ -1

/-- Conditional analytic upgrade in the exact complex-sideband normalization of
Front B. No pointwise nonnegative-coefficient scalar bound is used as a substitute. -/
theorem isPosDef_of_quantized_correlation {θ : G → ℂ} {dmax : ℕ}
    (h : QuantizedDetector θ dmax)
    (corr : ∀ φ : G → ℂ, (∀ g, ‖φ g‖ ≤ 1) →
      3 * (-(groupForm θ φ).re / 2) / 8 < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ)^2)) :
    IsPosDef θ := by
  by_contra hn
  obtain ⟨d, ρ, c, hd, hb, hu, hc, hs⟩ := h hn
  obtain ⟨⟨φ, hφ, hsig⟩, _⟩ := Quantized.quantized_threshold ρ θ c hd hu hc hs
  rw [Quantized.signal_slope_eq] at hsig
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (d : ℝ) ≤ dmax := by exact_mod_cast hb
  have hcomp : 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ)^2) ≤
      3 * (Fintype.card G : ℝ) / (16 * (d : ℝ)^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le hb' _) (by norm_num))
  exact (not_lt_of_ge (hcomp.trans hsig)) (corr φ hφ)

/-- The elementary equivariant route: an autocorrelation has nonnegative
quadratic form if it is realized as a Gram sum on the finite group. -/
theorem isPosDef_of_gram {θ : G → ℂ} {I : Type*} [Fintype I] (f : I → G → ℂ)
    (h : ∀ a b, θ (a * b⁻¹) = ∑ i, star (f i a) * f i b) : IsPosDef θ := by
  intro φ
  change 0 ≤ (groupForm θ φ).re
  classical
  let z (i : I) (a : G) : ℂ := f i a * star (φ a)
  have he : groupForm θ φ = ∑ i : I, star (∑ b : G, z i b) * (∑ b : G, z i b) := by
    unfold groupForm
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b : G, ∑ a : G, θ (a * b⁻¹) * (φ a * star (φ b)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        exact Fintype.sum_equiv (Equiv.mulRight b) _ _ fun g => by simp
      _ = ∑ b : G, ∑ a : G, ∑ i : I, star (z i a) * z i b := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [z, star_mul', star_star]
        ring
      _ = ∑ b : G, ∑ i : I, ∑ a : G, star (z i a) * z i b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [star_sum, Finset.sum_mul]
  rw [he, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by
    generalize ∑ b, z i b = w
    simp [Complex.mul_re]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- A single genuine character pairing is enough to disprove positivity. -/
theorem not_isPosDef_of_negative_trace {θ : G → ℂ} {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (h : (∑ g, θ g * (ρ g).trace).re < 0) :
    ¬ IsPosDef θ :=
  fun hθ => (not_lt_of_ge (matrixTrace_positivePairing ρ θ hθ)) h

/-- The dual inequalities specified by a list of induced-character
multiplicity rows. No character realization is built into this predicate. -/
def MonomialNonneg {k : ℕ} (rows : List (Fin k → ℤ)) (v : Fin k → ℤ) : Prop :=
  ∀ u ∈ rows, 0 ≤ ∑ i, u i * v i

/-- The two minimal-pattern certificates from the `A₅` monomial table.
Coordinates are `(1, 3a, 3b, 4, 5)`, not conjugacy classes. -/
theorem a5_monomial_separation :
    let rows := Shtukas.ArtinFlow.a5Monomials
    let v : Fin 5 → ℤ := ![0, -1, 1, 0, 1]
    let w : Fin 5 → ℤ := ![1, 1, 1, -1, 1]
    (MonomialNonneg rows v ∧ v 1 < 0) ∧ (MonomialNonneg rows w ∧ w 3 < 0) := by
  change
    ((∀ u ∈ Shtukas.ArtinFlow.a5Monomials, 0 ≤ ∑ i : Fin 5, u i * (![0, -1, 1, 0, 1] : Fin 5 → ℤ) i) ∧
      (-1 : ℤ) < 0) ∧
    ((∀ u ∈ Shtukas.ArtinFlow.a5Monomials, 0 ≤ ∑ i : Fin 5, u i * (![1, 1, 1, -1, 1] : Fin 5 → ℤ) i) ∧
      (-1 : ℤ) < 0)
  decide

end Artin
end
end Shtukas.TrackB
