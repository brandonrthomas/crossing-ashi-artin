module

public import Shtukas.FrontBQuantizedThreshold
public import Shtukas.FrontBBrauerOrderCore
public import Shtukas.FrontBExplicitFormula
public import Shtukas.ArtinFlow
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Two separate gates from scalar comparison to Artin cancellation

Provenance: Murty, *Selberg's conjectures and Artin L-functions*, §3; and
`project-zeros/P/M33057`, `M36324`, `M45704`, `M71019`, `M18124`.
Neither a primitive-factor estimate nor an arithmetic realization is an
output of the scalar price interface in this module.
-/

noncomputable section
open Filter
open scoped Topology BigOperators InnerProductSpace

namespace Shtukas.Option4

namespace MurtyGram

/-- Square of the Euclidean norm, not the square of the sup norm on `Fin r → ℂ`. -/
def massSq {r : ℕ} (w : Fin r → ℂ) : ℝ := ∑ i, ‖w i‖ ^ 2

/-- Real part of the complex Gram quadratic form. -/
def quadratic {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (w : Fin r → ℂ) : ℝ :=
  (∑ i, ∑ j, star (w i) * A i j * w j).re

/-- A lower bound on the least eigenvalue in variational form. -/
def Coercive {r : ℕ} (c : ℝ) (A : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ w, c * massSq w ≤ quadratic A w

private theorem massSq_int {r : ℕ} (v : Fin r → ℤ) :
    massSq (fun i => (v i : ℂ)) = ((∑ i, (v i) ^ 2 : ℤ) : ℝ) := by
  simp [massSq, Complex.norm_intCast, sq_abs]

/-- It suffices that the small values and the lower Gram bound hold on a
*joint* cofinal set for each tolerance. Two unrelated cofinal sets do not suffice.
Only the real part matters; no diagonalization is used in this implication. -/
theorem integer_mass_le_one_of_joint {r : ℕ} (G : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℤ) {c : ℝ} (hc : 1 / 2 < c)
    (joint : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      Coercive c (G n) ∧ quadratic (G n) (fun i => (v i : ℂ)) ≤ 1 + ε) :
    (∑ i, (v i) ^ 2) ≤ 1 := by
  by_contra! h
  have hi : (2 : ℤ) ≤ ∑ i, (v i) ^ 2 := by omega
  have hm : (2 : ℝ) ≤ massSq (fun i => (v i : ℂ)) := by rw [massSq_int]; exact_mod_cast hi
  obtain ⟨n, hn, hv⟩ := (joint (c - 1 / 2) (by linarith)).exists
  have hlower := hn (fun i => (v i : ℂ))
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ c by linarith)]

/-- Murty's integer norm step. Convergence to one makes the upper estimate
available on the same indices as the cofinal coercive estimates. -/
theorem integer_mass_le_one {r : ℕ} (G : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℤ) {c : ℝ} (hc : 1 / 2 < c)
    (hlim : Tendsto (fun n => quadratic (G n) (fun i => (v i : ℂ))) atTop (𝓝 1))
    (hcof : ∃ᶠ n : ℕ in atTop, Coercive c (G n)) :
    (∑ i, (v i) ^ 2) ≤ 1 := by
  refine integer_mass_le_one_of_joint G v hc fun ε hε => ?_
  have he := hlim.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))
  exact (hcof.and_eventually he).mono fun _ hn => ⟨hn.1, hn.2.le⟩

private theorem re_diag {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (w : Fin r → ℂ) (i : Fin r) :
    (star (w i) * A i i * w i).re = (A i i).re * ‖w i‖ ^ 2 := by
  rw [show star (w i) * A i i * w i = A i i * (w i * starRingEnd ℂ (w i)) by
    rw [starRingEnd_apply]; ring, Complex.mul_conj, ← Complex.sq_norm, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem re_offdiag {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (w : Fin r → ℂ)
    {η : ℝ} {i j : Fin r} (hη : 0 ≤ η) (hij : ‖A i j‖ ≤ η) :
    -(η * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) ≤ (star (w i) * A i j * w j).re := by
  have hn : ‖star (w i) * A i j * w j‖ ≤ η * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2 := by
    rw [norm_mul, norm_mul, norm_star]
    calc
      _ ≤ ‖w i‖ * η * ‖w j‖ := by gcongr
      _ ≤ _ := by
        have hp := mul_nonneg hη (sq_nonneg (‖w i‖ - ‖w j‖))
        nlinarith only [hp]
  exact (neg_le_neg (Complex.abs_re_le_norm _ |>.trans hn)).trans (neg_abs_le _)

private theorem offdiag_sum {r : ℕ} (b : Fin r → ℝ) (η : ℝ) :
    (∑ i : Fin r, ∑ j : Fin r, if j = i then 0 else η * (b i + b j) / 2) =
      (r - 1 : ℕ) * η * ∑ i, b i := by
  have hs : (∑ i : Fin r, ∑ j : Fin r, if j = i then 0 else η * b i / 2) =
      (r - 1 : ℕ) * (η / 2) * ∑ i, b i := by
    have hrow (i : Fin r) : (∑ j : Fin r, if j = i then 0 else η * b i / 2) =
        (r - 1 : ℕ) * (η * b i / 2) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, add_zero]
      have hconst : ∑ j ∈ Finset.univ.erase i, (if j = i then 0 else η * b i / 2) =
          ∑ _j ∈ Finset.univ.erase i, η * b i / 2 :=
        Finset.sum_congr rfl fun _ hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have ht : (∑ i : Fin r, ∑ j : Fin r, if j = i then 0 else η * b j / 2) =
      (r - 1 : ℕ) * (η / 2) * ∑ i, b i := by
    rw [Finset.sum_comm]
    convert hs using 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases h : i = j <;> simp [h, eq_comm (a := j)]
  calc
    _ = (∑ i : Fin r, ∑ j : Fin r, if j = i then 0 else η * b i / 2) +
        (∑ i : Fin r, ∑ j : Fin r, if j = i then 0 else η * b j / 2) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i <;> simp [h]; ring
    _ = _ := by rw [hs, ht]; ring

/-- Gershgorin row-sum bound, with any pointwise lower bound on the diagonal.
The estimate also applies to the real part of a non-Hermitian matrix form. -/
theorem coercive_of_entry_bounds {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) {b η : ℝ}
    (hη : 0 ≤ η) (hdiag : ∀ i, b ≤ (A i i).re)
    (hoff : ∀ i j, i ≠ j → ‖A i j‖ ≤ η) :
    Coercive (b - (r - 1 : ℕ) * η) A := by
  intro w
  classical
  let f := fun i : Fin r => ‖w i‖ ^ 2
  have hd (i j : Fin r) :
      (if j = i then b * f i else 0) - (if j = i then 0 else η * (f i + f j) / 2) ≤
        (star (w i) * A i j * w j).re := by
    by_cases h : j = i
    · subst j
      simp only [ite_true, sub_zero, re_diag]
      exact mul_le_mul_of_nonneg_right (hdiag i) (by positivity)
    · simpa only [ite_eq_right h, zero_sub] using re_offdiag A w hη (hoff i j (Ne.symm h))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun j _ => hd i j
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  rw [offdiag_sum, ← Finset.mul_sum, ← sub_mul] at hsum
  simpa only [quadratic, massSq, f, Complex.re_sum] using hsum

/-- If the diagonal is *at least* one, the endpoint row-sum constant really works. -/
theorem coercive_at_unit_diagonal {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) {η : ℝ}
    (hη : 0 ≤ η) (hdiag : ∀ i, 1 ≤ (A i i).re)
    (hoff : ∀ i j, i ≠ j → ‖A i j‖ ≤ η) : Coercive (1 - (r - 1 : ℕ) * η) A :=
  coercive_of_entry_bounds A hη hdiag hoff

/-- Convergence of the diagonal to one gives every **strictly smaller** constant,
not necessarily the endpoint `1 - (r-1)*η` on even one index. -/
theorem cofinally_coercive_of_diagonal_limit {r : ℕ} (G : ℕ → Matrix (Fin r) (Fin r) ℂ)
    {η c : ℝ} (hη : 0 ≤ η) (hc : c < 1 - (r - 1 : ℕ) * η)
    (hdiag : ∀ i, Tendsto (fun n => (G n i i).re) atTop (𝓝 1))
    (hoff : ∃ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → ‖G n i j‖ ≤ η) :
    ∃ᶠ n : ℕ in atTop, Coercive c (G n) := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i, c + (r - 1 : ℕ) * η ≤ (G n i i).re := by
    rw [Filter.eventually_all]
    intro i
    exact ((hdiag i).eventually (Ioi_mem_nhds (show c + (r - 1 : ℕ) * η < 1 by linarith))).mono
      fun _ h => h.le
  refine (hoff.and_eventually he).mono fun n ⟨ho, hd⟩ => ?_
  have h := coercive_of_entry_bounds (G n) hη hd ho
  rwa [add_sub_cancel_right] at h

/-- The row-sum gap is strictly above `1/2` under the finite off-diagonal test. -/
theorem row_gap {r : ℕ} (hr : 2 ≤ r) {η : ℝ}
    (hη : η < 1 / (2 * ((r - 1 : ℕ) : ℝ))) :
    1 / 2 < 1 - ((r - 1 : ℕ) : ℝ) * η := by
  have hp : 0 < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
  have hh := (lt_div_iff₀ (show (0 : ℝ) < 2 * ((r - 1 : ℕ) : ℝ) by positivity)).mp hη
  linarith only [hh]

/-- Quantitative Murty criterion from cofinal entrywise bounds and convergent diagonals. -/
theorem integer_mass_le_one_of_offdiag {r : ℕ} (G : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℤ) (hr : 2 ≤ r) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < 1 / (2 * ((r - 1 : ℕ) : ℝ)))
    (hdiag : ∀ i, Tendsto (fun n => (G n i i).re) atTop (𝓝 1))
    (hoff : ∃ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → ‖G n i j‖ ≤ η)
    (hlim : Tendsto (fun n => quadratic (G n) (fun i => (v i : ℂ))) atTop (𝓝 1)) :
    (∑ i, (v i) ^ 2) ≤ 1 := by
  obtain ⟨c, hc, hcu⟩ := exists_between (row_gap hr hη)
  exact integer_mass_le_one G v hc hlim
    (cofinally_coercive_of_diagonal_limit G hη₀ hcu hdiag hoff)

/-- `35` is an upper bound on the number of distinct primitive factors of
the five `A₅` generators, not an assertion that all 35 occur. -/
theorem a5_integer_mass_le_one {r : ℕ} (G : ℕ → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℤ) (hr : r ≤ 35) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 68)
    (hdiag : ∀ i, Tendsto (fun n => (G n i i).re) atTop (𝓝 1))
    (hoff : ∃ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → ‖G n i j‖ ≤ η)
    (hlim : Tendsto (fun n => quadratic (G n) (fun i => (v i : ℂ))) atTop (𝓝 1)) :
    (∑ i, (v i) ^ 2) ≤ 1 := by
  have hc : (1 / 2 : ℝ) < 1 - ((r - 1 : ℕ) : ℝ) * η := by
    have hr' : ((r - 1 : ℕ) : ℝ) ≤ 34 := by exact_mod_cast (show r - 1 ≤ 34 by omega)
    linarith [mul_le_mul_of_nonneg_right hr' hη₀]
  obtain ⟨c, hc, hcu⟩ := exists_between hc
  exact integer_mass_le_one G v hc hlim (cofinally_coercive_of_diagonal_limit G hη₀ hcu hdiag hoff)

/-- The signed standard basis vector (its index and sign will both be determined). -/
def unit {r : ℕ} (i : Fin r) (sign : ℤ) : Fin r → ℤ := fun j => if j = i then sign else 0

private theorem exists_ne_zero_entry {r : ℕ} {v : Fin r → ℤ} (hv : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

private theorem int_sq_pos_of_ne_zero {x : ℤ} (h : x ≠ 0) : 1 ≤ x ^ 2 := by
  have : 0 < x ^ 2 := sq_pos_of_ne_zero h
  omega

/-- A nonzero integer vector of squared norm at most one has exactly one
nonzero entry, and that entry is `+1` or `-1`. -/
theorem existsUnique_signed_unit {r : ℕ} {v : Fin r → ℤ} (hv : v ≠ 0)
    (hn : (∑ i, (v i) ^ 2) ≤ 1) : ∃! i, v = unit i 1 ∨ v = unit i (-1) := by
  classical
  obtain ⟨i, hi⟩ := exists_ne_zero_entry hv
  have hi₁ : 1 ≤ v i ^ 2 := int_sq_pos_of_ne_zero hi
  have hib : v i ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans hn
  have hes : v i = 1 ∨ v i = -1 := by
    have hprod : (v i - 1) * (v i + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h | h <;> omega
  have hother (j : Fin r) (hji : j ≠ i) : v j = 0 := by
    by_contra h
    have hsum := Finset.sum_erase_add Finset.univ (fun k => v k ^ 2) (Finset.mem_univ i)
    have hj : v j ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, v k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    linarith [int_sq_pos_of_ne_zero h]
  have heq : v = unit i (v i) := by
    funext j
    by_cases hj : j = i
    · simp [unit, hj]
    · simp [unit, hj, hother j hj]
  refine ⟨i, ?_, ?_⟩
  · exact hes.imp (fun h => heq.trans (congrArg (unit i) h)) fun h => heq.trans (congrArg (unit i) h)
  · intro j hj
    by_contra hji
    rcases hj with h | h
    · exact hi (by rw [h]; simp [unit, Ne.symm hji])
    · exact hi (by rw [h]; simp [unit, Ne.symm hji])

/-- Additivity of degree on the signed factorization excludes the inverse.
The analytic degree identity is an input, not a consequence of the Gram bound. -/
theorem positive_unit_of_degree {r : ℕ} {v : Fin r → ℤ} (hn : (∑ i, (v i) ^ 2) ≤ 1)
    {d : ℝ} (hd : 0 < d) (degree : Fin r → ℝ) (hdeg : ∀ i, 1 ≤ degree i)
    (hadd : d = ∑ i, (v i : ℝ) * degree i) : ∃! i, v = unit i 1 := by
  have hv : v ≠ 0 := by
    intro h; rw [h] at hadd; simp at hadd; linarith
  obtain ⟨i, hi, uniq⟩ := existsUnique_signed_unit hv hn
  refine ⟨i, hi.resolve_right ?_, fun j hj => uniq j (Or.inl hj)⟩
  intro h
  rw [h] at hadd
  have hs : (∑ j, (unit i (-1) j : ℝ) * degree j) = -degree i := by
    rw [Finset.sum_eq_single i]
    · simp [unit]
    · intro j _ hj; simp [unit, hj]
    · simp
  linarith [hdeg i]

/-- Identification on `Re > 1` with one of the given primitive factors.
The result does not assume unique factorization in the Selberg class. -/
theorem equals_primitive_factor {r : ℕ} {v : Fin r → ℤ} (hn : (∑ i, (v i) ^ 2) ≤ 1)
    {d : ℝ} (hd : 0 < d) (degree : Fin r → ℝ) (hdeg : ∀ i, 1 ≤ degree i)
    (hadd : d = ∑ i, (v i : ℝ) * degree i) (L : ℂ → ℂ) (F : Fin r → ℂ → ℂ)
    (hF : ∀ s, 1 < s.re → L s = ∏ i, F i s ^ v i) :
    ∃ i, v = unit i 1 ∧ ∀ s, 1 < s.re → L s = F i s := by
  obtain ⟨i, hi, -⟩ := positive_unit_of_degree hn hd degree hdeg hadd
  refine ⟨i, hi, fun s hs => ?_⟩
  rw [hF s hs, hi, Finset.prod_eq_single i]
  · simp [unit]
  · intro j _ hj; simp [unit, hj]
  · simp

/-- An identified primitive is entire if it is analytic off `1` and the
possible pole at `1` is removed. In Artin's nontrivial irreducible case the
latter input comes from the trivial-character multiplicity in Brauer induction.
No assertion that every primitive Selberg factor is entire is needed. -/
theorem entire_of_primitive_match {r : ℕ} {L : ℂ → ℂ} {F : Fin r → ℂ → ℂ}
    (hmatch : ∃ i, ∀ s, 1 < s.re → L s = F i s)
    (hGerm : ∀ i, (∀ s, 1 < s.re → L s = F i s) →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f =ᶠ[𝓝[≠] 1] F i)
    (hreg : ∀ i s, s ≠ 1 → AnalyticAt ℂ (F i) s) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s, 1 < s.re → L s = f s := by
  classical
  obtain ⟨i, hi⟩ := hmatch
  obtain ⟨f, hf, heq⟩ := hGerm i hi
  let g : ℂ → ℂ := fun s => if s = 1 then f s else F i s
  refine ⟨g, fun s => ?_, fun s hs => ?_⟩
  · rcases eq_or_ne s 1 with rfl | hn
    · apply (hf.congr ?_).differentiableAt
      change ∀ᶠ z in 𝓝 (1 : ℂ), f z = g z
      rw [← nhdsWithin_univ, ← Set.compl_union_self ({1} : Set ℂ), nhdsWithin_union,
        nhdsWithin_singleton, eventually_sup]
      exact ⟨heq.mono fun z hz => by
        by_cases hh : z = 1 <;> simp [g, hh, hz], by simp [g]⟩
    · apply ((hreg i s hn).congr ?_).differentiableAt
      filter_upwards [isOpen_compl_singleton.mem_nhds (show s ∈ {1}ᶜ from hn)] with z hz
      exact (ite_eq_right (show z ≠ 1 from hz)).symm
  · have hn : s ≠ 1 := by intro h; simp [h] at hs
    simpa [g, hn] using hi s hs

end MurtyGram

open Shtukas.FrontB Matrix

/-- Complete the Murty route for an abstract nontrivial Artin product.
The supplied Selberg factors have entire pole-removed continuations; the
Brauer/GRH package with trivial multiplicity zero removes the possible pole
at `1` of the identified factor, by the analytic identity theorem.
`hmass` can be supplied by any of the quantitative Gram results above. -/
theorem artin_of_primitive_mass {G ι : Type*} [Group G] [Fintype G] [Fintype ι] {r : ℕ}
    (P : BrauerOrderData G ι) (hpos : PositivePairing P.character)
    (hm : groupAverage P.character = 0) (v : Fin r → ℤ) (hmass : (∑ i, (v i) ^ 2) ≤ 1)
    {d : ℝ} (hd : 0 < d) (degree : Fin r → ℝ) (hdeg : ∀ i, 1 ≤ degree i)
    (hadd : d = ∑ i, (v i : ℝ) * degree i) (F : Fin r → ℂ → ℂ)
    (hF : ∀ s, 1 < s.re → P.signedProduct s = ∏ i, F i s ^ v i)
    (completion : ∀ i, ∃ a : ℕ, ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      ∀ s, s ≠ 1 → A s = (s - 1) ^ a * F i s) :
    ∃ i, v = MurtyGram.unit i 1 ∧ ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      ∀ s, 1 < s.re → P.signedProduct s = F i s ∧ P.signedProduct s = L s := by
  obtain ⟨i, hi, hmatch⟩ := MurtyGram.equals_primitive_factor hmass hd degree hdeg hadd _ F hF
  obtain ⟨f, g, hf, hg, hg₂, hg₀, -, hBrauer, -⟩ :=
    P.meromorphicArtinGRH hpos 0 (by simpa using hm)
  have hBrauer' : ∀ s : ℂ, 1 < s.re → P.signedProduct s = f s / g s := by
    simpa only [pow_zero, mul_one, div_one] using hBrauer
  obtain ⟨a, A, hA, ha⟩ := completion i
  have hEq : (fun s => A s * g s) = (fun s : ℂ => (s - 1) ^ a * f s) := by
    have hleft : AnalyticOnNhd ℂ (fun s => A s * g s) Set.univ :=
      fun s _ => (hA.analyticAt s).mul (hg.analyticAt s)
    have hright : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) ^ a * f s) Set.univ :=
      fun s _ => ((analyticAt_id.sub analyticAt_const).pow a).mul (hf.analyticAt s)
    refine hleft.eq_of_eventuallyEq hright (z₀ := (2 : ℂ)) ?_
    have hr : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hr, hg.continuous.continuousAt.eventually_ne hg₂] with s hs hgs
    have hs' : 1 < s.re := hs
    have hs₁ : s ≠ 1 := by intro h; simp [h] at hs'
    have he := (eq_div_iff hgs).mp ((hmatch s hs').symm.trans (hBrauer' s hs'))
    rw [ha s hs₁, mul_assoc, he]
  have hg₁ : g 1 ≠ 0 := by intro h; have he := hg₀ 1 h; norm_num at he
  have hGerm : ∃ l : ℂ → ℂ, AnalyticAt ℂ l 1 ∧ l =ᶠ[𝓝[≠] 1] F i := by
    refine ⟨f / g, (hf.analyticAt 1).div (hg.analyticAt 1) hg₁, ?_⟩
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℂ)) (s := {1}ᶜ),
      mem_nhdsWithin_of_mem_nhds (hg.continuous.continuousAt.eventually_ne hg₁)] with s hs hgs
    have he := congrFun hEq s
    rw [ha s (show s ≠ 1 from hs), mul_assoc] at he
    exact ((eq_div_iff hgs).mpr
      (mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (show s ≠ 1 from hs))) he)).symm
  -- Use a singleton index set for the already identified factor; no removal
  -- of a pole at one is assumed for the other primitive factors.
  obtain ⟨L, hL, hLeq⟩ := MurtyGram.entire_of_primitive_match (F := fun _ : Fin 1 => F i)
    (L := P.signedProduct) ⟨0, hmatch⟩ (fun _ _ => hGerm) (fun _ s hs => by
      have han : AnalyticAt ℂ (fun z => A z / (z - 1) ^ a) s :=
        (hA.analyticAt s).div ((analyticAt_id.sub analyticAt_const).pow a)
          (pow_ne_zero _ (sub_ne_zero.mpr hs))
      refine han.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds (show s ∈ {1}ᶜ from hs)] with z hz
      exact (div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ 1 from hz)))).mpr
        ((ha z hz).trans (mul_comm _ _)))
  exact ⟨i, hi, L, hL, fun s hs => ⟨hmatch s hs, hLeq s hs⟩⟩

section Equivariant

variable {G : Type*} [Group G] [Fintype G]

/-- Hermitian symmetry is an independent input when using the real-part-only
predicate `IsPosDef`. It holds for the arithmetic residue kernels. -/
def HermitianKernel (θ : G → ℂ) : Prop := ∀ g, star (θ g) = θ g⁻¹

private theorem groupForm_entries (θ φ : G → ℂ) :
    groupForm θ φ = ∑ a, ∑ b, θ (a * b⁻¹) * φ a * star (φ b) := by
  unfold groupForm
  simp_rw [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := Equiv.sum_comp (Equiv.mulRight b) (fun a => θ (a * b⁻¹) * (φ a * star (φ b)))
  change (∑ a, θ (a * b * b⁻¹) * (φ (a * b) * star (φ b))) = _ at h
  simpa only [mul_inv_cancel_right, starRingEnd_apply] using h

/-- The minimal *exact* Gram interface is one stationary orbit per residue
kernel. Invariance under simultaneous right translation follows from the
Gram law. This is a consumer-side description; it does not realize any
Frobenius table or yield the archive's stronger `ShiftedPrimePowerBound`. -/
structure MinimalEquivariantHost (G H : Type*) [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (θ : G → ℂ) where
  orbit : G → H
  gram : ∀ a b, ⟪orbit a, orbit b⟫_ℂ = θ (a * b⁻¹)

namespace MinimalEquivariantHost

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {θ : G → ℂ}

/-- A unitary orbit gives the stationary Gram law. The inverse in the orbit
is needed for the left-autocorrelation convention in `groupForm`. -/
def ofUnitaryOrbit (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) :
    MinimalEquivariantHost G H (fun g => ⟪v, ρ g v⟫_ℂ) where
  orbit a := ρ a⁻¹ v
  gram a b := by
    rw [← (ρ a).inner_map_map]
    have hm (g : G) : ρ a (ρ g v) = ρ (a * g) v := by rw [map_mul]; rfl
    rw [hm, hm, mul_inv_cancel, map_one]
    rfl

/-- The stationary Gram form is literally a squared Hilbert norm. -/
theorem groupForm_eq_variance (P : MinimalEquivariantHost G H θ) (φ : G → ℂ) :
    groupForm θ φ = (‖∑ a, star (φ a) • P.orbit a‖ ^ 2 : ℝ) := by
  let v : H := ∑ a, star (φ a) • P.orbit a
  have hv : ⟪v, v⟫_ℂ = (‖v‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  change _ = ((‖v‖ ^ 2 : ℝ) : ℂ)
  rw [← hv]
  dsimp only [v]
  simp_rw [groupForm_entries, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_star, P.gram]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Gram positivity in the exact unnormalized convention required by Front B. -/
theorem isPosDef (P : MinimalEquivariantHost G H θ) : IsPosDef θ := by
  intro φ
  change 0 ≤ (groupForm θ φ).re
  rw [P.groupForm_eq_variance, Complex.ofReal_re]
  positivity

omit [Fintype G] in
/-- The Gram realization forces the Hermitian identity, not only positivity
of the real part of the quadratic form. -/
theorem hermitian (P : MinimalEquivariantHost G H θ) : HermitianKernel θ := by
  intro g
  simpa only [P.gram, inv_one, mul_one, one_mul, starRingEnd_apply] using
    (inner_conj_symm (𝕜 := ℂ) (P.orbit 1) (P.orbit g))

end MinimalEquivariantHost

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
set_option maxHeartbeats 800000 in
/-- For a Hermitian kernel, no infinite-dimensional geometry is required to
*represent* positivity: square-root the finite `|G| × |G|` Gram matrix. This
converse is not a way to prove arithmetic positivity without an input. -/
theorem finite_host_of_isPosDef {θ : G → ℂ} (hHerm : HermitianKernel θ) (hpos : IsPosDef θ) :
    Nonempty (MinimalEquivariantHost G (EuclideanSpace ℂ G) θ) := by
  classical
  let K : Matrix G G ℂ := Matrix.of fun a b => θ (a * b⁻¹)
  have hK : K.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    change star (θ (j * i⁻¹)) = θ (i * j⁻¹)
    rw [hHerm, _root_.mul_inv_rev, inv_inv]
  have hf (w : G → ℂ) : (star w ⬝ᵥ K *ᵥ w) = groupForm θ (fun i => star (w i)) := by
    rw [groupForm_entries]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, K, Matrix.of_apply, star_star]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hK₀ : 0 ≤ K := Matrix.nonneg_iff_posSemidef.mpr <|
    Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr fun w => by
      rw [Complex.nonneg_iff]
      exact ⟨by
        rw [hf]
        simpa only [groupForm, starRingEnd_apply] using hpos (fun i => star (w i)),
        (hK.im_star_dotProduct_mulVec_self w).symm⟩
  let S := CFC.sqrt K
  have hS : Sᴴ * S = K := by
    have hS₀ : 0 ≤ S := CFC.sqrt_nonneg K
    have hstar : Sᴴ = S := (Matrix.star_eq_conjTranspose S).symm.trans hS₀.isSelfAdjoint.star_eq
    exact (congrArg (fun M : Matrix G G ℂ => M * S) hstar).trans (CFC.sqrt_mul_sqrt_self K hK₀)
  refine ⟨⟨fun a => WithLp.toLp 2 (fun z => S z a), fun a b => ?_⟩⟩
  change ⟪WithLp.toLp 2 (fun z => S z a), WithLp.toLp 2 (fun z => S z b)⟫_ℂ = K a b
  rw [← hS]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, starRingEnd_apply, mul_comm]

/-- Exact structural characterization at a Hermitian residue kernel. -/
theorem isPosDef_iff_finite_host {θ : G → ℂ} (hHerm : HermitianKernel θ) :
    IsPosDef θ ↔ Nonempty (MinimalEquivariantHost G (EuclideanSpace ℂ G) θ) :=
  ⟨finite_host_of_isPosDef hHerm, fun ⟨host⟩ => host.isPosDef⟩

/-- The existing Alpöge route supplies the same small host *after* producing
its arithmetic correlation bound. This adapter forgets all lattice data; it
does not assert the converse or construct the shifted correlation bound. -/
theorem finite_host_of_shifted_prime_powers {sh : G → ℕ → ℝ} (D : ClassLogDerivatives sh)
    (hSpectral : SpectralInput D) (hContour : PrimeContourInput D)
    (hzero : ∑ σ, D.theta 0 σ = 0) (hApprox : ApproximationFromCorrelation sh)
    (hCorr : ShiftedPrimePowerBound sh) (hGood : FrobeniusWeights sh)
    (γ : ℝ) (hHerm : HermitianKernel (D.theta γ)) :
    Nonempty (MinimalEquivariantHost G (EuclideanSpace ℂ G) (D.theta γ)) :=
  finite_host_of_isPosDef hHerm
    (posDef_from_shifted_prime_powers D hSpectral hContour hzero hApprox hCorr hGood γ)

/-- A scalar positive mean can consume squared moduli. It becomes an Artin
gate only when the covariance of the *common* sample functions is matched
to the residue kernel. `positive` is the property of the complexification
of a real positive mean on bounded functions; `matched` is extra data. -/
theorem posDef_of_matched_mean {Ω : Type*} {θ : G → ℂ}
    (M : (Ω → ℂ) →ₗ[ℂ] ℂ)
    (positive : ∀ q : Ω → ℂ, (∃ b : ℝ, ∀ ω, ‖q ω‖ ≤ b) →
      0 ≤ (M (fun ω => star (q ω) * q ω)).re)
    (u : G → Ω → ℂ) (bounded : ∀ a, ∃ b : ℝ, ∀ ω, ‖u a ω‖ ≤ b)
    (matched : ∀ a b, M (fun ω => star (u a ω) * u b ω) = θ (a * b⁻¹)) : IsPosDef θ := by
  classical
  choose B hB using bounded
  intro φ
  change 0 ≤ (groupForm θ φ).re
  let q : Ω → ℂ := fun ω => ∑ a, star (φ a) * u a ω
  have hq : ∃ b : ℝ, ∀ ω, ‖q ω‖ ≤ b := by
    refine ⟨∑ a, ‖φ a‖ * B a, fun ω => (norm_sum_le _ _).trans ?_⟩
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hB a ω) (norm_nonneg _)
  have he : (fun ω => star (q ω) * q ω) =
      ∑ a, ∑ b, (φ a * star (φ b)) • (fun ω => star (u a ω) * u b ω) := by
    funext ω
    simp only [q, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul, star_star,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have heq : M (fun ω => star (q ω) * q ω) = groupForm θ φ := by
    rw [he, groupForm_entries]
    simp only [map_sum, map_smul, matched, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← heq]
  exact positive q hq

/-- Abstract separation: even keeping the scalar trivial channel and the
identity entry, two distinct nonidentity involutions leave a missing quadratic
channel. This is a statement about visible data, not about zeta divisors. -/
theorem scalar_channels_do_not_detect_posDef {t s : G} (ht : t ≠ 1) (hs : s ≠ 1) (hts : t ≠ s)
    (ht₂ : t * t = 1) (hs₂ : s * s = 1) :
    ∃ θ : G → ℂ, HermitianKernel θ ∧ θ 1 = 0 ∧ (∑ g, θ g) = 0 ∧ ¬ IsPosDef θ := by
  classical
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht₂
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs₂
  let θ : G → ℂ := fun g => (if g = s then 1 else 0) - (if g = t then 1 else 0)
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro g
    have h1 : g⁻¹ = t ↔ g = t := by rw [inv_eq_iff_eq_inv, htinv]
    have h2 : g⁻¹ = s ↔ g = s := by rw [inv_eq_iff_eq_inv, hsinv]
    simp only [θ, h1, h2]
    split <;> split <;> simp
  · simp [θ, Ne.symm ht, Ne.symm hs]
  · simp [θ, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  · intro hpos
    let φ : G → ℂ := fun g => if g = 1 ∨ g = t then 1 else 0
    let corr : G → ℂ := fun a => ∑ b, φ (a * b) * starRingEnd ℂ (φ b)
    have htotal : groupForm θ φ = corr s - corr t := by
      change ∑ a, θ a * corr a = _
      simp only [θ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hcorr (a : G) : corr a = φ a + φ (a * t) := by
      unfold corr
      have hterm (b : G) : φ (a * b) * starRingEnd ℂ (φ b) =
          (if b = 1 then φ a else 0) + (if b = t then φ (a * t) else 0) := by
        by_cases h1 : b = 1
        · subst b; simp [φ, Ne.symm ht]
        · by_cases h2 : b = t
          · subst b; simp [φ, ht]
          · simp [φ, h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hst : s * t ≠ 1 := by intro h; exact hts (mul_right_cancel (h.trans ht₂.symm)).symm
    have hst' : s * t ≠ t := by intro h; apply hs; exact mul_right_cancel (h.trans (one_mul t).symm)
    have h := hpos φ
    change 0 ≤ (groupForm θ φ).re at h
    rw [htotal, hcorr, hcorr, ht₂] at h
    norm_num [φ, hs, Ne.symm hts, hst, hst'] at h

end Equivariant

/-- On the promoted `A₅` multiplicity table, these two local order vectors
agree on every permutation-character row (detected by trivial multiplicity
one). Both satisfy every monomial inequality, but only one is nonnegative
in all irreducible coordinates. This is a finite separation, not a pair of
actual zeta or Artin divisors. -/
theorem a5_same_dedekind_orders :
    let good : Fin 5 → ℤ := ![0, 0, 0, 0, 1]
    let bad : Fin 5 → ℤ := ![0, -1, 1, 0, 1]
    (∀ i, 0 ≤ good i) ∧ bad 1 < 0 ∧
      (∀ u ∈ Shtukas.ArtinFlow.a5Monomials, 0 ≤ ∑ i, u i * bad i) ∧
      (∀ u ∈ Shtukas.ArtinFlow.a5Monomials, u 0 = 1 → ∑ i, u i * good i = ∑ i, u i * bad i) := by
  decide

section QuantizedArtin

variable {G : Type*} [Group G] [Fintype G]

/-- Finite Fourier data detecting a negative integral order on a unitary block.
`scalar_action` follows from centrality and Schur's lemma; the negative sign
uses the matched arithmetic residue and its integrality. -/
structure NegativeBlock (θ : G → ℂ) (d : ℕ) where
  rep : G →* Matrix (Fin d) (Fin d) ℂ
  dim_pos : 0 < d
  unitary : ∀ g, rep g ∈ Matrix.unitaryGroup (Fin d) ℂ
  scalar : ℂ
  scalar_action : ∑ g, θ g • rep g = scalar • 1
  pairing_le : (∑ g, θ g * (rep g).trace).re ≤ -1

/-- The actual residue data must detect every failure of positivity on a
unitary block of dimension at most `dmax`. No detection is inferred from scalar ERH. -/
def DetectsBelow (θ : G → ℂ) (dmax : ℕ) : Prop :=
  ¬ IsPosDef θ → ∃ d ≤ dmax, Nonempty (NegativeBlock θ d)

/-- `M71019` normalization at a nonzero height, after the perturbation allowance. -/
def complexSlope (θ φ : G → ℂ) : ℝ := 3 * (-(groupForm θ φ).re / 2) / 8

/-- `M71019` normalization at height zero (the test may use real amplitudes). -/
def realSlope (θ : G → ℂ) (x : G → ℝ) : ℝ :=
  3 * (-(groupForm θ (fun g => (x g : ℂ))).re) / 8

private theorem threshold_mono (N : ℝ) (hN : 0 ≤ N) {d dmax : ℕ}
    (hd : 0 < d) (hdd : d ≤ dmax) :
    3 * N / (16 * (dmax : ℝ) ^ 2) ≤ 3 * N / (16 * (d : ℝ) ^ 2) := by
  have h : (d : ℝ) ≤ dmax := by exact_mod_cast hdd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

private theorem NegativeBlock.complex_witness {θ : G → ℂ} {d : ℕ} (W : NegativeBlock θ d) :
    ∃ φ, (∀ g, ‖φ g‖ ≤ 1) ∧
      3 * (Fintype.card G : ℝ) / (16 * (d : ℝ) ^ 2) ≤ complexSlope θ φ := by
  obtain ⟨⟨φ, hφ, h⟩, -⟩ := Quantized.quantized_threshold W.rep θ W.scalar W.dim_pos W.unitary
    W.scalar_action W.pairing_le
  exact ⟨φ, hφ, by simpa only [Quantized.signal_slope_eq, complexSlope] using h⟩

private theorem NegativeBlock.real_witness {θ : G → ℂ} {d : ℕ} (W : NegativeBlock θ d)
    (r : G → ℝ) (hr : θ = fun g => (r g : ℂ)) :
    ∃ x, (∀ g, |x g| ≤ 1) ∧
      3 * (Fintype.card G : ℝ) / (16 * (d : ℝ) ^ 2) ≤ realSlope θ x := by
  obtain ⟨-, hReal⟩ := Quantized.quantized_threshold W.rep θ W.scalar W.dim_pos W.unitary
    W.scalar_action W.pairing_le
  obtain ⟨x, hx, h⟩ := hReal r hr
  exact ⟨x, hx, by simpa only [Quantized.signal_slope_eq, realSlope] using h⟩

/-- One-sided finite-error comparison with a positive model suffices. Here the
error is measured in *slope* units; the model need not be close entrywise. -/
theorem posDef_of_complex_agreement {θ model : G → ℂ} {dmax : ℕ} {κ : ℝ}
    (hModel : IsPosDef model) (detect : DetectsBelow θ dmax)
    (hκ : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (hAgree : ∀ φ, (∀ g, ‖φ g‖ ≤ 1) → complexSlope θ φ ≤ complexSlope model φ + κ) :
    IsPosDef θ := by
  by_contra hθ
  obtain ⟨d, hdd, ⟨W⟩⟩ := detect hθ
  obtain ⟨φ, hφ, hw⟩ := W.complex_witness
  have hm : 0 ≤ (groupForm model φ).re := hModel φ
  have ht := threshold_mono (Fintype.card G) (by positivity) W.dim_pos hdd
  have h := hAgree φ hφ
  unfold complexSlope at h hw
  linarith only [hκ, ht, hm, h, hw]

set_option maxHeartbeats 600000 in
/-- Real-kernel version of the same gate using the real half-witness. In
particular the height-zero branch does not assume access to complex probes. -/
theorem posDef_of_real_agreement {θ model : G → ℂ} {dmax : ℕ} {κ : ℝ}
    (hModel : IsPosDef model) (detect : DetectsBelow θ dmax) (r : G → ℝ)
    (hr : θ = fun g => (r g : ℂ))
    (hκ : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (hAgree : ∀ x, (∀ g, |x g| ≤ 1) → realSlope θ x ≤ realSlope model x + κ) :
    IsPosDef θ := by
  by_contra hθ
  obtain ⟨d, hdd, ⟨W⟩⟩ := detect hθ
  obtain ⟨x, hx, hw⟩ := W.real_witness r hr
  have hm := hModel (fun g => (x g : ℂ))
  change 0 ≤ (groupForm model (fun g => (x g : ℂ))).re at hm
  have ht := threshold_mono (Fintype.card G) (by positivity) W.dim_pos hdd
  have h := hAgree x hx
  unfold realSlope at h hw
  linarith only [hκ, ht, hm, h, hw]

/-- A lower envelope from the explicit formula and a cofinal upper estimate
on the same normalized packets suffice; there is no two-sided limit premise. -/
theorem slope_le_of_cofinal_excess {s κ : ℝ} (excess : ℕ → ℝ)
    (hLow : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, s - ε ≤ excess n)
    (hUp : ∃ᶠ n in atTop, excess n ≤ κ) : s ≤ κ := by
  by_contra! h
  obtain ⟨n, hu, hl⟩ := (hUp.and_eventually (hLow ((s - κ) / 2) (by linarith))).exists
  linarith only [h, hu, hl]

/-- Insert a normalized packet estimate between the explicit formula and the
variance gate. The lower envelope concerns the actual residue kernel; the
upper bound is needed only on cofinal indices for each bounded test. -/
theorem posDef_of_cofinal_complex_packets {θ model : G → ℂ} {dmax : ℕ} {κ : ℝ}
    (hModel : IsPosDef model) (detect : DetectsBelow θ dmax)
    (hκ : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (excess : (G → ℂ) → ℕ → ℝ)
    (hLow : ∀ φ, (∀ g, ‖φ g‖ ≤ 1) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, complexSlope θ φ - ε ≤ excess φ n)
    (hUp : ∀ φ, (∀ g, ‖φ g‖ ≤ 1) →
      ∃ᶠ n in atTop, excess φ n ≤ complexSlope model φ + κ) : IsPosDef θ :=
  posDef_of_complex_agreement hModel detect hκ fun φ hφ =>
    slope_le_of_cofinal_excess (excess φ) (hLow φ hφ) (hUp φ hφ)

/-- A pure-block witness for the *direct smooth* packet normalization. The
energy bound improves the general unitary matrix-coefficient bound. -/
structure PureSignal (θ : G → ℂ) (d : ℕ) (E : ℝ) where
  test : G → ℂ
  bounded : ∀ g, ‖test g‖ ≤ 1
  energy : E ≤ ∑ g, ‖test g‖ ^ 2
  eigenvalue : ℂ
  eigen : ∀ b, ∑ a, θ a * test (a * b) = eigenvalue * test b
  dim_pos : 0 < d
  negative_order : eigenvalue.re ≤ -(1 / (d : ℝ))

/-- The direct smooth coefficient at nonzero height; it is **not** `complexSlope`. -/
def smoothSlope (θ φ : G → ℂ) : ℝ := -(groupForm θ φ).re / 4

/-- Direct packet signal for a pure eigenvector. The real zero-height packet
uses `-Re Q/2` instead of `-Re Q/4`. -/
theorem PureSignal.smooth_gap {θ : G → ℂ} {d : ℕ} {E : ℝ} (W : PureSignal θ d E) :
    E / (4 * (d : ℝ)) ≤ smoothSlope θ W.test := by
  have hd : (0 : ℝ) < d := by exact_mod_cast W.dim_pos
  have hn : 0 ≤ ∑ g, ‖W.test g‖ ^ 2 := by positivity
  have hs := mul_le_mul_of_nonneg_right W.negative_order hn
  have he := mul_le_mul_of_nonneg_right W.energy (by positivity : 0 ≤ 1 / (d : ℝ))
  unfold smoothSlope
  rw [Quantized.groupForm_of_eigen θ W.test W.eigenvalue W.eigen, ← Complex.ofReal_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ = (E * (1 / (d : ℝ))) / 4 := by ring
    _ ≤ _ := by linarith only [hs, he]

/-- At zero height, the real half-witness costs a factor of two in the
quadratic form but gains exactly that factor back in the smooth normalization. -/
theorem PureSignal.smooth_real_gap {θ : G → ℂ} {d : ℕ} {E : ℝ} (W : PureSignal θ d E)
    (r : G → ℝ) (hr : θ = fun g => (r g : ℂ)) :
    ∃ x : G → ℝ, (∀ g, |x g| ≤ 1) ∧
      E / (4 * (d : ℝ)) ≤ -(groupForm θ (fun g => (x g : ℂ))).re / 2 := by
  obtain ⟨x, hx, hq⟩ := Quantized.exists_real_half_witness r W.test
  have h := W.smooth_gap
  rw [← hr] at hq
  refine ⟨x, fun g => (hx g).trans (W.bounded g), ?_⟩
  unfold smoothSlope at h
  linarith only [h, hq]

/-- The sense in which the sharper `A₅` constants suffice: the other blocks
must be excluded or covered, and a pole in the four (respectively, either
three) must be detected by a pure test of squared mass at least 60 (resp. 50).
These are separate per-block budgets in the smooth packet normalization. -/
theorem posDef_of_a5_smooth_agreement {θ model : G → ℂ} {κ₄ κ₃ : ℝ}
    (hModel : IsPosDef model)
    (detect : ¬ IsPosDef θ → Nonempty (PureSignal θ 4 60) ∨ Nonempty (PureSignal θ 3 50))
    (hκ₄ : κ₄ < 15 / 4) (hκ₃ : κ₃ < 25 / 6)
    (h₄ : ∀ W : PureSignal θ 4 60, smoothSlope θ W.test ≤ smoothSlope model W.test + κ₄)
    (h₃ : ∀ W : PureSignal θ 3 50, smoothSlope θ W.test ≤ smoothSlope model W.test + κ₃) :
    IsPosDef θ := by
  by_contra hθ
  rcases detect hθ with ⟨⟨W⟩⟩ | ⟨⟨W⟩⟩
  · have hw : (15 / 4 : ℝ) ≤ smoothSlope θ W.test := by convert W.smooth_gap using 1; norm_num
    have hm : 0 ≤ (groupForm model W.test).re := hModel _
    have hb := h₄ W
    unfold smoothSlope at hw hb
    linarith only [hw, hm, hb, hκ₄]
  · have hw : (25 / 6 : ℝ) ≤ smoothSlope θ W.test := by convert W.smooth_gap using 1; norm_num
    have hm : 0 ≤ (groupForm model W.test).re := hModel _
    have hb := h₃ W
    unfold smoothSlope at hw hb
    linarith only [hw, hm, hb, hκ₃]

variable {ι : Type*} [Fintype ι]

/-- Consume the exact Gram gates at every critical height, with the same residue
kernel that pairs with the Brauer factors. The off-line GRH and analytic input
are already in `BrauerOrderData`. -/
theorem artin_of_equivariant_host {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : BrauerOrderData G ι) (hpos : PositivePairing P.character) (m : ℕ)
    (hm : groupAverage P.character = (m : ℂ)) (θ : ℝ → G → ℂ)
    (host : ∀ γ, MinimalEquivariantHost G H (θ γ))
    (hOrder : ∀ γ : ℝ, ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, θ γ g * inducedCharacter (P.H i) (P.ψ i) g) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s, 1 < s.re → P.signedProduct s / (s - 1) ^ m = f s / (s - 1) ^ m) :=
  P.artinHolomorphyCore hpos m hm θ (fun γ => (host γ).isPosDef) hOrder

/-- The conditional Stage-3 shortcut: a positive comparison model and a strict
slope budget on the actual critical-height residue kernels. The real branch
can replace the complex input at zero via `posDef_of_real_agreement`. -/
theorem artin_of_quantized_agreement (P : BrauerOrderData G ι) (hpos : PositivePairing P.character)
    (m : ℕ) (hm : groupAverage P.character = (m : ℂ)) (θ model : ℝ → G → ℂ)
    (hModel : ∀ γ, IsPosDef (model γ)) (dmax : ℕ) (detect : ∀ γ, DetectsBelow (θ γ) dmax)
    (κ : ℝ) (hκ : κ < 3 * (Fintype.card G : ℝ) / (16 * (dmax : ℝ) ^ 2))
    (hAgree : ∀ γ φ, (∀ g, ‖φ g‖ ≤ 1) → complexSlope (θ γ) φ ≤ complexSlope (model γ) φ + κ)
    (hOrder : ∀ γ : ℝ, ∀ i, (analyticOrderNatAt (P.F i) (1 / 2 + γ * Complex.I) : ℂ) =
      ∑ g, θ γ g * inducedCharacter (P.H i) (P.ψ i) g) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s, 1 < s.re → P.signedProduct s / (s - 1) ^ m = f s / (s - 1) ^ m) :=
  P.artinHolomorphyCore hpos m hm θ
    (fun γ => posDef_of_complex_agreement (hModel γ) (detect γ) hκ (hAgree γ)) hOrder

end QuantizedArtin

end Shtukas.Option4
