module

public import Shtukas.Stage3iEq4Aux

@[expose] public section

/-!
# Equation (2) for a lifted finite list, with explicit majorants (Sections 4.2–4.5)

For integer heights `w_i ≤ Z = 2^κ`, `J ≥ 1` steps and a cutoff `X` beyond every interval, the
replicated chain comparison for the lifted list gives
`Q C_E(q) ≤ Q b(q) r(q)/e + self + res + bill` with
* `self ≤ Q s ∑_i (w_i² c₁ e^{-t_i} β_i log(2/β_i) + 12 |G_E| Z² e^{-t_i} β_i² log(2/β_i))`,
  `c₁ = |δ_E|/4 + 2` (gamma self term, discriminant term, archimedean cross kernel);
* `res = Q (s ∑_i 4 J Z² |W_E(D̂_{X,i})| + 2 J (1 + Z/J)² ∑_m |W_E(S_m)|)` (dispersion);
* `bill ≤ 2 Q M (J+1) Z B Λ_J` (row norms).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter
open Shtukas.Tier1

noncomputable section

open Classical

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}

/-- `e^{-t} β log(2/β)`. -/
def phiCost (t β : ℝ) : ℝ := Real.exp (-t) * β * Real.log (2 / β)

/-- `e^{-t} β² log(2/β)`. -/
def psiCost (t β : ℝ) : ℝ := Real.exp (-t) * β ^ 2 * Real.log (2 / β)

/-- The row-norm logarithm `Λ_J`. -/
def billLog (M J : ℕ) : ℝ :=
  max 0 (Real.log (Real.sqrt (M * (J + 1) : ℕ) * Real.sqrt ((J + 2) * M : ℕ)))

theorem liftIdx_nonempty {ι : Type} [Fintype ι] [Nonempty ι] (τ : ι → L ≃ₐ[ℚ] L) :
    0 < Fintype.card (LiftIdx τ E) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨g, hg⟩ := resHom_surjective L E (τ i)
  exact Fintype.card_pos_iff.mpr ⟨⟨i, g, hg⟩⟩

theorem bill_combine {M J : ℕ} (Q Z B Λ c₁ : ℝ) (c₂ P : Fin M → ℝ) (hQ0 : 0 ≤ Q)
    (hP0 : ∀ m, 0 ≤ P m) (hPQ : ∀ m, P m ≤ Q) (h1 : c₁ ≤ M * (J + 1) * (Z * B * Λ))
    (h2 : ∀ m, c₂ m ≤ (J + 1) * (Z * B * Λ)) (h0 : 0 ≤ Z * B * Λ) :
    Q * c₁ + ∑ m, P m * c₂ m ≤ 2 * Q * M * (J + 1) * Z * B * Λ := by
  have e2 : ∑ m, P m * c₂ m ≤ ∑ _m : Fin M, Q * ((J + 1) * (Z * B * Λ)) :=
    Finset.sum_le_sum fun m _ => (mul_le_mul_of_nonneg_left (h2 m) (hP0 m)).trans
      (mul_le_mul_of_nonneg_right (hPQ m) (by positivity))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
  have e1 := mul_le_mul_of_nonneg_left h1 hQ0
  calc _ ≤ Q * (M * (J + 1) * (Z * B * Λ)) + M * (Q * ((J + 1) * (Z * B * Λ))) :=
        add_le_add e1 e2
    _ = 2 * Q * M * (J + 1) * Z * B * Λ := by ring

variable (C : ScalarFilteredJetComparison L E K archReal)

/-- **Equation (2) for a lifted list** with explicit majorants. -/
theorem list_equation_two {ι : Type} [Fintype ι] [Nonempty ι] (τ : ι → L ≃ₐ[ℚ] L)
    (t β : ι → ℝ) (hβ : ∀ i, 0 < β i ∧ β i ≤ 1 / 8)
    (hdisj : ∀ i j, i ≠ j → τ i = τ j → Disjoint (Ico (t i) (t i + β i)) (Ico (t j) (t j + β j)))
    {J Z κ : ℕ} (hJ : 0 < J) (hZ : Z = 2 ^ κ) (hκ : 1 ≤ κ) (w : ι → ℕ) (hwZ : ∀ i, w i ≤ Z)
    (X : ℝ) (hX : ∀ i, Real.exp (t i) * Real.exp (β i) ≤ X) :
    ((linDescent J Z 0).highMixed : ℝ) *
        C.contact (liftedProf τ t β E (fun i => (w i : ℝ)))
          (liftedProf τ t β E (fun i => (w i : ℝ))) ≤
      ((linDescent J Z 0).highMixed : ℝ) *
          (width (liftedProf τ t β E (fun i => (w i : ℝ))) *
            mass (liftedProf τ t β E (fun i => (w i : ℝ))) / absDeg E) +
        ((linDescent J Z 0).highMixed : ℝ) * ((relDeg L E : ℝ) * ∑ i,
          ((w i : ℝ) ^ 2 * (|C.delta| / 4 + 2) * phiCost (t i) (β i) +
            12 * Fintype.card (E ≃ₐ[ℚ] E) * (Z : ℝ) ^ 2 * psiCost (t i) (β i))) +
        ((linDescent J Z 0).highMixed : ℝ) * ((relDeg L E : ℝ) * ∑ i,
            4 * J * (Z : ℝ) ^ 2 * |C.energy (dProf (t i) (β i) X (hβ i).1)
              (dProf (t i) (β i) X (hβ i).1)| +
          2 * J * (1 + (Z : ℝ) / J) ^ 2 * ∑ x : LiftIdx τ E,
            |C.energy (sProf x.2.1 (t x.1) (β x.1)) (sProf x.2.1 (t x.1) (β x.1))|) +
        2 * ((linDescent J Z 0).highMixed : ℝ) * Fintype.card (LiftIdx τ E) * (J + 1) * Z *
          (Fintype.card (E ≃ₐ[ℚ] E) * ∑ i, Real.exp (-t i)) *
          billLog (Fintype.card (LiftIdx τ E)) J := by
  set M := Fintype.card (LiftIdx τ E) with hMdef
  have hM : 0 < M := liftIdx_nonempty τ
  have hZ0 : 0 < Z := by rw [hZ]; exact pow_pos two_pos κ
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ0
  obtain ⟨eqv, -⟩ : ∃ eqv : Fin M ≃ LiftIdx τ E, True :=
    ⟨(Fintype.equivFin (LiftIdx τ E)).symm, trivial⟩
  set b := linDescent J Z 0 with hbdef
  obtain ⟨a, hadef⟩ : ∃ a : Fin M → Stage3d.Descent J,
      a = fun m => linDescent J Z (w (eqv m).1) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Fin M → Adm (E ≃ₐ[ℚ] E),
      S = fun m => sProf (eqv m).2.1 (t (eqv m).1) (β (eqv m).1) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Fin M → Adm (E ≃ₐ[ℚ] E),
      D = fun m => dProf (t (eqv m).1) (β (eqv m).1) X (hβ (eqv m).1).1 := ⟨_, rfl⟩
  have ha : ∀ m, (a m).order 0 = Z := fun m => by
    rw [hadef]; exact linDescent_zero hJ (hwZ _)
  have haJ : ∀ m, (a m).order J = w (eqv m).1 := fun m => by
    rw [hadef]; exact linDescent_last J Z _
  have hb : b.order 0 = Z := linDescent_zero hJ (Nat.zero_le Z)
  have hb0 : b.order J = 0 := linDescent_last J Z 0
  have hda : ∀ m j, j < J → ((a m).drop j : ℝ) ≤ 1 + (Z : ℝ) / J := fun m j hj => by
    rw [hadef]; exact linDescent_drop hJ (hwZ _) hj
  have hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ) / J := fun j hj =>
    linDescent_drop hJ (Nat.zero_le Z) hj
  have hS : ∀ m g t', (S m).1 g t' = 0 ∨ (S m).1 g t' = 1 := fun m g t' => by
    rw [hSdef]; exact sProf_values _ _ _ g t'
  have hD : ∀ m g t', (D m).1 g t' = 0 ∨ (D m).1 g t' = 1 := fun m g t' => by
    rw [hDdef]; exact dProf_values _ _ _ _ g t'
  have hSDle : ∀ m g t', (S m).1 g t' ≤ (D m).1 g t' := fun m g t' => by
    rw [hSdef, hDdef]
    exact sProf_le_dProf _ (hβ _).1 (hβ _).2 (hX _) g t'
  have hSD : ∀ m g t', (S m).1 g t' = 1 → (D m).1 g t' = 1 := fun m g t' h => by
    have := hSDle m g t'; rw [h] at this
    rcases hD m g t' with h' | h' <;> [linarith; exact h']
  have hsep : ∀ g t' m m', (S m).1 g t' = 1 → (S m').1 g t' = 1 → m = m' := by
    intro g t' m m' h1 h2
    rw [hSdef] at h1 h2
    obtain ⟨hg1, ht1⟩ := intervalProf_eq_one.mp h1
    obtain ⟨hg2, ht2⟩ := intervalProf_eq_one.mp h2
    apply eqv.injective
    by_cases hi : (eqv m).1 = (eqv m').1
    · exact Sigma.subtype_ext hi (hg1.symm.trans hg2)
    · exfalso
      have hτ : τ (eqv m).1 = τ (eqv m').1 := by
        rw [← (eqv m).2.2, ← (eqv m').2.2, ← hg1, ← hg2]
      exact Set.disjoint_left.mp (hdisj _ _ hi hτ) ht1 ht2
  have hrep := replication_bound C hM hJ hZ hκ a b ha hb hb0 hda hdb S D
    (fun m => by rw [hSdef]; exact sProf_step _ _ _)
    (fun m => by rw [hDdef]; exact dProf_step _ _ _ _) hS hD hSD hsep
  clear hκ
  -- the retained order is the lifted list
  have hq : ∑ m, ((a m).order J : ℝ) • S m = liftedProf τ t β E (fun i => (w i : ℝ)) := by
    simp only [haJ, hSdef]
    exact Equiv.sum_comp eqv (fun x : LiftIdx τ E => (w x.1 : ℝ) • sProf x.2.1 (t x.1) (β x.1))
  rw [hq] at hrep
  set Q : ℝ := (b.highMixed : ℝ) with hQdef
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have hZQ : (Z : ℝ) ^ 2 ≤ 2 * Q := highMixed_ge (a ⟨0, hM⟩) b (ha _) hb hb0 hZ0
  have hP : ∀ m, 2 * ((a m).lowMixed : ℝ) ≤ (Z : ℝ) ^ 2 := fun m =>
    lowMixed_le (a m) b (ha m) hb hb0 hZ0
  have hP0 : ∀ m, (0 : ℝ) ≤ (a m).lowMixed := fun m => Nat.cast_nonneg _
  set eE : ℝ := (Fintype.card (E ≃ₐ[ℚ] E) : ℝ) with heE
  have heE0 : 0 ≤ eE := Nat.cast_nonneg _
  -- self terms
  have hself : ∑ m, (Q * ((a m).order J : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (S m) + C.arch (S m) (S m)) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (D m - S m) + C.arch (S m) (D m - S m))) ≤
      Q * ((relDeg L E : ℝ) * ∑ i,
          ((w i : ℝ) ^ 2 * (|C.delta| / 4 + 2) * phiCost (t i) (β i) +
            12 * eE * (Z : ℝ) ^ 2 * psiCost (t i) (β i))) := by
    rw [← sum_liftIdx τ, ← Equiv.sum_comp eqv, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hβm := hβ (eqv m).1
    have hL := two_le_log_two_div hβm.1 hβm.2
    have hsq0 : sqForm (S m) (D m - S m) = 0 := by
      rw [hSdef, hDdef]; exact sqForm_cross _ hβm.1 hβm.2 (hX _)
    have hsq : 0 ≤ mass (S m) ∧ mass (S m) ≤ Real.exp (-t (eqv m).1) * β (eqv m).1 := by
      rw [hSdef]; exact mass_sProf_bounds (eqv m).2.1 (t (eqv m).1) hβm.1.le
    have hsqS : sqForm (S m) (S m) = mass (S m) := by rw [hSdef]; exact sqForm_sProf _ _ _
    have har : |C.arch (S m) (S m)| ≤
        2 * Real.exp (-t (eqv m).1) * β (eqv m).1 * Real.log (2 / β (eqv m).1) := by
      rw [hSdef]; exact arch_self_bound C (eqv m).2.1 (t (eqv m).1) hβm.1 hβm.2
    have hcr : |C.arch (S m) (D m - S m)| ≤
        6 * eE * Real.exp (-t (eqv m).1) * β (eqv m).1 ^ 2 * Real.log (2 / β (eqv m).1) := by
      rw [hSdef, hDdef]; exact arch_cross_bound C (eqv m).2.1 hβm.1 hβm.2 (hX (eqv m).1)
    rw [hsq0, haJ, hsqS]
    unfold phiCost psiCost
    set φ := Real.exp (-t (eqv m).1) * β (eqv m).1 * Real.log (2 / β (eqv m).1)
    set ψ := Real.exp (-t (eqv m).1) * β (eqv m).1 ^ 2 * Real.log (2 / β (eqv m).1)
    have het := Real.exp_pos (-t (eqv m).1)
    have hφ : Real.exp (-t (eqv m).1) * β (eqv m).1 * 2 ≤ φ := by
      have := mul_le_mul_of_nonneg_left hL (mul_nonneg het.le hβm.1.le)
      linarith
    have hψ0 : 0 ≤ ψ := by
      have : 0 ≤ Real.log (2 / β (eqv m).1) := by linarith
      positivity
    have hw2 : (0 : ℝ) ≤ (w (eqv m).1 : ℝ) ^ 2 := by positivity
    -- the principal part
    have h1 : |C.delta| / 2 * mass (S m) + |C.arch (S m) (S m)| ≤ (|C.delta| / 4 + 2) * φ := by
      have hd := abs_nonneg C.delta
      have : |C.delta| / 2 * mass (S m) ≤ |C.delta| / 2 * (Real.exp (-t (eqv m).1) * β (eqv m).1) :=
        mul_le_mul_of_nonneg_left hsq.2 (by positivity)
      have h' : 2 * Real.exp (-t (eqv m).1) * β (eqv m).1 * Real.log (2 / β (eqv m).1) = 2 * φ := by
        ring
      nlinarith
    have h2 : C.delta / 2 * mass (S m) + C.arch (S m) (S m) ≤
        |C.delta| / 2 * mass (S m) + |C.arch (S m) (S m)| := by
      have := le_abs_self (C.arch (S m) (S m))
      have := neg_abs_le C.delta
      have := le_abs_self C.delta
      nlinarith [hsq.1]
    have h3 : -(2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * (C.delta / 2 * 0 +
        C.arch (S m) (D m - S m))) ≤ 12 * eE * (Z : ℝ) ^ 2 * ψ * Q := by
      have hc := neg_abs_le (C.arch (S m) (D m - S m))
      have hPZ : 2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 ≤ (Z : ℝ) ^ 2 * (2 * Q) :=
        by nlinarith [hP m]
      have hcr' : |C.arch (S m) (D m - S m)| ≤ 6 * eE * ψ := by
        have : 6 * eE * Real.exp (-t (eqv m).1) * β (eqv m).1 ^ 2 *
            Real.log (2 / β (eqv m).1) = 6 * eE * ψ := by ring
        linarith
      have hA0 : 0 ≤ 2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 := by
        have := hP0 m; positivity
      calc -(2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * (C.delta / 2 * 0 +
            C.arch (S m) (D m - S m)))
          = 2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * (-C.arch (S m) (D m - S m)) := by ring
        _ ≤ 2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * |C.arch (S m) (D m - S m)| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hA0
        _ ≤ (Z : ℝ) ^ 2 * (2 * Q) * (6 * eE * ψ) :=
          mul_le_mul hPZ hcr' (abs_nonneg _) (by positivity)
        _ = 12 * eE * (Z : ℝ) ^ 2 * ψ * Q := by ring
    have h4 : Q * (w (eqv m).1 : ℝ) ^ 2 * (C.delta / 2 * mass (S m) + C.arch (S m) (S m)) ≤
        Q * ((w (eqv m).1 : ℝ) ^ 2 * (|C.delta| / 4 + 2) * φ) := by
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg hQ0 hw2)
      linarith
    nlinarith
  -- dispersion
  have hres : Q * ∑ m, (4 * J * (Z : ℝ) ^ 2 * |C.energy (D m) (D m)| +
        2 * J * (1 + (Z : ℝ) / J) ^ 2 * |C.energy (S m) (S m)|) =
      Q * ((relDeg L E : ℝ) * ∑ i,
            4 * J * (Z : ℝ) ^ 2 * |C.energy (dProf (t i) (β i) X (hβ i).1)
              (dProf (t i) (β i) X (hβ i).1)| +
          2 * J * (1 + (Z : ℝ) / J) ^ 2 * ∑ x : LiftIdx τ E,
            |C.energy (sProf x.2.1 (t x.1) (β x.1)) (sProf x.2.1 (t x.1) (β x.1))|) := by
    congr 1
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← sum_liftIdx τ, hDdef]
      exact Equiv.sum_comp eqv (fun x : LiftIdx τ E => 4 * J * (Z : ℝ) ^ 2 *
        |C.energy (dProf (t x.1) (β x.1) X (hβ x.1).1) (dProf (t x.1) (β x.1) X (hβ x.1).1)|)
    · rw [← Finset.mul_sum, hSdef]
      congr 1
      exact Equiv.sum_comp eqv (fun x : LiftIdx τ E =>
        |C.energy (sProf x.2.1 (t x.1) (β x.1)) (sProf x.2.1 (t x.1) (β x.1))|)
  -- row-norm bills
  set B : ℝ := eE * ∑ i, Real.exp (-t i) with hBdef
  have hB0 : 0 ≤ B := mul_nonneg heE0 (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  set Λ := billLog M J with hΛdef
  have hΛ0 : 0 ≤ Λ := le_max_left _ _
  have hmassD : ∀ m (v : Adm (E ≃ₐ[ℚ] E)), (∀ g t', 0 ≤ v.1 g t') →
      (∀ g t', v.1 g t' ≤ (D m).1 g t') → 0 ≤ mass v ∧ mass v ≤ B := by
    intro m v h0 hv
    rw [hDdef] at hv
    obtain ⟨h1, h2⟩ := mass_le_of_le_dProf (hβ (eqv m).1).1 v h0 hv
    refine ⟨h1, h2.trans ?_⟩
    rw [hBdef]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => Real.exp (-t i)) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ _)) heE0
  have hS0 : ∀ m g t', 0 ≤ (S m).1 g t' := fun m g t' => by
    rcases hS m g t' with h | h <;> rw [h]; norm_num
  have hD0 : ∀ m g t', 0 ≤ (D m).1 g t' := fun m g t' => by
    rcases hD m g t' with h | h <;> rw [h]; norm_num
  have hbill1 : copyBill a S D ≤ (M * (J + 1) : ℕ) * (Z * B * Λ) := by
    refine copyBill_le a S D hB0 hΛ0 (le_max_right _ _) (fun p => ?_) (fun p => ?_)
    · have := (a p.1).order_le_start (j := p.2.val) (by omega); rwa [ha] at this
    · unfold chainVec
      split_ifs
      · exact hmassD p.1 _ (hS0 p.1) (hSDle p.1)
      · exact hmassD p.1 _ (hD0 p.1) (fun g t' => le_rfl)
  have hbill2 : ∀ m, copyBill (fun _ : Fin 1 => b) (fun _ => D m - S m) (fun _ => D m) ≤
      (1 * (J + 1) : ℕ) * (Z * B * Λ) := by
    intro m
    refine copyBill_le _ _ _ hB0 hΛ0 ?_ (fun p => ?_) (fun p => ?_)
    · refine (log_le_max_of_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_).trans
        (le_of_eq rfl)
      have h1 : ((1 * (J + 1) : ℕ) : ℝ) ≤ (M * (J + 1) : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_right _ hM
      have h2 : (((J + 2) * 1 : ℕ) : ℝ) ≤ ((J + 2) * M : ℕ) := by
        exact_mod_cast Nat.mul_le_mul_left _ hM
      exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    · have := b.order_le_start (j := p.2.val) (by omega); rwa [hb] at this
    · unfold chainVec
      split_ifs
      · refine hmassD m _ (fun g t' => sub_nonneg.mpr (hSDle m g t')) (fun g t' => ?_)
        show (D m).1 g t' - (S m).1 g t' ≤ (D m).1 g t'
        linarith [hS0 m g t']
      · exact hmassD m _ (hD0 m) (fun g t' => le_rfl)
  clear_value Q B Λ eE M b
  have hbill := bill_combine (M := M) (J := J) Q Z B Λ (copyBill a S D)
    (fun m => copyBill (fun _ : Fin 1 => b) (fun _ => D m - S m) (fun _ => D m))
    (fun m => ((a m).lowMixed : ℝ)) hQ0 hP0
    (fun m => le_of_mul_le_mul_left ((hP m).trans hZQ) two_pos)
    (hbill1.trans_eq (by push_cast; ring))
    (fun m => (hbill2 m).trans_eq (by push_cast; ring))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) hΛ0)
  rw [hres] at hrep
  exact hrep.trans (add_le_add (add_le_add (add_le_add le_rfl hself) le_rfl) hbill)

end

end Shtukas.Stage3i
