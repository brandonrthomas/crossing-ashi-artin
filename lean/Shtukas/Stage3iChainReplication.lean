module

public import Shtukas.Stage3iChainCopy

@[expose] public section

/-!
# Replicated chain families and Equation (2) (Sections 4.3–4.5)

`Q = b.highMixed` principal copies (descents `a_m` from `Z` to `w_m`, marked vectors `S_m ≤ D_m`)
and `P_m = (a m).lowMixed` complementary copies (descent `b` from `Z` to `0`, marked vectors
`D_m - S_m ≤ D_m`) are compared together. After the zero merge minima of each copy and the zero
terminals of the complementary copies are deleted, the outputs are `Q` copies of the retained
order `q = ∑ w_m S_m` together with the step residues, and `Stage3f.replicated_comparison`
applies. The archimedean and discriminant telescopes are evaluated exactly:
`Q w_m² B(S_m) - 2 P_m Z² B(S_m, D_m - S_m)` for every symmetric bilinear `B`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Stage3i

open MeasureTheory Set Finset Filter
open Shtukas.Tier1

noncomputable section

section Telescope

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem principal_steps (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) {J : ℕ}
    (a : Stage3d.Descent J) (S T : V) :
    ∑ j ∈ range J, B ((a.order (j + 1) : ℝ) • (S + T)) ((a.order (j + 1) : ℝ) • (S + T)) -
      ∑ j ∈ range J, B ((a.order (j + 1) : ℝ) • (S + T) + (a.drop j : ℝ) • S)
        ((a.order (j + 1) : ℝ) • (S + T) + (a.drop j : ℝ) • S) =
    -(((a.order 0 : ℝ)) ^ 2 - (a.order J : ℝ) ^ 2) * B S S - 2 * (a.lowMixed : ℝ) * B S T := by
  have key : ∀ j ∈ range J,
      B ((a.order (j + 1) : ℝ) • (S + T)) ((a.order (j + 1) : ℝ) • (S + T)) -
        B ((a.order (j + 1) : ℝ) • (S + T) + (a.drop j : ℝ) • S)
          ((a.order (j + 1) : ℝ) • (S + T) + (a.drop j : ℝ) • S) =
      B S S * (-((a.order j : ℝ) ^ 2 - (a.order (j + 1) : ℝ) ^ 2)) +
        B S T * (-2 * ((a.order (j + 1) * a.drop j : ℕ) : ℝ)) := by
    intro j hj
    have hs : (a.order (j + 1) : ℝ) + a.drop j = a.order j := by
      exact_mod_cast a.step (mem_range.mp hj)
    rw [← hs]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB T S]
    push_cast; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_range_sub' (fun j => (a.order j : ℝ) ^ 2), ← Finset.mul_sum,
    Stage3d.Descent.lowMixed, Nat.cast_sum]
  ring

theorem complement_steps (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) {J : ℕ}
    (b : Stage3d.Descent J) (S T : V) :
    ∑ j ∈ range J, B ((b.order (j + 1) : ℝ) • (S + T)) ((b.order (j + 1) : ℝ) • (S + T)) -
      ∑ j ∈ range J, B ((b.order j : ℝ) • (S + T) - (b.drop j : ℝ) • S)
        ((b.order j : ℝ) • (S + T) - (b.drop j : ℝ) • S) =
    -(((b.order 0 : ℝ)) ^ 2 - (b.order J : ℝ) ^ 2) * (2 * B S T + B T T) +
      2 * (b.highMixed : ℝ) * B S T := by
  have key : ∀ j ∈ range J,
      B ((b.order (j + 1) : ℝ) • (S + T)) ((b.order (j + 1) : ℝ) • (S + T)) -
        B ((b.order j : ℝ) • (S + T) - (b.drop j : ℝ) • S)
          ((b.order j : ℝ) • (S + T) - (b.drop j : ℝ) • S) =
      (2 * B S T + B T T) * (-((b.order j : ℝ) ^ 2 - (b.order (j + 1) : ℝ) ^ 2)) +
        B S T * (2 * ((b.order j * b.drop j : ℕ) : ℝ)) := by
    intro j hj
    have hs : (b.order (j + 1) : ℝ) + b.drop j = b.order j := by
      exact_mod_cast b.step (mem_range.mp hj)
    push_cast
    rw [← hs]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hB T S]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_range_sub' (fun j => (b.order j : ℝ) ^ 2), ← Finset.mul_sum,
    Stage3d.Descent.highMixed, Nat.cast_sum]
  ring

/-- **Exact telescope** of one interval of the replicated family for a symmetric bilinear
form. -/
theorem replicated_telescope (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) {J Z : ℕ}
    (a b : Stage3d.Descent J) (ha : a.order 0 = Z) (hb : b.order 0 = Z) (hb0 : b.order J = 0)
    (S D : V) :
    (b.highMixed : ℝ) * (B ((Z : ℝ) • S) ((Z : ℝ) • S) +
        ∑ j ∈ range J, B ((a.order (j + 1) : ℝ) • D) ((a.order (j + 1) : ℝ) • D)) +
      (a.lowMixed : ℝ) * (B ((Z : ℝ) • (D - S)) ((Z : ℝ) • (D - S)) +
        ∑ j ∈ range J, B ((b.order (j + 1) : ℝ) • D) ((b.order (j + 1) : ℝ) • D)) -
      ((b.highMixed : ℝ) * ∑ j ∈ range J, B ((a.order (j + 1) : ℝ) • D + (a.drop j : ℝ) • S)
          ((a.order (j + 1) : ℝ) • D + (a.drop j : ℝ) • S) +
        (a.lowMixed : ℝ) * ∑ j ∈ range J, B ((b.order j : ℝ) • D - (b.drop j : ℝ) • S)
          ((b.order j : ℝ) • D - (b.drop j : ℝ) • S)) =
    (b.highMixed : ℝ) * (a.order J : ℝ) ^ 2 * B S S -
      2 * (a.lowMixed : ℝ) * (Z : ℝ) ^ 2 * B S (D - S) := by
  have hD : D = S + (D - S) := by abel
  set T := D - S
  rw [hD]
  have h1 := principal_steps B hB a S T
  have h2 := complement_steps B hB b S T
  rw [ha] at h1
  rw [hb, hb0] at h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
  -- the mixed energies of the two families cancel identically: `Q_* P - P Q_* = 0`
  have hmix := Stage3d.exact_mixed_cancellation a.lowMixed b.highMixed (B S T)
  linear_combination (b.highMixed : ℝ) * h1 + (a.lowMixed : ℝ) * h2 - hmix

end Telescope

section Replication

variable {L E : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra L E] [IsScalarTower ℚ L E] {K : ℕ} {archReal : (ℝ → ℝ) → ℝ}

/-- The row-norm bill of one copy. -/
def copyBill {M' J : ℕ} (a' : Fin M' → Stage3d.Descent J) (V0 V1 : Fin M' → Adm (E ≃ₐ[ℚ] E)) :
    ℝ :=
  ∑ p : Fin M' × Fin (J + 1),
    if 0 < mass (((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p) then
      mass (((a' p.1).order p.2 : ℝ) • chainVec V0 V1 p) *
        Real.log (Real.sqrt (Fintype.card (Fin M' × Fin (J + 1))) *
          rowNorm ((J + 2) * M') (Stage3f.Chains.packet ℚ p)) else 0

/-- Packets of one copy, regrouped by chain. -/
theorem copy_inputs {V : Type} {M' J Z : ℕ} (a' : Fin M' → Stage3d.Descent J)
    (ha : ∀ k, (a' k).order 0 = Z) (V0 V1 : Fin M' → V) (g : ℕ → V → ℝ) :
    ∑ p : Fin M' × Fin (J + 1), g ((a' p.1).order p.2)
        (if p.2.val = 0 then V0 p.1 else V1 p.1) =
      ∑ k, (g Z (V0 k) + ∑ j ∈ range J, g ((a' k).order (j + 1)) (V1 k)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, ha k, Fin.val_succ, Nat.add_one_ne_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => g ((a' k).order (j + 1)) (V1 k)) J]

variable (C : ScalarFilteredJetComparison L E K archReal)

omit [IsGalois ℚ E] in
/-- Equation (2) for abstract packet and residue families with the replicated reindexings,
telescoped. -/
theorem replicated_finish {M J Z : ℕ} (hJ : 0 < J) (hZ : 0 < Z)
    (a : Fin M → Stage3d.Descent J) (b : Stage3d.Descent J)
    (ha : ∀ m, (a m).order 0 = Z) (hb : b.order 0 = Z) (hb0 : b.order J = 0)
    (hda : ∀ m j, j < J → ((a m).drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (S D : Fin M → Adm (E ≃ₐ[ℚ] E)) {U R : Type} [Fintype U] [Fintype R]
    (packet : U → Adm (E ≃ₐ[ℚ] E)) (z : R → Adm (E ≃ₐ[ℚ] E)) (leaves : U → ℝ) (norms : ℝ)
    (hc : Stage3f.ScalarComparison (absDeg E) (fun v => width v) (fun v => mass v)
      (fun v => C.contact v v) packet
      (Sum.elim (fun _ : Fin b.highMixed => ∑ m, ((a m).order J : ℝ) • S m) z) leaves norms)
    (inputs : ∀ f : Adm (E ≃ₐ[ℚ] E) → ℝ → ℝ, ∑ u, f (packet u) (leaves u) = ∑ i,
      ((b.highMixed : ℝ) * (f ((Z : ℝ) • S i)
          (Stage3b.leafCharge (range Z) C.energy (fun _ => S i) (fun _ => (Z : ℝ)⁻¹)) +
        ∑ j ∈ range J, f (((a i).order (j + 1) : ℝ) • D i)
          (Stage3b.leafCharge (range ((a i).order (j + 1))) C.energy (fun _ => D i)
            (fun _ => (Z : ℝ)⁻¹))) +
      ((a i).lowMixed : ℝ) * (f ((Z : ℝ) • (D i - S i))
          (Stage3b.leafCharge (range Z) C.energy (fun _ => D i - S i) (fun _ => (Z : ℝ)⁻¹)) +
        ∑ j ∈ range J, f ((b.order (j + 1) : ℝ) • D i)
          (Stage3b.leafCharge (range (b.order (j + 1))) C.energy (fun _ => D i)
            (fun _ => (Z : ℝ)⁻¹)))))
    (outputs : ∀ f : Adm (E ≃ₐ[ℚ] E) → ℝ, ∑ r, f (z r) = ∑ i,
      ((b.highMixed : ℝ) * (∑ j ∈ range J, f (((a i).order (j + 1) : ℝ) • D i +
         ((a i).drop j : ℝ) • S i)) +
       ((a i).lowMixed : ℝ) * (∑ j ∈ range J, f ((b.order j : ℝ) • D i -
         (b.drop j : ℝ) • S i)))) :
    (b.highMixed : ℝ) * C.contact (∑ m, ((a m).order J : ℝ) • S m)
        (∑ m, ((a m).order J : ℝ) • S m) ≤
      (b.highMixed : ℝ) * (width (∑ m, ((a m).order J : ℝ) • S m) *
        mass (∑ m, ((a m).order J : ℝ) • S m) / absDeg E) +
      ∑ m, ((b.highMixed : ℝ) * ((a m).order J : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (S m) + C.arch (S m) (S m)) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (D m - S m) + C.arch (S m) (D m - S m))) +
      (b.highMixed : ℝ) * ∑ m, (4 * J * (Z : ℝ) ^ 2 * |C.energy (D m) (D m)| +
        2 * J * (1 + (Z : ℝ) / J) ^ 2 * |C.energy (S m) (S m)|) + norms := by
  have hrep := Stage3f.replicated_comparison C.energy a b D S packet z leaves
    (∑ m, ((a m).order J : ℝ) • S m) (fun v => C.arch v v) (fun v => sqForm v v)
    (fun v => width v) (fun v => mass v) (fun v => C.contact v v) (absDeg E) C.delta norms
    ha hb hb0 hZ hda hdb (fun v => C.energy_diag v) hc (fun f => inputs f) outputs
  have tele : ∀ B : Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] Adm (E ≃ₐ[ℚ] E) →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) →
      ∑ u, B (packet u) (packet u) - ∑ r, B (z r) (z r) =
      ∑ m, ((b.highMixed : ℝ) * ((a m).order J : ℝ) ^ 2 * B (S m) (S m) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * B (S m) (D m - S m)) := by
    intro B hB
    rw [inputs (fun v _ => B v v), outputs (fun v => B v v), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ =>
      replicated_telescope B hB (a m) b (ha m) hb hb0 (S m) (D m)
  have tsq := tele sqForm sqForm_symm
  have tar := tele C.arch C.arch_symm
  have hsplit : ∑ m, ((b.highMixed : ℝ) * ((a m).order J : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (S m) + C.arch (S m) (S m)) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (D m - S m) + C.arch (S m) (D m - S m))) =
      C.delta / 2 * ∑ m, ((b.highMixed : ℝ) * ((a m).order J : ℝ) ^ 2 * sqForm (S m) (S m) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * sqForm (S m) (D m - S m)) +
      ∑ m, ((b.highMixed : ℝ) * ((a m).order J : ℝ) ^ 2 * C.arch (S m) (S m) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 * C.arch (S m) (D m - S m)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  beta_reduce at hrep
  simp only [Stage3b.diagonalEnergy] at hrep
  rw [hsplit, ← tsq, ← tar]
  have hJ' := hJ
  linarith

omit [IsGalois ℚ E] in
/-- **Equation (2) for the replicated chain family**, telescoped. -/
theorem replication_bound {M J Z κ : ℕ} (hM : 0 < M) (hJ : 0 < J) (hZ : Z = 2 ^ κ)
    (hκ : 1 ≤ κ) (a : Fin M → Stage3d.Descent J) (b : Stage3d.Descent J)
    (ha : ∀ m, (a m).order 0 = Z) (hb : b.order 0 = Z) (hb0 : b.order J = 0)
    (hda : ∀ m j, j < J → ((a m).drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (hdb : ∀ j < J, (b.drop j : ℝ) ≤ 1 + (Z : ℝ) / J)
    (S D : Fin M → Adm (E ≃ₐ[ℚ] E)) (hSs : ∀ m, IsStep (S m).1) (hDs : ∀ m, IsStep (D m).1)
    (hS : ∀ m g t, (S m).1 g t = 0 ∨ (S m).1 g t = 1)
    (hD : ∀ m g t, (D m).1 g t = 0 ∨ (D m).1 g t = 1)
    (hSD : ∀ m g t, (S m).1 g t = 1 → (D m).1 g t = 1)
    (hsep : ∀ g t m m', (S m).1 g t = 1 → (S m').1 g t = 1 → m = m') :
    (b.highMixed : ℝ) * C.contact (∑ m, ((a m).order J : ℝ) • S m)
        (∑ m, ((a m).order J : ℝ) • S m) ≤
      (b.highMixed : ℝ) * (width (∑ m, ((a m).order J : ℝ) • S m) *
        mass (∑ m, ((a m).order J : ℝ) • S m) / absDeg E) +
      ∑ m, ((b.highMixed : ℝ) * ((a m).order J : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (S m) + C.arch (S m) (S m)) -
        2 * ((a m).lowMixed : ℝ) * (Z : ℝ) ^ 2 *
          (C.delta / 2 * sqForm (S m) (D m - S m) + C.arch (S m) (D m - S m))) +
      (b.highMixed : ℝ) * ∑ m, (4 * J * (Z : ℝ) ^ 2 * |C.energy (D m) (D m)| +
        2 * J * (1 + (Z : ℝ) / J) ^ 2 * |C.energy (S m) (S m)|) +
      ((b.highMixed : ℝ) * copyBill a S D +
        ∑ m, ((a m).lowMixed : ℝ) * copyBill (fun _ : Fin 1 => b) (fun _ => D m - S m)
          (fun _ => D m)) := by
  classical
  have h1 := copy_comparison C hM hJ hZ hκ a ha S D hSs hDs hS hD hSD hsep
  have hT01 : ∀ m g t, (D m - S m).1 g t = 0 ∨ (D m - S m).1 g t = 1 := by
    intro m g t
    show (D m).1 g t - (S m).1 g t = 0 ∨ (D m).1 g t - (S m).1 g t = 1
    rcases hS m g t with h | h
    · rcases hD m g t with h' | h' <;> simp [h, h']
    · simp [h, hSD m g t h]
  have hTD : ∀ m g t, (D m - S m).1 g t = 1 → (D m).1 g t = 1 := by
    intro m g t h
    change (D m).1 g t - (S m).1 g t = 1 at h
    rcases hS m g t with h' | h'
    · rw [h', sub_zero] at h; exact h
    · rw [h', hSD m g t h'] at h; norm_num at h
  have h2 : ∀ m, Stage3f.ScalarComparison (absDeg E) (fun v => width v) (fun v => mass v)
      (fun v => C.contact v v)
      (fun p : Fin 1 × Fin (J + 1) => ((b.order p.2 : ℕ) : ℝ) •
        chainVec (fun _ => D m - S m) (fun _ => D m) p)
      (chainOut (fun _ : Fin 1 => b) (fun _ => D m - S m) (fun _ => D m))
      (fun p => Stage3b.leafCharge (range (b.order p.2)) C.energy
        (fun _ => chainVec (fun _ => D m - S m) (fun _ => D m) p) (fun _ => (Z : ℝ)⁻¹))
      (copyBill (fun _ : Fin 1 => b) (fun _ => D m - S m) (fun _ => D m)) := fun m =>
    copy_comparison C Nat.one_pos hJ hZ hκ (fun _ : Fin 1 => b) (fun _ => hb)
      (fun _ => D m - S m) (fun _ => D m) (fun _ => (hDs m).sub (hSs m)) (fun _ => hDs m)
      (fun _ => hT01 m) (fun _ => hD m) (fun _ => hTD m)
      (fun _ _ k k' _ _ => Subsingleton.elim k k')
  have hQc := sc_sigma (κ := Fin b.highMixed) (Iκ := fun _ => Fin M × Fin (J + 1))
    (Hκ := fun _ => Option (Fin M × Fin J)) (fun _ => h1)
  have hPc := sc_sigma (κ := Fin M)
    (Iκ := fun m => (Σ _ : Fin (a m).lowMixed, Fin 1 × Fin (J + 1)))
    (Hκ := fun m => (Σ _ : Fin (a m).lowMixed, Option (Fin 1 × Fin J)))
    (fun m => sc_sigma (κ := Fin (a m).lowMixed) (Iκ := fun _ => Fin 1 × Fin (J + 1))
      (Hκ := fun _ => Option (Fin 1 × Fin J)) (fun _ => h2 m))
  have hall := sc_add hQc hPc
  have hvec : ∀ m (j : Fin J), ((b.order (j.val + 1) : ℕ) : ℝ) • D m +
      ((b.drop j.val : ℕ) : ℝ) • (D m - S m) =
      ((b.order j.val : ℕ) : ℝ) • D m - ((b.drop j.val : ℕ) : ℝ) • S m := by
    intro m j
    have hs : ((b.order (j.val + 1) : ℕ) : ℝ) + (b.drop j.val : ℕ) = b.order j.val := by
      exact_mod_cast b.step j.isLt
    rw [← hs, smul_sub, add_smul]; abel
  have hout := sc_outputs
    (out' := Sum.elim (fun _ : Fin b.highMixed => ∑ m, ((a m).order J : ℝ) • S m)
      (Sum.elim
        (fun x : (Σ _ : Fin b.highMixed, Fin M × Fin J) =>
          ((a x.2.1).order (x.2.2.val + 1) : ℝ) • D x.2.1 +
            ((a x.2.1).drop x.2.2.val : ℝ) • S x.2.1)
        (fun x : (Σ m : Fin M, Σ _ : Fin (a m).lowMixed, Fin J) =>
          ((b.order x.2.2.val : ℕ) : ℝ) • D x.1 - ((b.drop x.2.2.val : ℕ) : ℝ) • S x.1)))
    hall
    (fun f hf => by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
        Fintype.sum_option, chainOut, Option.elim, Fintype.sum_prod_type, hb0,
        Nat.cast_zero, zero_smul, Finset.sum_const_zero, hf, zero_add, Finset.univ_unique,
        Finset.sum_singleton, hvec, Finset.sum_add_distrib]
      ring)
    (by simp) (by simp)
  refine (replicated_finish C hJ (by rw [hZ]; exact pow_pos (by norm_num) κ) a b ha hb hb0
    hda hdb S D _ _ _ _ hout ?_ ?_).trans_eq ?_
  · intro f
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma]
    have e1 := copy_inputs a ha S D (fun k v => f ((k : ℝ) • v)
      (Stage3b.leafCharge (range k) C.energy (fun _ => v) (fun _ => (Z : ℝ)⁻¹)))
    have e2 : ∀ m, ∑ p : Fin 1 × Fin (J + 1), f (((b.order p.2 : ℕ) : ℝ) •
        chainVec (fun _ => D m - S m) (fun _ => D m) p)
        (Stage3b.leafCharge (range (b.order p.2)) C.energy
          (fun _ => chainVec (fun _ => D m - S m) (fun _ => D m) p) (fun _ => (Z : ℝ)⁻¹)) =
        f ((Z : ℝ) • (D m - S m)) (Stage3b.leafCharge (range Z) C.energy
          (fun _ => D m - S m) (fun _ => (Z : ℝ)⁻¹)) +
        ∑ j ∈ range J, f (((b.order (j + 1) : ℕ) : ℝ) • D m)
          (Stage3b.leafCharge (range (b.order (j + 1))) C.energy (fun _ => D m)
            (fun _ => (Z : ℝ)⁻¹)) := by
      intro m
      have := copy_inputs (fun _ : Fin 1 => b) (fun _ => hb) (fun _ => D m - S m)
        (fun _ => D m) (fun k v => f ((k : ℝ) • v)
          (Stage3b.leafCharge (range k) C.energy (fun _ => v) (fun _ => (Z : ℝ)⁻¹)))
      simp only [Finset.univ_unique, Finset.sum_singleton] at this
      exact this
    have e1' : ∑ p : Fin M × Fin (J + 1), f (((a p.1).order p.2 : ℝ) • chainVec S D p)
        (Stage3b.leafCharge (range ((a p.1).order p.2)) C.energy (fun _ => chainVec S D p)
          (fun _ => (Z : ℝ)⁻¹)) = _ := e1
    rw [e1']
    simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  · intro f
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma,
      Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_)
      (Finset.sum_congr rfl fun x _ => ?_)
    · exact Fin.sum_univ_eq_sum_range (fun i => (b.highMixed : ℝ) *
        f (((a x).order (i + 1) : ℝ) • D x + ((a x).drop i : ℝ) • S x)) J
    · exact Fin.sum_univ_eq_sum_range (fun i => ((a x).lowMixed : ℝ) *
        f ((b.order i : ℝ) • D x - (b.drop i : ℝ) • S x)) J
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

end Replication

end

end Shtukas.Stage3i
