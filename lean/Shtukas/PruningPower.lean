module

public import Mathlib
public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-!

Scope: formalizes the 1-row `RowPower` consequences (`row_of_power`, `pair_of_row`) and additive flag/cone
forcing (`force`, `flag_add`). The full Lévy/Gaussian limit deriving `normal` from `chain + prod + power`
remains on paper pending the joint-measure and cone library.
-/

/- The rank part of the normality reduction and its cone comparison. -/
open Shtukas.AlpogeCore.Stage3
open Shtukas.AlpogeCore.Stage3.PartitionFiltration
noncomputable section
namespace Shtukas.Pruning.Normal
abbrev PF := PartitionFiltration GridAlphabet
variable {K : Type} [Field K] {M : RankedModuleSpace.{0} K}

-- A strict fragment of power: only one row and entries one.
def RowPower (F : PF → M.F) : Prop :=
  ∀ {m} (c : CLTBlockData m) {κ : Type} [Fintype κ]
    (x : κ → Fin m → PF) (a : κ → ℝ), (∀ i j, (x i j).IsLocal (c.I j)) →
    M.val (⨆ i, (F (c.pow (x i))).step (a i)) =
    M.val (⨆ i, (F (foldAdd (List.ofFn (x i)))).step (a i))

theorem row_of_power (A : LocalGaussianSpace K) : RowPower A.F := by
  intro m c κ _ x a h
  have e (S : A.M.Sub Unit) : SubmoduleSystem.Sub.colMul (fun _ : Unit => (1:K)) S = S := by
    rw [SubmoduleSystem.Sub.colMul,show (Matrix.of fun (_ _ : Unit) => (1:K)) = (1 : Matrix Unit Unit K) by
      ext i j; cases i; cases j; simp]
    exact RankedModuleSpace.map_one _
  have t := A.power c (fun (_ : Unit) (_ : κ) => (1:K)) x a h
  simpa only [e] using t

theorem pair_of_row {F : PF → M.F} (p : RowPower F) {m} (c : CLTBlockData m)
    (x y : Fin m → PF) (a b : ℝ) (hx : ∀ i, (x i).IsLocal (c.I i))
    (hy : ∀ i, (y i).IsLocal (c.I i)) :
    M.val ((F (c.pow x)).step a ⊓ (F (c.pow y)).step b) =
    M.val ((F (foldAdd (List.ofFn x))).step a ⊓ (F (foldAdd (List.ofFn y))).step b) := by
  have h (z : Fin m → PF) (t : ℝ) (hz : ∀ i, (z i).IsLocal (c.I i)) :
      M.val ((F (c.pow z)).step t) = M.val ((F (foldAdd (List.ofFn z))).step t) := by
    simpa using p c (fun _ : Unit => z) (fun _ => t) (fun _ => hz)
  have hj := p c (fun i : Bool => if i then x else y) (fun i => if i then a else b)
    (by intro i; cases i; exact hy; exact hx)
  simp only [iSup_bool_eq,ite_true,ite_false,Bool.false_eq_true] at hj
  have e := RankedModuleSpace.val_sup_add_val_inf ((F (c.pow x)).step a) ((F (c.pow y)).step b)
  have g := RankedModuleSpace.val_sup_add_val_inf ((F (foldAdd (List.ofFn x))).step a)
    ((F (foldAdd (List.ofFn y))).step b)
  rw [h x a hx,h y b hy] at e
  linarith

section Cone
variable {E : Type*} (B : E → E → E) (k : E → E → ℝ)

-- These inequalities, not linearity, are what is available in the CAT cone.
structure ConeRules : Prop where
  symm : ∀ a b, k a b = k b a
  energy : ∀ a b, k (B a b) (B a b) = k a a + k b b + 2*k a b
  super : ∀ t a b, k t a + k t b ≤ k t (B a b)
  separate : ∀ a b, k a a + k b b ≤ 2*k a b → a = b

/-- Two scalar tests for equality with a box. -/
theorem force (r : ConeRules B k) {z x y : E}
    (e : k z z = k x x + k y y + 2*k x y) (g : k z z ≤ k z x + k z y) : z = B x y :=
  r.separate _ _ (by linarith [r.super z x y,r.energy x y])

/-- Common flag broken into signed layers, lengths absorbed into the points.
    `a,b` are component layers, `c` the combined layers, `z` their prefixes.
    Inputs are only scalar on-flag identities and cross-block orthogonality. -/
theorem flag_add (r : ConeRules B k) (n : ℕ) (X Y : E) (a b c z : ℕ → E)
    (orth : k X Y = 0) (total : k (z n) (z n) = k X X + k Y Y)
    (init : k X (z 0) + k Y (z 0) = 0)
    (layer : ∀ i < n, k (a i) (b i) = 0 ∧ k (c i) (c i) = k (a i) (a i) + k (b i) (b i) ∧
      k (c i) (a i) = k (a i) (a i) ∧ k (c i) (b i) = k (b i) (b i))
    (prefixes : ∀ i < n, k (z (i+1)) (z (i+1)) = k (z i) (z i) + k (c i) (c i) + 2*k (z i) (c i) ∧
      k (z (i+1)) (z (i+1)) = k (z (i+1)) (z i) + k (z (i+1)) (c i))
    (cross : ∀ i < n, k X (b i) = 0 ∧ k Y (a i) = 0)
    (sum : ∑ i ∈ Finset.range n, (k X (a i) + k Y (b i)) = k X X + k Y Y) : z n = B X Y := by
  have low (m : ℕ) (hm : m ≤ n) : ∑ i ∈ Finset.range m, (k X (a i) + k Y (b i)) ≤
      k X (z m) + k Y (z m) := by
    induction m with
    | zero => simp [init]
    | succ i ih =>
      obtain ⟨o,h,u,v⟩ := layer i hm
      obtain ⟨p,q⟩ := prefixes i hm
      obtain ⟨j,l⟩ := cross i hm
      have ec : c i = B (a i) (b i) := force _ _ r (by linarith) (by linarith)
      have ez := force _ _ r p q.le
      rw [Finset.sum_range_succ,ez]
      have s (t : E) : k t (a i) + k t (b i) ≤ k t (c i) := by rw [ec]; exact r.super ..
      linarith [ih (by omega),s X,s Y,r.super X (z i) (c i),r.super Y (z i) (c i)]
  apply force _ _ r (by linarith)
  rw [r.symm _ X,r.symm _ Y]
  linarith [low n le_rfl]
end Cone
end Shtukas.Pruning.Normal
