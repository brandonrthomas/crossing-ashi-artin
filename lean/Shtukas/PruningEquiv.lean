module

public import Mathlib
public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-!

Scope: constructs the genuine type equivalence `prunedEquiv : Pruned ≃ GlobalArakelovGaussianSpace`
dropping the 6 implied `pl ℓ` subfields (`mass`, `pure`, `colength_eq`, `B`, `convexBody`, `toX_mem`)
and `pl_B_univ`, without using the full `IntegralModel` as a hidden witness.
-/

open Shtukas.AlpogeCore.Stage3
open scoped NNReal ENNReal
noncomputable section
namespace Shtukas.Pruning

/- No field of the full integral model is used as a hidden witness. -/
structure LeanModel (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  T : PadicLattice
  int : 𝔏 →o T.Sub Unit
  toX : L2Filtration 𝔏 → T.X
  toX_cont : MetricContinuous L2Filtration.l2dist IntegralLatticeSystem.Point.dist toX
  toX_lub : ∀ y : L2Filtration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.shiftC (-β) (int (y.step β))) (toX y).pt.1
structure Pruned extends LocalGaussianSpace ℚ where
  prod : ProductLaw PartitionFiltration.IsAdmissible F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toLocalGaussianSpace.IsGenerated S' ∧
    ValuedLattice.rankDist S S' < ε
  pl : Nat.Primes → LeanModel (M.Sub Unit)
  padic : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.shiftC (padicValInt ℓ q) S
  intMap : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.Sub ι
  intMap_unit : ∀ ℓ (S : M.Sub Unit), intMap ℓ S = (pl ℓ).int S
  intMap_pure : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (pl ℓ).T.IsPure (intMap ℓ S) ∧ (pl ℓ).T.colength (intMap ℓ S) = M.val S
  intMap_extSum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    intMap ℓ (S.extSum S' : M.Sub (ι ⊕ κ)) = (intMap ℓ S).extSum (intMap ℓ S')
  intMap_inf_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    intMap ℓ (S ⊓ S'.comap (intMat ℚ t)) = intMap ℓ S ⊓ (intMap ℓ S').comap t
  intMap_map : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (intMap ℓ S).map t ≤ intMap ℓ (S.map (intMat ℚ t))
  intAct : ∀ ℓ, (pl ℓ).T.GroupAction (localPerms GridAlphabet)
  intAct_comm : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (intAct ℓ).app g (intMap ℓ S) = intMap ℓ ((act.hom g).app ι S)
  productFormula : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toLocalGaussianSpace.gens) → S 0 = diagSub U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleSystem.Sub.colMul (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, TransportPlan (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => M.val (U j)) fun i : Fin n => M.val (S (i + 1)) - M.val (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (intMap ℓ (S (i + 1)))
        (intMap ℓ (S i) ⊔ SubmoduleSystem.Sub.colMul (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, LocalGaussianSpace (ResidueField P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  red_val : ∀ P {ι} [Fintype ι] (S : M.Sub ι), (res P).M.val (red P S) = M.val S
  red_F : ∀ P (x : PartitionFiltration GridAlphabet) a, x.IsAdmissible → red P ((F x).step a) = ((res P).F x).step a
  red_act : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_extSum : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.extSum S' : M.Sub (ι ⊕ κ)) = (red P S).extSum (red P S')
  red_map : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (intMat _ t) ≤ red P (S.map (intMat ℚ t)) ∧
    (res P).M.rel (red P (S.map (intMat ℚ t))) ((red P S).map (intMat _ t)) ≤
      (pl P).T.rel (intMap P (S.map (intMat ℚ t))) ((intMap P S).map t)

abbrev Full := GlobalArakelovGaussianSpace

def prune (A : Full) : Pruned :=
  ⟨A.toLocalGaussianSpace, A.prod, A.dense,
    fun ℓ => ⟨(A.pl ℓ).T, (A.pl ℓ).int, (A.pl ℓ).toX, (A.pl ℓ).toX_cont, (A.pl ℓ).toX_lub⟩,
    A.padic, A.intMap, A.intMap_unit, A.intMap_pure, A.intMap_extSum,
    A.intMap_inf_comap, A.intMap_map, A.intAct, A.intAct_comm, A.productFormula,
    A.res, A.red, A.red_val, A.red_F, A.red_act, A.red_extSum, A.red_map⟩

-- Parameterise by a body forced to be univ, so the second inverse is
-- congruence on a subsingleton, without rewriting dependent global fields.
abbrev Bodies (A : Pruned) := ∀ ℓ, {B : Set (A.pl ℓ).T.X // B = Set.univ}

def fill (A : Pruned) (b : Bodies A) (ℓ : Nat.Primes) : IntegralModel (A.M.Sub Unit) where
  T := (A.pl ℓ).T
  mass := A.mass
  int := (A.pl ℓ).int
  pure S := by rw [← A.intMap_unit ℓ S]; exact (A.intMap_pure ℓ S).1
  colength_eq S := by rw [← A.intMap_unit ℓ S]; exact (A.intMap_pure ℓ S).2
  B := (b ℓ).1
  convexBody := by
    have : Nonempty (A.pl ℓ).T.X := ⟨(A.pl ℓ).toX (L2Filtration.const 0)⟩
    rw [(b ℓ).2]
    exact MetricConvexBody.univ _
  toX := (A.pl ℓ).toX
  toX_mem _ := by rw [(b ℓ).2]; trivial
  toX_cont := (A.pl ℓ).toX_cont
  toX_lub := (A.pl ℓ).toX_lub

def restoreWith (A : Pruned) (b : Bodies A) : Full :=
  ⟨A.toLocalGaussianSpace, A.prod, A.dense, fill A b, fun ℓ => (b ℓ).2,
    A.padic, A.intMap, A.intMap_unit, A.intMap_pure, A.intMap_extSum,
    A.intMap_inf_comap, A.intMap_map, A.intAct, A.intAct_comm, A.productFormula,
    A.res, A.red, A.red_val, A.red_F, A.red_act, A.red_extSum, A.red_map⟩

def restore (A : Pruned) : Full := restoreWith A fun _ => ⟨Set.univ, rfl⟩

theorem prune_restore (A : Pruned) : prune (restore A) = A := rfl

theorem restore_prune (A : Full) : restore (prune A) = A := by
  let b : Bodies (prune A) := fun ℓ => ⟨(A.pl ℓ).B, A.pl_B_univ ℓ⟩
  have hb : (fun _ => ⟨Set.univ, rfl⟩ : Bodies (prune A)) = b :=
    funext fun ℓ => Subtype.ext (A.pl_B_univ ℓ).symm
  exact congrArg (restoreWith (prune A)) hb

def prunedEquiv : Pruned ≃ Full := ⟨restore, prune, prune_restore, restore_prune⟩

end Shtukas.Pruning
