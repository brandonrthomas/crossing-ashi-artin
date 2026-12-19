module

public import Shtukas.FrontANormalReplay
public import Shtukas.FrontAArithmeticPrune
public import Shtukas.PruningEquiv

@[expose] public section

/-! Lossless Lean pruning. The rational `normal` field is reconstructed using
    `add`, `prod`, and the two-copy fragment of `power`. The residue package
    retains `normal` (it has no product law). The signed-flag comparison does
    not by itself eliminate the `add` field, which is still stored. -/

open Shtukas.AlpogeCore.Stage3
open scoped ENNReal NNReal
noncomputable section
namespace Shtukas.FrontA

structure LocalCore (K : Type) [Field K] where
  M : RankedModuleSpace.{0} K
  F : PartitionFiltration GridAlphabet → M.F
  act : SubmoduleSystem.GroupAction (localPerms GridAlphabet) M.toSubmoduleSystem
  act_val : ∀ g ι [Fintype ι] (S : M.Sub ι), M.val ((act.hom g).app ι S) = M.val S
  act_F : ∀ (g : localPerms GridAlphabet) (x : PartitionFiltration GridAlphabet) a, x.IsAdmissible →
    (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : GramLaw PartitionFiltration.IsAdmissible F
  add : ∀ I I' (x x' : PartitionFiltration GridAlphabet), x.IsLocal I → x'.IsLocal I' → Disjoint I I' →
    F (x.add x') = L2Filtration.box (F x) (F x')
  power : ∀ {m} (c : CLTBlockData m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionFiltration GridAlphabet) (a : κ → ℝ), (∀ i j, (x i j).IsLocal (c.I j)) →
    M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i)
        ((F (PartitionFiltration.foldAdd (List.ofFn (x i)))).step (a i)))

namespace LocalCore
variable {K : Type} [Field K]

def gens (A : LocalCore K) : Set (A.M.Sub Unit) :=
  {U | ∃ x a, PartitionFiltration.IsAdmissible x ∧ U = (A.F x).step a}

def IsGenerated (A : LocalCore K) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.Generated (M := A.M.toSubmoduleSystem) A.gens ι S

def toLocal (A : LocalCore K) (hn : NormalLaw A.F) : LocalGaussianSpace K where
  M := A.M
  mass := Pruning.mass_of_chain A.chain
  F := A.F
  act := A.act
  act_val := A.act_val
  act_F := A.act_F
  chain := A.chain
  normal := hn
  scale := Pruning.scale_of_chain A.chain
  add := A.add
  lift ρ I _ hx := lift_of_chain A.chain ρ (I := I) hx
  liftIsometry ρ _ _ _ hx hy := liftIsometry_of_chain A.chain ρ hx hy
  power := A.power

@[reducible] def ofLocal (A : LocalGaussianSpace K) : LocalCore K where
  M := A.M
  F := A.F
  act := A.act
  act_val := A.act_val
  act_F := A.act_F
  chain := A.chain
  add := A.add
  power := A.power

end LocalCore

/-- Pruned residue-local interface. There is no disjoint-block product axiom in it. -/
structure MinimalLocal (K : Type) [Field K] extends LocalCore K where
  normal : NormalLaw F

namespace MinimalLocal
variable {K : Type} [Field K]

def toLocal (A : MinimalLocal K) : LocalGaussianSpace K := A.toLocalCore.toLocal A.normal

@[reducible] def ofLocal (A : LocalGaussianSpace K) : MinimalLocal K :=
  ⟨LocalCore.ofLocal A,A.normal⟩

theorem toLocal_ofLocal (A : LocalGaussianSpace K) : toLocal (ofLocal A) = A := by cases A; rfl

theorem ofLocal_toLocal (A : MinimalLocal K) : ofLocal (toLocal A) = A := by cases A; rfl

def localEquiv : MinimalLocal K ≃ LocalGaussianSpace K :=
  ⟨toLocal, ofLocal, ofLocal_toLocal, toLocal_ofLocal⟩

end MinimalLocal

structure MinimalV746865 extends LocalCore ℚ where
  prod : ProductLaw PartitionFiltration.IsAdmissible F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toLocalCore.IsGenerated S' ∧
    ValuedLattice.rankDist S S' < ε
  T : Nat.Primes → PadicLattice
  padic : ∀ ℓ, (T ℓ).IsPadic ℓ
  intMap : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (T ℓ).Sub ι
  intMap_pure : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (T ℓ).IsPure (intMap ℓ S) ∧ (T ℓ).colength (intMap ℓ S) = M.val S
  intMap_inf_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    intMap ℓ (S ⊓ S'.comap (intMat ℚ t)) = intMap ℓ S ⊓ (intMap ℓ S').comap t
  toX : ∀ ℓ, M.F → (T ℓ).X
  toX_cont : ∀ ℓ, MetricContinuous L2Filtration.l2dist IntegralLatticeSystem.Point.dist (toX ℓ)
  toX_lub : ∀ ℓ (y : M.F), (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => (T ℓ).shiftC (-β) (intMap ℓ (y.step β))) (toX ℓ y).pt.1
  intAct : ∀ ℓ, (T ℓ).GroupAction (localPerms GridAlphabet)
  intAct_comm : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (intAct ℓ).app g (intMap ℓ S) = intMap ℓ ((act.hom g).app ι S)
  productFormula : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toLocalCore.gens) → S 0 = diagSub U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleSystem.Sub.colMul (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, TransportPlan (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => M.val (U j)) fun i : Fin n => M.val (S (i + 1)) - M.val (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (T ℓ).rel (intMap ℓ (S (i + 1)))
        (intMap ℓ (S i) ⊔ SubmoduleSystem.Sub.colMul (fun j => v j i) (T ℓ).o) ≤
      ENNReal.ofReal (transportEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, MinimalLocal (ResidueField P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  red_val : ∀ P {ι} [Fintype ι] (S : M.Sub ι), (res P).M.val (red P S) = M.val S
  red_F : ∀ P (x : PartitionFiltration GridAlphabet) a, x.IsAdmissible → red P ((F x).step a) = ((res P).F x).step a
  red_act : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_map : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (intMat _ t) ≤ red P (S.map (intMat ℚ t)) ∧
    (res P).M.rel (red P (S.map (intMat ℚ t))) ((red P S).map (intMat _ t)) ≤
      (T P).rel (intMap P (S.map (intMat ℚ t))) ((intMap P S).map t)

namespace MinimalV746865
variable (A : MinimalV746865)

theorem normal : NormalLaw A.F :=
  normal_of_rowPower A.chain A.prod A.add (row_of_matrix_power A.power)

theorem intMap_map (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.intMap ℓ S).map t ≤ A.intMap ℓ (S.map (intMat ℚ t)) :=
  intMap_map_of_inf_comap (M := A.M) (T := A.T ℓ) (@MinimalV746865.intMap A ℓ) (A.intMap_inf_comap ℓ) t S

theorem intMap_extSum (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.intMap ℓ (S.extSum S') = (A.intMap ℓ S).extSum (A.intMap ℓ S') := by
  apply extSum_of_map_le (M := A.M.toSubmoduleSystem) (T := (A.T ℓ).toSubmoduleSystem)
    (@MinimalV746865.intMap A ℓ)
  intro _ _ _ _ t U
  exact A.intMap_map ℓ t U

theorem red_extSum (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S.extSum S') = (A.red P S).extSum (A.red P S') :=
  extSum_of_map_le (M := A.M.toSubmoduleSystem) (T := (A.res P).M.toSubmoduleSystem)
    (@MinimalV746865.red A P) (fun t U => (A.red_map P t U).1) S S'

/-- The old unit map is determined by a proof-irrelevant singleton fibre. -/
abbrev UnitMaps := ∀ ℓ, {j : A.M.Sub Unit →o (A.T ℓ).Sub Unit // ∀ S, A.intMap ℓ S = j S}

def toPrunedWith (b : A.UnitMaps) : Pruning.Pruned where
  toLocalGaussianSpace := A.toLocalCore.toLocal A.normal
  prod := A.prod
  dense := A.dense
  pl ℓ := ⟨A.T ℓ, (b ℓ).1, A.toX ℓ, A.toX_cont ℓ,
    fun y hy => by
      have e : (A.intMap ℓ : A.M.Sub Unit →o (A.T ℓ).Sub Unit) = (b ℓ).1 :=
        OrderHom.ext _ _ (funext (b ℓ).2)
      change IsLUB (Set.range fun β : ℝ => (A.T ℓ).shiftC (-β) ((b ℓ).1 (y.step β))) (A.toX ℓ y).pt.1
      rw [← e]; exact A.toX_lub ℓ y hy⟩
  padic := A.padic
  intMap := A.intMap
  intMap_unit ℓ := (b ℓ).2
  intMap_pure := A.intMap_pure
  intMap_extSum := A.intMap_extSum
  intMap_inf_comap := A.intMap_inf_comap
  intMap_map := A.intMap_map
  intAct := A.intAct
  intAct_comm := A.intAct_comm
  productFormula := A.productFormula
  res P := (A.res P).toLocal
  red := A.red
  red_val := A.red_val
  red_F := A.red_F
  red_act := A.red_act
  red_extSum := A.red_extSum
  red_map := A.red_map

def toPruned : Pruning.Pruned := A.toPrunedWith fun ℓ => ⟨A.intMap ℓ, fun _ => rfl⟩

def ofPruned (A : Pruning.Pruned) : MinimalV746865 where
  toLocalCore := LocalCore.ofLocal A.toLocalGaussianSpace
  prod := A.prod
  dense := A.dense
  T ℓ := (A.pl ℓ).T
  padic := A.padic
  intMap := A.intMap
  intMap_pure := A.intMap_pure
  intMap_inf_comap := A.intMap_inf_comap
  toX ℓ := (A.pl ℓ).toX
  toX_cont ℓ := (A.pl ℓ).toX_cont
  toX_lub ℓ y hy := by
    change IsLUB (Set.range fun β : ℝ => (A.pl ℓ).T.shiftC (-β) (A.intMap ℓ (y.step β))) ((A.pl ℓ).toX y).pt.1
    have e : (A.intMap ℓ : A.M.Sub Unit →o (A.pl ℓ).T.Sub Unit) = (A.pl ℓ).int :=
      OrderHom.ext _ _ (funext (A.intMap_unit ℓ))
    rw [e]; exact (A.pl ℓ).toX_lub y hy
  intAct := A.intAct
  intAct_comm := A.intAct_comm
  productFormula := A.productFormula
  res P := MinimalLocal.ofLocal (A.res P)
  red := A.red
  red_val := A.red_val
  red_F := A.red_F
  red_act := A.red_act
  red_map := A.red_map

theorem ofPruned_toPruned : ofPruned A.toPruned = A := by cases A; rfl

theorem toPruned_ofPruned (B : Pruning.Pruned) : (ofPruned B).toPruned = B := by
  let b : (ofPruned B).UnitMaps := fun ℓ => ⟨(B.pl ℓ).int, B.intMap_unit ℓ⟩
  have eq : (fun ℓ => ⟨(ofPruned B).intMap ℓ, fun _ => rfl⟩ : (ofPruned B).UnitMaps) = b :=
    funext fun ℓ => Subtype.ext (OrderHom.ext _ _ (funext (B.intMap_unit ℓ)))
  calc (ofPruned B).toPruned = (ofPruned B).toPrunedWith b := congrArg ((ofPruned B).toPrunedWith) eq
    _ = B := by cases B; rfl

def prunedEquiv : MinimalV746865 ≃ Pruning.Pruned :=
  ⟨toPruned, ofPruned, ofPruned_toPruned, toPruned_ofPruned⟩

def globalEquiv : MinimalV746865 ≃ GlobalArakelovGaussianSpace :=
  prunedEquiv.trans Pruning.prunedEquiv

def toGlobal : GlobalArakelovGaussianSpace := globalEquiv A

end MinimalV746865

end Shtukas.FrontA
