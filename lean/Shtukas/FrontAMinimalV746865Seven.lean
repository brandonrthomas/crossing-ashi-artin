module

public import Shtukas.FrontASignedLayersAdd
public import Shtukas.FrontAMinimalV746865

@[expose] public section

/-!
# Lossless 7-Field Rational Minimal Interface `MinimalV746865Seven`

Eliminates the final paper-only rational local field (`add`) from the eight-field
`MinimalV746865`, leaving ONLY **7** rational local fields:
`M, F, act, act_val, act_F, chain, power`.

Proves the lossless equivalences:
- `MinimalV746865Seven.minimalEightEquiv : MinimalV746865Seven ≃ FrontA.MinimalV746865`
- `MinimalV746865Seven.globalEquiv : MinimalV746865Seven ≃ GlobalArakelovGaussianSpace`

The residue local records (`res P`) still use `FrontA.MinimalLocal` (9 fields:
`add` and `normal` retained, because residue spaces have no `ProductLaw`).
-/

open Shtukas.AlpogeCore.Stage3 Shtukas.FrontA
open scoped ENNReal NNReal

noncomputable section
namespace Shtukas.SevenField

/-- The 7-field rational local core: `M, F, act, act_val, act_F, chain, power`.
    All six other local fields (`mass, normal, scale, add, lift, liftIsometry`)
    are reconstructed once `ProductLaw` is present on the global record. -/
structure LocalCoreSeven (K : Type) [Field K] where
  M : RankedModuleSpace.{0} K
  F : PartitionFiltration GridAlphabet → M.F
  act : SubmoduleSystem.GroupAction (localPerms GridAlphabet) M.toSubmoduleSystem
  act_val : ∀ g ι [Fintype ι] (S : M.Sub ι), M.val ((act.hom g).app ι S) = M.val S
  act_F : ∀ (g : localPerms GridAlphabet) (x : PartitionFiltration GridAlphabet) a, x.IsAdmissible →
    (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : GramLaw PartitionFiltration.IsAdmissible F
  power : ∀ {m} (c : CLTBlockData m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionFiltration GridAlphabet) (a : κ → ℝ), (∀ i j, (x i j).IsLocal (c.I j)) →
    M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i)
        ((F (PartitionFiltration.foldAdd (List.ofFn (x i)))).step (a i)))

namespace LocalCoreSeven
variable {K : Type} [Field K]

def gens (A : LocalCoreSeven K) : Set (A.M.Sub Unit) :=
  {U | ∃ x a, PartitionFiltration.IsAdmissible x ∧ U = (A.F x).step a}

def IsGenerated (A : LocalCoreSeven K) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SubmoduleSystem.Generated (M := A.M.toSubmoduleSystem) A.gens ι S

def toLocalCore (A : LocalCoreSeven K) (hadd : DisjointAdd A.F) : LocalCore K where
  M := A.M
  F := A.F
  act := A.act
  act_val := A.act_val
  act_F := A.act_F
  chain := A.chain
  add := hadd
  power := A.power

@[reducible] def ofLocalCore (A : LocalCore K) : LocalCoreSeven K where
  M := A.M
  F := A.F
  act := A.act
  act_val := A.act_val
  act_F := A.act_F
  chain := A.chain
  power := A.power

end LocalCoreSeven

/-- Minimal global Arakelov–Gaussian record with only **7** rational local fields
    (`M, F, act, act_val, act_F, chain, power`). -/
structure MinimalV746865Seven extends LocalCoreSeven ℚ where
  prod : ProductLaw PartitionFiltration.IsAdmissible F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toLocalCoreSeven.IsGenerated S' ∧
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
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toLocalCoreSeven.gens) → S 0 = diagSub U →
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

namespace MinimalV746865Seven
variable (A : MinimalV746865Seven)

theorem add : DisjointAdd A.F :=
  fun _ _ _ _ hx hy hd => add_of_chain_prod A.chain A.prod hx hy hd

theorem normal : NormalLaw A.F :=
  normal_of_chain_prod_rowPower A.chain A.prod (row_of_matrix_power A.power)

def toMinimalEight : MinimalV746865 where
  toLocalCore := A.toLocalCoreSeven.toLocalCore A.add
  prod := A.prod
  dense := A.dense
  T := A.T
  padic := A.padic
  intMap := A.intMap
  intMap_pure := A.intMap_pure
  intMap_inf_comap := A.intMap_inf_comap
  toX := A.toX
  toX_cont := A.toX_cont
  toX_lub := A.toX_lub
  intAct := A.intAct
  intAct_comm := A.intAct_comm
  productFormula := A.productFormula
  res := A.res
  red := A.red
  red_val := A.red_val
  red_F := A.red_F
  red_act := A.red_act
  red_map := A.red_map

def ofMinimalEight (B : MinimalV746865) : MinimalV746865Seven where
  toLocalCoreSeven := LocalCoreSeven.ofLocalCore B.toLocalCore
  prod := B.prod
  dense := B.dense
  T := B.T
  padic := B.padic
  intMap := B.intMap
  intMap_pure := B.intMap_pure
  intMap_inf_comap := B.intMap_inf_comap
  toX := B.toX
  toX_cont := B.toX_cont
  toX_lub := B.toX_lub
  intAct := B.intAct
  intAct_comm := B.intAct_comm
  productFormula := B.productFormula
  res := B.res
  red := B.red
  red_val := B.red_val
  red_F := B.red_F
  red_act := B.red_act
  red_map := B.red_map

theorem ofMinimalEight_toMinimalEight : ofMinimalEight A.toMinimalEight = A := by cases A; rfl

theorem toMinimalEight_ofMinimalEight (B : MinimalV746865) : (ofMinimalEight B).toMinimalEight = B := by
  cases B; rfl

def minimalEightEquiv : MinimalV746865Seven ≃ MinimalV746865 :=
  ⟨toMinimalEight, ofMinimalEight, ofMinimalEight_toMinimalEight, toMinimalEight_ofMinimalEight⟩

/-- Lossless equivalence between the 7-field rational minimal record and the full literal
    `GlobalArakelovGaussianSpace` (`v746865`). -/
def globalEquiv : MinimalV746865Seven ≃ GlobalArakelovGaussianSpace :=
  minimalEightEquiv.trans MinimalV746865.globalEquiv

def toGlobal : GlobalArakelovGaussianSpace := globalEquiv A

end MinimalV746865Seven

end Shtukas.SevenField
