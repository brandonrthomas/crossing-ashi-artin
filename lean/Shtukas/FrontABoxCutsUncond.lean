module

public import Shtukas.FrontAConeMetric
public import Shtukas.PruningXorComplete

@[expose] public section

open Shtukas.AlpogeCore.Stage3
open Shtukas.Pruning.Xor (BoxCuts Distributes)
noncomputable section
namespace Shtukas.FrontA

theorem boxCuts_uncond (L : Type*) [CompleteValuedLattice L] : BoxCuts L := by
  intro x y c
  rw [box_eq_cutSum,cutSum_step,sumStep]

theorem no_distributive_uncond {K : Type} [Field K] (A : LocalGaussianSpace K) :
    ¬ Distributes (A.M.Sub Unit) :=
  Pruning.Xor.no_distributive A (boxCuts_uncond _)

end Shtukas.FrontA
