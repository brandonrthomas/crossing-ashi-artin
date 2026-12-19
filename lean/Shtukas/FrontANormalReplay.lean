module

public import Shtukas.FrontAGaussianFixed
public import Shtukas.FrontACopyFlags

@[expose] public section

/-! Full all-pairs normality replay with `add` retained, using only a two-column
    specialization of one-row power. No normality or power is inferred from
    Gaussian one-dimensional marginals alone. -/

open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory Set
open PartitionFiltration L2Filtration
open scoped NNReal ENNReal
noncomputable section
namespace Shtukas.FrontA

private theorem partition_move_one (x : PartitionFiltration G) : x.move 1 = x := rfl

private theorem add_zero_flag (x : PartitionFiltration G) : x.add zeroFiltration = x := by
  funext a
  by_cases h : a ≤ 0 <;> simp [add,zeroFiltration,ofPartition,h]

private theorem foldAdd_one (x : PartitionFiltration G) : foldAdd (List.ofFn fun _ : Fin 1 => x) = x := by
  simp [List.ofFn_succ,foldAdd,add_zero_flag]

private theorem foldAdd_singleton (f : Fin 1 → PartitionFiltration G) : foldAdd (List.ofFn f) = f 0 := by
  simp [List.ofFn_succ,foldAdd,add_zero_flag]

def oneCopyData (I : Finset G) : CLTBlockData 1 where
  I _ := I
  disjoint := fun i j h => (h (Subsingleton.elim i j)).elim
  q _ := 1
  pos _ := by decide
  g _ _ := copyPerm I
  I' _ _ := copyBlock I
  moveBlock _ _ := swapPerm_blockKer I
  moveOutside _ _ := swapPerm_outsideKer I
  disjoint' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    fin_cases i; fin_cases j; fin_cases k; fin_cases l
    exact (h rfl).elim

theorem oneCopyData_pow (I : Finset G) (x : PartitionFiltration G) :
    (oneCopyData I).pow (fun _ : Fin 1 => x) = x.move (copyPerm I).1 := by
  simp [CLTBlockData.pow, oneCopyData, foldAdd, add_zero_flag]
  funext a; simp [rescale]

def twoCopyData (I : Finset G) : CLTBlockData 1 where
  I _ := I
  disjoint := fun i j h => (h (Subsingleton.elim i j)).elim
  q _ := 2
  pos _ := by decide
  g _ k := if k = 0 then 1 else copyPerm I
  I' _ k := if k = 0 then I else copyBlock I
  moveBlock _ k := by
    fin_cases k
    · rfl
    · exact swapPerm_blockKer I
  moveOutside _ k := by
    fin_cases k
    · rfl
    · exact swapPerm_outsideKer I
  disjoint' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    fin_cases i; fin_cases j; fin_cases k; all_goals fin_cases l
    · exact (h rfl).elim
    · exact copy_disjoint I
    · exact (copy_disjoint I).symm
    · exact (h rfl).elim

def halfScale : ℝ≥0 := ⟨1 / √(2:ℝ), by positivity⟩

theorem halfScale_pos : 0 < (halfScale : ℝ) := by change 0 < 1 / √(2:ℝ); positivity

theorem halfScale_sq : (halfScale : ℝ)^2 = 1/2 := by
  change (1 / √(2:ℝ))^2 = _
  rw [div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem twoCopyData_pow (I : Finset G) (x : PartitionFiltration G) :
    (twoCopyData I).pow (fun _ : Fin 1 => x) = (x.add (x.move (copyPerm I).1)).rescale halfScale := by
  unfold CLTBlockData.pow
  rw [foldAdd_singleton]
  simp [twoCopyData,List.ofFn_succ,foldAdd,add_zero_flag,partition_move_one,halfScale]
  rfl

section Law
variable {K : Type} [Field K] {M : RankedModuleSpace.{0} K}
  {F : PartitionFiltration G → M.F}

abbrev DisjointAdd (F : PartitionFiltration G → M.F) : Prop :=
  ∀ I J (x y : PartitionFiltration G), x.IsLocal I → y.IsLocal J → Disjoint I J →
    F (x.add y) = box (F x) (F y)

abbrev NormalLaw (F : PartitionFiltration G → M.F) : Prop :=
  ∀ x y : PartitionFiltration G, x.IsAdmissible → y.IsAdmissible → ∃ p q r, ∀ a b,
    M.val ((F x).step a ⊓ (F y).step b) = gaussianLaw p q r a b

abbrev MatrixPower (F : PartitionFiltration G → M.F) : Prop :=
  ∀ {m} (c : CLTBlockData m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionFiltration G) (a : κ → ℝ), (∀ i j, (x i j).IsLocal (c.I j)) →
    M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      M.val (⨆ i, SubmoduleSystem.Sub.colMul (fun r => v r i)
        ((F (foldAdd (List.ofFn (x i)))).step (a i)))

theorem row_of_matrix_power (hp : MatrixPower F) : Pruning.Normal.RowPower F := by
  intro m c κ _ x a h
  have id_col (U : M.Sub Unit) : U.colMul (fun _ : Unit => (1:K)) = U := by
    rw [SubmoduleSystem.Sub.colMul, show (Matrix.of fun (_ _ : Unit) => (1:K)) = (1 : Matrix Unit Unit K) by
      ext i j; cases i; cases j; simp]
    exact RankedModuleSpace.map_one _
  simpa only [id_col] using hp c (fun (_ : Unit) (_ : κ) => (1:K)) x a h

theorem mean_zero_of_chain (chain : GramLaw IsAdmissible F) {x : PartitionFiltration G} {I : Finset G}
    (hx : IsLocal x I) : filtrationMean (F x) = 0 := by
  let p := √(gram I x x)
  have hp : p^2 = gram I x x := Real.sq_sqrt gram_nonneg
  have law := compatible_jointLaw chain (compatible_self hx) hp (by simpa only [pow_two] using hp)
    (by simpa using hp : p^2+(0:ℝ)^2 = gram I x x)
  rw [filtrationMean, ← jointLaw_fst (F x) (F x), integral_map (by fun_prop) (by fun_prop), law,
    triangularGaussian, integral_map (by fun_prop) (by fun_prop)]
  change (∫ z, p*z.1 ∂stdPair) = 0
  rw [stdPair, integral_fun_fst (fun z : ℝ => p*z), integral_const_mul, stdGaussian_mean, mul_zero, smul_zero]

theorem joint_move_copy_of_row (pw : Pruning.Normal.RowPower F) (I : Finset G)
    (x y : PartitionFiltration G) (hx : x.IsLocal I) (hy : y.IsLocal I) :
    jointLaw (F (x.move (copyPerm I).1)) (F (y.move (copyPerm I).1)) = jointLaw (F x) (F y) := by
  apply jointLaw_ext
  intro a b
  rw [jointLaw_quadrant]
  have h := Pruning.Normal.pair_of_row pw (oneCopyData I) (fun _ => x) (fun _ => y) a b
    (fun _ => hx) (fun _ => hy)
  rw [foldAdd_one,foldAdd_one,oneCopyData_pow,oneCopyData_pow] at h
  exact h.symm

theorem normal_of_rowPower (chain : GramLaw IsAdmissible F) (prod : ProductLaw IsAdmissible F)
    (add : DisjointAdd F) (pw : Pruning.Normal.RowPower F) : NormalLaw F := by
  intro x y hx hy
  obtain ⟨I₁,hx₁⟩ := hx
  obtain ⟨I₂,hy₂⟩ := hy
  let I := I₁ ∪ I₂
  have hxi := local_enlarge hx₁ (Finset.subset_union_left (s₁ := I₁) (s₂ := I₂))
  have hyi := local_enlarge hy₂ (Finset.subset_union_right (s₁ := I₁) (s₂ := I₂))
  let g := copyPerm I
  let x' := x.move g.1
  let y' := y.move g.1
  have hx' : x'.IsLocal (copyBlock I) := copied_local hxi
  have hy' : y'.IsLocal (copyBlock I) := copied_local hyi
  have hd := copy_disjoint I
  have es (u u' : PartitionFiltration G) (hu : u.IsLocal I) (hu' : u'.IsLocal (copyBlock I)) :
      F ((u.add u').rescale halfScale) = smul halfScale (box (F u) (F u')) := by
    rw [Pruning.scale_of_chain chain _ _ (NNReal.coe_ne_zero.mp halfScale_pos.ne')
      ⟨_,local_disjoint_add hu hu' hd⟩, add I _ u u' hu hu' hd]
  have powjoint : jointLaw (F ((twoCopyData I).pow (fun _ => x))) (F ((twoCopyData I).pow (fun _ => y))) =
      jointLaw (F x) (F y) := by
    apply jointLaw_ext
    intro a b
    rw [jointLaw_quadrant]
    have h := Pruning.Normal.pair_of_row pw (twoCopyData I) (fun _ => x) (fun _ => y) a b
      (fun _ => hxi) (fun _ => hyi)
    rw [foldAdd_one,foldAdd_one] at h
    exact h.symm
  have hcopy : jointLaw (F x') (F y') = jointLaw (F x) (F y) := joint_move_copy_of_row pw I x y hxi hyi
  have hstable : jointLaw (F x) (F y) = ((jointLaw (F x) (F y)).prod (jointLaw (F x) (F y))).map
      (fun r => (halfScale : ℝ) • (r.1 + r.2)) := by
    nth_rw 1 [← powjoint]
    rw [twoCopyData_pow, twoCopyData_pow, es x x' hxi hx', es y y' hyi hy',
      jointLaw_smul, disjoint_local_convolution prod hd hxi hyi hx' hy', hcopy, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  obtain ⟨p,q,r,law⟩ := joint_normal_of_fixed_point (F x) (F y) (Pruning.mass_of_chain chain)
    (mean_zero_of_chain chain hxi) (mean_zero_of_chain chain hyi) halfScale_pos halfScale_sq hstable
  exact ⟨p,q,r,fun a b => (jointLaw_quadrant (F x) (F y) a b).symm.trans
    ((congrArg (Measure.real · (Ici a ×ˢ Ici b)) law).trans (triangularGaussian_quadrant p q r a b))⟩

/-- Full-block positive test case of `add` without an `add` hypothesis. -/
theorem fullBlock_add_of_chain_prod (chain : GramLaw IsAdmissible F) (prod : ProductLaw IsAdmissible F)
    {I J : Finset G} (hd : Disjoint I J) :
    F ((ofPartition (blockKer I)).add (ofPartition (blockKer J))) =
      box (F (ofPartition (blockKer I))) (F (ofPartition (blockKer J))) := by
  classical
  let x := ofPartition (blockKer I)
  let y := ofPartition (blockKer J)
  let z := ofPartition (blockKer (I ∪ J))
  have hxy : blockKer (I ∪ J) = blockKer I ⊓ blockKer J := by
    ext a b
    change blockKer (I ∪ J) a b ↔ blockKer I a b ∧ blockKer J a b
    simp only [blockKer_iff,Finset.mem_union]
    exact ⟨fun h => ⟨fun _ hn => h _ (Or.inl hn),fun _ hn => h _ (Or.inr hn)⟩,
      fun h n hn => hn.elim (h.1 n) (h.2 n)⟩
  rw [Pruning.Xor.add_step,← hxy]
  have hx : IsLocal x I := Pruning.Xor.stepLocal le_rfl
  have hy : IsLocal y J := Pruning.Xor.stepLocal le_rfl
  have hz : IsLocal z (I ∪ J) := Pruning.Xor.stepLocal le_rfl
  have horth : pairMoment (F x) (F y) = 0 := by
    rw [pairMoment, (independent_of_product prod hd).joint_eq_prod (generatedUnit_cut hx) (generatedUnit_cut hy),
      integral_prod_mul (fun a : ℝ => a) (fun b : ℝ => b)]
    change filtrationMean (F x)*filtrationMean (F y) = 0
    rw [mean_zero_of_chain chain hx,zero_mul]
  have hcard (S : Finset G) : Fintype.card (Pruning.Xor.Words S) = ∏ i ∈ S, SizedAlphabet.size i := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_attach S SizedAlphabet.size
  have hlog : Real.log (Fintype.card (Pruning.Xor.Words (I ∪ J))) =
      Real.log (Fintype.card (Pruning.Xor.Words I)) + Real.log (Fintype.card (Pruning.Xor.Words J)) := by
    rw [hcard (I ∪ J), Finset.prod_union hd, ← hcard I,← hcard J,Nat.cast_mul,Real.log_mul] <;>
      exact_mod_cast (Fintype.card_pos.ne' : Fintype.card (Pruning.Xor.Words _) ≠ 0)
  have on_flag (S : Finset G) (hS : blockKer (I ∪ J) ≤ blockKer S) :
      pairMoment (F z) (F (ofPartition (blockKer S))) = pairMoment (F (ofPartition (blockKer S))) (F (ofPartition (blockKer S))) := by
    have h := Pruning.Xor.compatibleFull hS
    rw [compatible_pairMoment chain h, compatible_pairMoment chain (compatible_self h.2.1)]
    unfold gram
    rw [intervalIntegral.integral_of_le (blockEntropy_nonneg _ _),intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [Pruning.Xor.quantile_pos (I ∪ J) le_rfl ht,Pruning.Xor.quantile_pos (I ∪ J) hS ht,
      ite_eq_left ht.2,one_mul]
    split <;> simp
  apply Pruning.Normal.force _ _ filtrationConeRules
  · rw [horth, compatible_pairMoment chain (compatible_self hx), compatible_pairMoment chain (compatible_self hy),
      compatible_pairMoment chain (compatible_self hz)]
    simp only [x,y,z,Pruning.Xor.gram_full,hlog,mul_zero,add_zero]
  · have hx' := on_flag I (hxy.trans_le inf_le_left)
    have hy' := on_flag J (hxy.trans_le inf_le_right)
    rw [show ofPartition (blockKer (I ∪ J)) = z from rfl,hx',hy',
      compatible_pairMoment chain (compatible_self hx), compatible_pairMoment chain (compatible_self hy),
      compatible_pairMoment chain (compatible_self hz)]
    simp only [x,y,z,Pruning.Xor.gram_full,hlog,le_refl]

end Law

end Shtukas.FrontA
