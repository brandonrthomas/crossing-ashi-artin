module

public import Mathlib
public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-!

Scope: unconditional derivation of both `scale` (`scale_of_chain`) and `mass = 1` (`mass_of_chain`)
directly from `GramLaw` (`chain`) alone, without bundling `LocalGaussianSpace`.
-/
open Shtukas.AlpogeCore.Stage3 MeasureTheory
open Shtukas.AlpogeCore.Stage3.PartitionFiltration
open scoped NNReal
noncomputable section
namespace Shtukas.Pruning
variable {N : Type} [SizedAlphabet N] [DecidableEq N] {I : Finset N}
variable {x : PartitionFiltration N} {s : ℝ}

omit [DecidableEq N] in
theorem local_rescale (hx : x.IsLocal I) (hs : 0 < s) : (x.rescale s).IsLocal I := by
  constructor
  · exact fun _ _ h => hx.mono (div_le_div_of_nonneg_right h hs.le)
  · exact hx.finite.subset (Set.range_comp_subset_range (fun t => t/s) x)
  · intro t
    obtain ⟨d,hd,h⟩ := hx.left (t/s)
    refine ⟨d*s,mul_pos hd hs,fun a ha => h (a/s) ⟨?_,div_le_div_of_nonneg_right ha.2 hs.le⟩⟩
    rw [lt_div_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
    exact ha.1
  · obtain ⟨t,ht⟩ := hx.low
    exact ⟨t*s, by rwa [rescale,mul_div_cancel_right₀ _ hs.ne']⟩
  · obtain ⟨t,ht⟩ := hx.high
    exact ⟨t*s, by rwa [rescale,mul_div_cancel_right₀ _ hs.ne']⟩
  · exact fun t ht => hx.pos _ (div_pos ht hs)
  · exact fun t ht => hx.neg _ (div_nonpos_of_nonpos_of_nonneg ht hs.le)

theorem quantile_rescale (x : PartitionFiltration N) (I : Finset N) (h : ℝ) (hs : 0 < s) :
    (x.rescale s).quantile I h = s * x.quantile I h := by
  let S := {t : ℝ | h ≤ blockEntropy I (x.withBlock I t)}
  change sSup {t : ℝ | t/s ∈ S} = s * sSup S
  rw [sSup_eq_iSup' S, Real.mul_iSup_of_nonneg hs.le]
  apply congrArg sSup
  ext t
  constructor
  · intro ht
    exact ⟨⟨t/s,ht⟩, mul_div_cancel₀ _ hs.ne'⟩
  · rintro ⟨⟨r,hr⟩, rfl⟩
    change s*r/s ∈ S
    rwa [mul_div_cancel_left₀ _ hs.ne']

theorem gram_rescale (x : PartitionFiltration N) (I : Finset N) (hs : 0 < s) :
    gram I x (x.rescale s) = s * gram I x x ∧
    gram I (x.rescale s) (x.rescale s) = s^2 * gram I x x := by
  constructor <;> unfold gram <;> rw [← intervalIntegral.integral_const_mul] <;>
    apply intervalIntegral.integral_congr <;> intro t _ <;>
    simp only [quantile_rescale x I t hs] <;> ring

private theorem scaledGaussian (hs : 0 < s) (p a : ℝ) :
    gaussianLaw p (s*p) 0 (a/s) a = gaussianLaw p p 0 (a/s) (a/s) ∧
    gaussianLaw p (s*p) 0 (a/s) a = gaussianLaw (s*p) (s*p) 0 a a := by
  unfold gaussianLaw
  have h (t : ℝ) : a/s ≤ p*t ↔ a ≤ s*p*t := by
    rw [div_le_iff₀ hs]; ring_nf
  simp only [zero_mul,add_zero,h,and_self]

theorem scale_of_chain {K : Type} [Field K] {M : RankedModuleSpace.{0} K}
    {F : PartitionFiltration N → M.F} (chain : GramLaw IsAdmissible F)
    (ξ : ℝ≥0) (x : PartitionFiltration N) (hξ : ξ ≠ 0) (hx : IsAdmissible x) :
    F (x.rescale ξ) = L2Filtration.smul ξ (F x) := by
  have hs : 0 < (ξ:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hξ)
  obtain ⟨I,hi⟩ := hx
  let y := x.rescale ξ
  have hj : y.IsLocal I := local_rescale hi hs
  have hc : Compatible I x y :=
    ⟨hi,hj,fun a b => (compatible_self hi).2.2 a (b/ξ)⟩
  let p := √(gram I x x)
  have hp : p ^ 2 = gram I x x := Real.sq_sqrt
    (intervalIntegral.integral_nonneg (blockEntropy_nonneg _ _) fun _ _ => mul_self_nonneg _)
  have hp' : ((ξ:ℝ)*p)^2 = gram I y y := by
    rw [mul_pow, hp]; exact (gram_rescale x I hs).2.symm
  have hpq : p * ((ξ:ℝ)*p) = gram I x y := by
    rw [show gram I x y = _ from (gram_rescale x I hs).1,← hp]; ring
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.smul_step hξ]
  have xy := chain I x y ⟨I,hi⟩ ⟨I,hj⟩ hc p (ξ*p) 0 hp hpq (by simpa using hp') (a/ξ) a
  have xx := chain I x x ⟨I,hi⟩ ⟨I,hi⟩ (compatible_self hi) p p 0 hp
    (by rw [← hp,pow_two]) (by simpa using hp) (a/ξ) (a/ξ)
  have yy := chain I y y ⟨I,hj⟩ ⟨I,hj⟩ (compatible_self hj) (ξ*p) (ξ*p) 0 hp'
    (by rw [← hp',pow_two]) (by simpa using hp') a a
  rw [inf_idem] at xx yy
  have hxv := (xy.trans (scaledGaussian hs p a).1).trans xx.symm
  have hyv := (xy.trans (scaledGaussian hs p a).2).trans yy.symm
  have eq {U V : M.Sub Unit} (l : U ≤ V) (e : M.val U = M.val V) : U = V :=
    l.eq_or_lt.resolve_right fun h => (RankedModuleSpace.val_strictMono h).ne e
  exact (eq inf_le_right hyv).symm.trans (eq inf_le_left hxv)

/-- The zero partition filtration, with empty block. -/
theorem zeroLocal (N : Type) [SizedAlphabet N] :
    IsLocal (zeroFiltration : PartitionFiltration N) ∅ := by
  have e (t : ℝ) : (zeroFiltration : PartitionFiltration N) t = if t ≤ 0 then ⊥ else ⊤ := by
    simp [zeroFiltration,ofPartition]
  constructor
  · intro a b hab
    rw [e,e]; split_ifs <;> first | exact bot_le | exact le_top | linarith
  · apply ((Set.finite_singleton (⊤ : Partition N)).insert ⊥).subset
    rintro _ ⟨t,rfl⟩; rw [e]; split <;> simp
  · intro a
    by_cases ha : a ≤ 0
    · exact ⟨1,one_pos,fun b hb => by simp [e,ha,hb.2.trans ha]⟩
    · exact ⟨a,not_le.mp ha,fun b hb => by
        have hb' : 0 < b := by simpa using hb.1
        simp [e,ha,hb'.not_ge]⟩
  · exact ⟨0,by simp [e]⟩
  · exact ⟨1,by simp [e]⟩
  · intro a ha; simp [Partition.IsDetermined,e,ha.not_ge]
  · intro a ha
    have h : (outsideKer ∅ : Partition N) = ⊥ := by
      apply le_bot_iff.mp
      intro u v huv
      change u = v
      funext n
      exact congrFun huv ⟨n, by simp⟩
    rw [e,ite_eq_left ha,h,inf_bot_eq]

/-- Even the normalisation can be recovered from `chain`. -/
theorem mass_of_chain {K : Type} [Field K] {M : RankedModuleSpace.{0} K}
    {F : PartitionFiltration N → M.F} (chain : GramLaw IsAdmissible F) : M.mass = 1 := by
  have h := zeroLocal N
  let z : PartitionFiltration N := zeroFiltration
  have top : blockKer (∅ : Finset N) = ⊤ := by
    apply top_le_iff.mp
    intro a b _
    exact blockKer_iff.mpr (by simp)
  have ent : blockEntropy (∅ : Finset N) ⊤ = 0 := by
    have tt (u v : Config N) : (⊤ : Partition N) u v := trivial
    simp [blockEntropy,tt]
  have g : gram ∅ z z = 0 := by rw [gram,top,ent]; simp
  let y := F z
  let f : ℕ → M.Sub Unit := fun n => y.step (-(n:ℝ))
  have mon : Monotone f := fun _ _ e => y.anti (neg_le_neg (by exact_mod_cast e))
  have one (n : ℕ) : M.val (f n) = 1 := by
    have t := chain ∅ z z ⟨∅,h⟩ ⟨∅,h⟩ (compatible_self h) 0 0 0
      (by simp [g]) (by simp [g]) (by simp [g]) (-(n:ℝ)) (-(n:ℝ))
    rw [inf_idem,gaussianLaw_zero,ite_eq_left (by simp)] at t
    exact t
  obtain ⟨B,hB,lim⟩ := RankedModuleSpace.val_up f mon
  have e : B = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (-a)
    exact (y.anti (show -(n:ℝ) ≤ a by linarith)).trans (hB n)
  simp only [one,e] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

end Shtukas.Pruning
