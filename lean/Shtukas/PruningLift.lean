module

public import Mathlib
public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-!

Scope: derives `liftIsometry` (`isometry`, `isometry_of_chain_dist`) via two-sided signed shifts and midpoint
convexity. Half-CN existence, triangle inequality, and compatible-distance hypotheses are retained explicitly
until the metric/CN library is ported.
-/

/- Real (including negative) lifts. Inputs for the final theorem are the
   compatible metric consequence of chain, triangle and Busemann midpoint
   convexity. No box translation or isometry assumption. -/
open Shtukas.AlpogeCore.Stage3 Shtukas.AlpogeCore.Stage3.PartitionFiltration MeasureTheory
noncomputable section
namespace Shtukas.Pruning.Lifts
variable {N : Type} [SizedAlphabet N] {I : Finset N} {x y : PartitionFiltration N}

theorem reconstruct {Y : Partition N} (h : blockKer I ≤ Y) :
    Y ⊓ outsideKer I ⊔ blockKer I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left h) ?_
  intro a b e
  let c : Config N := fun n => if n ∈ I then b n else a n
  have cb : blockKer I c b := blockKer_iff.mpr fun n hn => by simp [c,hn]
  have ac : outsideKer I a c := outsideKer_iff.mpr fun n hn => by simp [c,hn]
  have ac' : (Y ⊓ outsideKer I) a c := ⟨Y.trans' e (Y.symm' (h cb)),ac⟩
  exact (Y ⊓ outsideKer I ⊔ blockKer I).trans'
    ((show Y ⊓ outsideKer I ≤ Y ⊓ outsideKer I ⊔ blockKer I from le_sup_left) ac')
    ((show blockKer I ≤ Y ⊓ outsideKer I ⊔ blockKer I from le_sup_right) cb)

theorem saturated (x : PartitionFiltration N) (I : Finset N) (s a : ℝ) :
    (x.lift s I).withBlock I a = x.withBlock I (a-s) := by
  rw [withBlock,lift]
  split
  · exact reconstruct (show blockKer I ≤ x.withBlock I (a-s) from le_sup_right)
  · exact sup_eq_left.mpr le_sup_right

theorem lift_zero (hx : IsLocal x I) : x.lift 0 I = x := by
  funext a
  rw [lift,sub_zero]
  split
  next h => exact (hx.neg a h).symm
  next h => exact sup_eq_left.mpr (hx.pos a (not_le.mp h))

theorem signed (hx : IsLocal x I) (s : ℝ) : IsLocal (x.lift s I) I := by
  constructor
  · intro a b hab
    have m : x.withBlock I (a-s) ≤ x.withBlock I (b-s) :=
      sup_le_sup_right (hx.mono (sub_le_sub_right hab _)) _
    unfold lift
    split_ifs with ha hb
    · exact inf_le_inf_right _ m
    · exact inf_le_left.trans m
    · exfalso; linarith
    · exact m
  · have fin := hx.finite.image (fun Y => Y ⊔ blockKer I)
    apply ((fin.image fun Y => Y ⊓ outsideKer I).union fin).subset
    rintro _ ⟨a,rfl⟩
    have mem : x.withBlock I (a-s) ∈ (fun Y => Y ⊔ blockKer I) '' Set.range x :=
      ⟨_,⟨a-s,rfl⟩,rfl⟩
    rw [lift]; split
    · exact Or.inl ⟨_,mem,rfl⟩
    · exact Or.inr mem
  · intro a
    obtain ⟨ε,he,h⟩ := hx.left (a-s)
    have key (b : ℝ) (hb : b ∈ Set.Ioc (a-ε) a) : x.withBlock I (b-s) = x.withBlock I (a-s) := by
      rw [withBlock,withBlock,h (b-s) ⟨by linarith [hb.1],by linarith [hb.2]⟩]
    by_cases ha : a ≤ 0
    · refine ⟨ε,he,fun b hb => ?_⟩
      simp only [lift,key b hb,ite_eq_left ha,ite_eq_left (hb.2.trans ha)]
    · refine ⟨min ε a,lt_min he (not_le.mp ha),fun b hb => ?_⟩
      have hb' : 0 < b := by linarith [hb.1,min_le_right ε a]
      simp only [lift,key b ⟨by linarith [hb.1,min_le_left ε a],hb.2⟩,ite_eq_right ha,ite_eq_right hb'.not_ge]
  · obtain ⟨a,ha⟩ := hx.low
    let t := min (a+s) 0
    have he : x (t-s) = ⊥ := le_bot_iff.mp ((hx.mono (by linarith [show t ≤ a+s from min_le_left _ _] : t-s ≤ a)).trans ha.le)
    refine ⟨t,?_⟩
    simp only [lift,ite_eq_left (show t ≤ 0 from min_le_right _ _),withBlock,he,bot_sup_eq]
    apply le_bot_iff.mp
    intro a b h
    change blockKer I a b ∧ outsideKer I a b at h
    change a = b
    funext n
    classical
    by_cases hn : n ∈ I
    · exact blockKer_iff.mp h.1 n hn
    · exact outsideKer_iff.mp h.2 n hn
  · obtain ⟨a,ha⟩ := hx.high
    let t := max (a+s) 1
    have he : x (t-s) = ⊤ := top_le_iff.mp (ha.ge.trans (hx.mono (by linarith [show a+s ≤ t from le_max_left _ _])))
    exact ⟨t, by simp [lift,withBlock,he,(zero_lt_one.trans_le (show 1 ≤ t from le_max_right _ _)).not_ge]⟩
  · intro a ha
    rw [lift,ite_eq_right ha.not_ge]
    exact le_sup_right
  · intro a ha
    rw [saturated,lift,ite_eq_left ha]

theorem compatible_shift (h : Compatible I x y) (s t : ℝ) : Compatible I (x.lift s I) (y.lift t I) :=
  ⟨signed h.1 _,signed h.2.1 _,fun a b => by rw [saturated,saturated]; exact h.2.2 _ _⟩

theorem zero_compatible (h : IsLocal x I) : Compatible I x zeroFiltration := by
  have zero : (zeroFiltration : PartitionFiltration N).IsLocal I := by
    constructor
    · intro a b hab
      unfold zeroFiltration ofPartition
      split_ifs <;> first | exact bot_le | exact le_top | linarith
    · apply ((Set.finite_singleton (⊤ : Partition N)).insert ⊥).subset
      rintro _ ⟨t,rfl⟩
      simp only [zeroFiltration,ofPartition]; split_ifs <;> simp
    · intro a
      by_cases ha : a ≤ 0
      · exact ⟨1,one_pos,fun b hb => by simp [zeroFiltration,ofPartition,ha,hb.2.trans ha]⟩
      · exact ⟨a,not_le.mp ha,fun b hb => by
          have hb' : 0 < b := by simpa using hb.1
          simp [zeroFiltration,ofPartition,ha,hb'.not_ge]⟩
    · exact ⟨0,by simp [zeroFiltration,ofPartition]⟩
    · exact ⟨2,by norm_num [zeroFiltration,ofPartition]⟩
    · intro a ha; simp [Partition.IsDetermined,zeroFiltration,ofPartition,ha.not_ge]
    · intro a ha
      obtain ⟨b,hb⟩ := h.low
      have hl := h.neg (min b 0) (min_le_right _ _)
      have e : x (min b 0) = ⊥ := le_bot_iff.mp ((h.mono (min_le_left _ _)).trans hb.le)
      simpa [withBlock,e,zeroFiltration,ofPartition,ha] using hl
  refine ⟨h,zero,fun s t => ?_⟩
  simp only [withBlock,zeroFiltration,ofPartition]
  split_ifs <;> simp

variable [DecidableEq N]

theorem shift_quantile (h : IsLocal x I) (s r : ℝ) (hr : r ∈ Set.Ioc 0 (blockEntropy I (blockKer I))) :
    (x.lift s I).quantile I r = x.quantile I r + s := by
  classical
  let S := {a | r ≤ blockEntropy I (x.withBlock I a)}
  obtain ⟨a,ha⟩ := h.low
  obtain ⟨b,hb⟩ := h.high
  have mem : a ∈ S := by simpa [S,withBlock,ha] using hr.2
  have bd : BddAbove S := by
    refine ⟨b,fun c hc => le_of_not_gt fun hbc => ?_⟩
    have e := top_le_iff.mp (hb.ge.trans (h.mono hbc.le))
    have ht : blockEntropy I ⊤ = 0 := by
      have tt (u v : Config N) : (⊤ : Partition N) u v := trivial
      simp [blockEntropy,tt]
    exact hr.1.not_ge (by simpa [S,withBlock,e,ht] using hc)
  unfold quantile
  simp_rw [saturated]
  change sSup {t | t-s ∈ S} = sSup S + s
  have non : S.Nonempty := ⟨a,mem⟩
  have ne : {t | t-s ∈ S}.Nonempty := ⟨a+s,by simpa⟩
  refine (isLUB_csSup ne ?_).unique ?_
  · exact ⟨sSup S + s, fun _ ht => sub_le_iff_le_add.mp ((isLUB_csSup non bd).1 ht)⟩
  constructor
  · exact fun _ ht => sub_le_iff_le_add.mp ((isLUB_csSup non bd).1 ht)
  · intro z hz
    refine le_sub_iff_add_le.mp ?_
    exact (isLUB_csSup non bd).2 fun u hu => le_sub_iff_add_le.mpr (hz (a:=u+s) (by change u+s-s ∈ S; simpa))

theorem compatible_parallel (h : Compatible I x y) (s : ℝ) :
    gramDist I (x.lift s I) (y.lift s I) = gramDist I x y := by
  unfold gramDist
  rw [intervalIntegral.integral_of_le (blockEntropy_nonneg _ _),
    intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
  apply congrArg Real.sqrt
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  simp only [shift_quantile h.1 s r hr,shift_quantile h.2.1 s r hr,add_sub_add_right_eq_sub]

theorem line (h : IsLocal x I) (s t : ℝ) :
    gramDist I (x.lift s I) (x.lift t I) = √(blockEntropy I (blockKer I)) * |s-t| := by
  unfold gramDist
  rw [intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
  have e : Set.EqOn (fun r => ((x.lift s I).quantile I r - (x.lift t I).quantile I r)^2)
      (fun _ => (s-t)^2) (Set.Ioc (0:ℝ) (blockEntropy I (blockKer I))) := by
    intro r hr
    simp only [shift_quantile h s r hr,shift_quantile h t r hr,add_sub_add_left_eq_sub]
  rw [setIntegral_congr_fun measurableSet_Ioc e]
  simp [Real.volume_real_Ioc_of_le (blockEntropy_nonneg _ _), Real.sqrt_mul (blockEntropy_nonneg _ _),
    Real.sqrt_sq_eq_abs]

omit [DecidableEq N] in
theorem constant_of_midpoint_bound {f : ℝ → ℝ} (hb : ∃ B, ∀ s, f s ≤ B)
    (hm : ∀ s t, 2 * f (s+t) ≤ f s + f (s+2*t)) (s t : ℝ) : f t ≤ f s := by
  obtain ⟨B,hB⟩ := hb
  by_contra hn
  have h := not_le.mp hn
  let d := t-s
  let g (n : ℕ) := f (s+n*d)
  have inc (n : ℕ) : f t - f s ≤ g (n+1) - g n := by
    induction n with
    | zero => simp [g,d]
    | succ n ih =>
      have k := hm (s+n*d) d
      unfold g at *
      push_cast
      push_cast at ih
      ring_nf at *
      linarith
  have grow (n : ℕ) : f s + n * (f t - f s) ≤ g n := by
    induction n with
    | zero => simp [g]
    | succ n ih => push_cast; linarith [inc n]
  obtain ⟨n,hn⟩ := exists_nat_gt ((B - f s)/(f t - f s))
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hn, grow n,show g n ≤ B from hB _]

variable {E : Type*} (d : E → E → ℝ) (F : PartitionFiltration N → E)

def MidBound {E : Type*} (d : E → E → ℝ) :=
  ∀ a b c u v w, 2*d a b = d a c → 2*d b c = d a c →
    2*d u v = d u w → 2*d v w = d u w → 2*d b v ≤ d a u + d c w

/-- On the nose the metric conclusion of M78255:34–35 on admissible inputs.
    The metric inputs on E are independent of all the model's data. -/
theorem isometry (tri : ∀ a b c, d a c ≤ d a b + d b c) (symm : ∀ a b, d a b = d b a)
    (mid : MidBound d)
    (chainDist : ∀ I x y, Compatible I x y → d (F x) (F y) = gramDist I x y)
    (hx : IsLocal x I) (hy : IsLocal y I) (s : ℝ) :
    d (F (x.lift s I)) (F (y.lift s I)) = d (F x) (F y) := by
  let X (s : ℝ) := F (x.lift s I)
  let Y (s : ℝ) := F (y.lift s I)
  let f (s : ℝ) := d (X s) (Y s)
  have bdd : ∃ B, ∀ s, f s ≤ B := by
    refine ⟨gramDist I x zeroFiltration + gramDist I y zeroFiltration,fun t => ?_⟩
    refine (tri (X t) (F (lift t I zeroFiltration)) (Y t)).trans ?_
    unfold X Y
    rw [symm _ (F (lift t I y)),chainDist _ _ _ (compatible_shift (zero_compatible hx) t t),
        chainDist _ _ _ (compatible_shift (zero_compatible hy) t t),
        compatible_parallel (zero_compatible hx),compatible_parallel (zero_compatible hy)]
  have bd : ∀ u t, 2*f (u+t) ≤ f u + f (u+2*t) := by
    intro u t
    have split {z : PartitionFiltration N} (hz : IsLocal z I) (a b : ℝ) (eq : a-b = -t) :
        2*d (F (z.lift a I)) (F (z.lift b I)) = d (F (z.lift u I)) (F (z.lift (u+2*t) I)) := by
      have p := compatible_self hz
      rw [chainDist _ _ _ (compatible_shift p a b),chainDist _ _ _ (compatible_shift p u _),
        line hz,line hz,eq,show u-(u+2*t) = 2*(-t) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    exact mid (X u) (X (u+t)) (X (u+2*t)) (Y u) (Y (u+t)) (Y (u+2*t))
      (split hx _ _ (by ring)) (split hx _ _ (by ring)) (split hy _ _ (by ring)) (split hy _ _ (by ring))
  have eq := le_antisymm (constant_of_midpoint_bound bdd bd 0 s) (constant_of_midpoint_bound bdd bd s 0)
  simpa only [f,X,Y,lift_zero hx,lift_zero hy] using eq

/-- Extract the midpoint bound from exactly the geodesic inequality used
    by the clean interface at one half. -/
theorem mid_of_cn {E : Type*} [MetricSpace E]
    (cn : ∀ x y : E, ∃ m, GeodesicIneq dist x y (1/2) m) : MidBound (E := E) dist := by
  have ht : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have spec (x y m : E) (h : 2*dist x m = dist x y) (h' : 2*dist m y = dist x y) :
      GeodesicIneq dist x y (1/2) m := by
    obtain ⟨z,hz⟩ := cn x y
    have H := hz ht m
    rw [dist_comm m x, show dist x m = dist x y / 2 by linarith,
      show dist m y = dist x y / 2 by linarith] at H
    have : m = z := dist_eq_zero.mp (by nlinarith [dist_nonneg (x:=m) (y:=z)])
    exact this.symm ▸ hz
  intro a b c u v w hb hb' hv hv'
  obtain ⟨m,hm⟩ := cn a w
  have near : 2*dist b m ≤ dist c w := by
    have h := spec a c b hb hb' ht w
    rw [dist_comm w b,dist_comm w a,dist_comm w c] at h
    have t := hm ht b
    rw [dist_comm b a,show dist a b = dist a c/2 by linarith] at t
    nlinarith [dist_nonneg (x:=c) (y:=w)]
  have far : 2*dist m v ≤ dist a u := by
    have h := spec u w v hv hv' ht a
    rw [dist_comm a v] at h
    have t := hm ht v
    rw [dist_comm v m,show dist v w = dist u w/2 by linarith] at t
    nlinarith [dist_nonneg (x:=a) (y:=u)]
  linarith [dist_triangle b m v]

/-- Thus on the archive metric, fixing the chain distances suffices. -/
theorem isometry_of_chain_dist {E : Type*} [MetricSpace E] (F : PartitionFiltration N → E)
    (cn : ∀ x y : E, ∃ m, GeodesicIneq dist x y (1/2) m)
    (chainDist : ∀ I x y, Compatible I x y → dist (F x) (F y) = gramDist I x y)
    (hx : IsLocal x I) (hy : IsLocal y I) (s : ℝ) :
    dist (F (x.lift s I)) (F (y.lift s I)) = dist (F x) (F y) :=
  isometry dist F dist_triangle dist_comm (mid_of_cn cn) chainDist hx hy s

end Shtukas.Pruning.Lifts
