module

public import Mathlib
public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-!
# XOR Non-Distributivity of `M.Sub Unit`

Scope: proves `no_distributive : (A : LocalGaussianSpace K) → BoxCuts (A.M.Sub Unit) → ¬ Distributes (A.M.Sub Unit)`
purely inside the valued lattice, using only `chain`, `act`, `act_val`, `act_F`, `add`, and the explicit
`BoxCuts` hypothesis (`P/M99878:25-26`, retained explicitly until the generic box library is ported).
-/

/-
XOR, in the lattice itself. The only additional input at the final theorem
is the general level formula (M99878:25–26), not any probabilistic model,
independence, covariance, or property of these particular bits.
-/
open Shtukas.AlpogeCore.Stage3 Filter Topology MeasureTheory
open Shtukas.AlpogeCore.Stage3.PartitionFiltration
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Shtukas.Pruning.Xor

section Cancellation
open ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

def Distributes (L : Type*) [Lattice L] :=
  ∀ x y z : L, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)

-- Unlike the raw library, the clean interface has no CAT(0) proof.
def BoxCuts (L : Type*) [CompleteValuedLattice L] : Prop :=
  ∀ (x y : L2Filtration L) (c : ℝ), (L2Filtration.box x y).step c =
    ⨅ d ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (d - a)

structure Sandwich (x y z : L2Filtration L) : Prop where
  lower : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a+b)
  upper : ∀ a b c, a+b < c → z.step c ≤ x.step a ⊔ y.step b

theorem sandwich_box (H : BoxCuts L) (x y : L2Filtration L) :
    Sandwich x y (L2Filtration.box x y) := by
  constructor
  · intro a b
    rw [H]
    refine le_iInf₂ fun d hd => le_iSup_of_le a (inf_le_inf_left _ (y.anti ?_))
    change d < a + b at hd
    linarith
  · intro a b c hc
    rw [H]
    refine iInf₂_le_of_le (a+b) hc (iSup_le fun t => ?_)
    rcases le_total a t with ha|ha
    · exact inf_le_left.trans ((x.anti ha).trans le_sup_left)
    · exact inf_le_right.trans ((y.anti (by linarith : b ≤ a+b-t)).trans le_sup_right)

private theorem le_by_val {U V : L} (h : val U ≤ val V) (h' : V ≤ U) : U ≤ V :=
  le_of_eq (h'.eq_or_lt.resolve_right fun ht => (strict ht).not_ge h).symm

/-- The common factor x can be cancelled under finite distributivity, even
    for unbounded filtrations. First move the cut of x up until it disappears. -/
theorem cancel_le (D : Distributes L) {x y w z : L2Filtration L}
    (h : Sandwich x y z) (k : Sandwich x w z) (b : ℝ) : y.step b ≤ w.step b := by
  rw [w.left b]
  refine le_iInf₂ fun c hc => ?_
  change c < b at hc
  let δ := (b-c)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have small (a : ℝ) : y.step b ⊓ x.step a ≤ w.step c := by
    let U := y.step b ⊓ x.step a
    let V := w.step c
    let f : ℕ → L := fun n => x.step (a + n * δ)
    have push (n : ℕ) : U ≤ f n ⊔ V := by
      induction n with
      | zero => exact inf_le_right.trans (by simp [f])
      | succ n ih =>
        have g : y.step b ⊓ f n ≤ f (n+1) ⊔ V := by
          rw [inf_comm]
          exact (h.lower _ _).trans (k.upper _ _ _ (by push_cast; unfold δ; linarith))
        exact (le_inf (show U ≤ y.step b from inf_le_left) ih).trans
          ((D _ _ _).trans (sup_le g (inf_le_right.trans le_sup_right)))
    have hf : Antitone f := fun m n hmn => x.anti
      (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hδ.le) _)
    obtain ⟨B,hB,lim⟩ := down f hf ⟨0, by rintro _ ⟨n,rfl⟩; exact L2Filtration.val_nonneg' _⟩
    have e : B = ⊥ := by
      refine le_bot_iff.mp ?_
      rw [← x.bot]
      refine le_iInf fun r => ?_
      obtain ⟨n,hn⟩ := exists_nat_gt ((r-a)/δ)
      exact (hB n).trans (x.anti (by linarith [(div_lt_iff₀ hδ).mp hn]))
    rw [e, CompleteValuedLattice.val_bot] at lim
    have bv : val (U ⊔ V) - val V ≤ 0 := by
      refine ge_of_tendsto' lim fun n => ?_
      have m := strict.monotone (sup_le (push n) (show V ≤ f n ⊔ V from le_sup_right))
      linarith [modular (f n) V, L2Filtration.val_nonneg' (f n ⊓ V)]
    exact le_sup_left.trans (le_by_val (sub_nonpos.mp bv) le_sup_right)
  -- Now take the low tail of x to top.
  let f : ℕ → L := fun n => x.step (-(n : ℝ))
  have hf : Monotone f := fun m n hmn => x.anti (neg_le_neg (by exact_mod_cast hmn))
  obtain ⟨B,hB,lim⟩ := up f hf ⟨val (⊤ : L), by rintro _ ⟨n,rfl⟩; exact strict.monotone le_top⟩
  have e : B = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← x.top]
    refine iSup_le fun a => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (-a)
    exact (x.anti (show -(n : ℝ) ≤ a by linarith)).trans (hB n)
  rw [e] at lim
  have v : val (⊤ : L) ≤ val (⊤ : L) + val (y.step b ⊓ w.step c) - val (y.step b) := by
    refine le_of_tendsto' lim fun n => ?_
    have m := strict.monotone (le_inf inf_le_left (small (-(n:ℝ))))
    have p := strict.monotone (show y.step b ⊔ f n ≤ ⊤ from le_top)
    change val (y.step b ⊓ f n) ≤ _ at m
    linarith [modular (y.step b) (f n)]
  exact (le_by_val (by linarith : val (y.step b) ≤ val (y.step b ⊓ w.step c)) inf_le_left).trans inf_le_right

end Cancellation

abbrev N := GridAlphabet
abbrev Cfg := Config N
abbrev Part := Partition N
abbrev PF := PartitionFiltration N

def bit (i : ℕ) : N := (0,i)
def bits (i : ℕ) (ω : Cfg) : Fin 2 := ω (bit i)
set_option warn.classDefReducibility false
def oneBit (i : ℕ) : Part := Setoid.ker (bits i)
def parity (i j : ℕ) : Part := Setoid.ker fun ω => bits i ω + bits j ω
def J : Finset N := {bit 0,bit 1}

theorem ne_bit {i j : ℕ} (h : i ≠ j) : bit i ≠ bit j :=
  fun e => h (congrArg (fun n : ℕ × ℕ => n.2) e)

theorem ker_one (i : ℕ) : blockKer {bit i} = oneBit i := by
  apply Setoid.ext
  intro x y
  rw [blockKer_iff]
  simp; rfl

theorem ker_j : blockKer J = oneBit 0 ⊓ oneBit 1 := by
  apply Setoid.ext
  intro x y
  rw [blockKer_iff]
  change _ ↔ bits 0 x = bits 0 y ∧ bits 1 x = bits 1 y
  simp [J,bits]; rfl

theorem ker_parity : blockKer J ≤ parity 0 1 := by
  rw [ker_j]
  intro x y h
  change bits 0 x = bits 0 y ∧ bits 1 x = bits 1 y at h
  exact congrArg₂ (· + ·) h.1 h.2

def mix (i j : ℕ) (ω : Cfg) : Cfg :=
  Function.update ω (bit j) (show Fin 2 from bits i ω + bits j ω)

theorem mix_fix {i j : ℕ} (h : i ≠ j) (ω : Cfg) : bits i (mix i j ω) = bits i ω := by
  exact Function.update_of_ne (ne_bit h) _ _

theorem mix_flip (i j : ℕ) (ω : Cfg) : bits j (mix i j ω) = bits i ω + bits j ω := by
  exact Function.update_self _ _ _

theorem twice (a b : Fin 2) : a + (a + b) = b := by revert a b; decide

theorem mix_inv {i j : ℕ} (h : i ≠ j) : Function.Involutive (mix i j) := by
  intro ω
  funext n
  by_cases hn : n = bit j
  · subst n
    change bits j (mix i j (mix i j ω)) = bits j ω
    rw [mix_flip, mix_fix h, mix_flip, twice]
  · exact (show mix i j (mix i j ω) n = mix i j ω n from Function.update_of_ne hn _ _).trans (Function.update_of_ne hn _ _)

def shear {i j : ℕ} (h : i ≠ j) : Equiv.Perm Cfg := (mix_inv h).toPerm

theorem renames {i j : ℕ} (h : i ≠ j) : Renaming (shear h) {bit i, bit j} := by
  constructor
  · intro ω
    refine outsideKer_iff.mpr fun n hn => ?_
    have ne : n ≠ bit j := by simp at hn; exact hn.2
    exact Function.update_of_ne ne _ _
  · intro ω ω' e
    rw [blockKer_iff] at e ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at e ⊢
    change bits i (mix i j ω) = bits i (mix i j ω') ∧ bits j (mix i j ω) = bits j (mix i j ω')
    rw [mix_fix h, mix_fix h, mix_flip, mix_flip]
    exact ⟨e.1, congrArg₂ (· + ·) e.1 e.2⟩

def perm {i j : ℕ} (h : i ≠ j) : localPerms N := ⟨shear h, _, renames h⟩

theorem move_fixed {i j : ℕ} (h : i ≠ j) : Partition.move (shear h) (oneBit i) = oneBit i := by
  apply Setoid.ext
  intro x y
  change bits i (mix i j x) = bits i (mix i j y) ↔ _
  rw [mix_fix h, mix_fix h]
  rfl

theorem move_parity {i j : ℕ} (h : i ≠ j) : Partition.move (shear h) (oneBit j) = parity i j := by
  apply Setoid.ext
  intro x y
  change bits j (mix i j x) = bits j (mix i j y) ↔ _
  rw [mix_flip, mix_flip]
  rfl

theorem parity_comm (i j : ℕ) : parity i j = parity j i := by
  unfold parity
  congr 1
  funext ω
  rw [add_comm]

theorem move_J (h : (0:ℕ) ≠ 1) : Partition.move (shear h) (blockKer J) = blockKer J := by
  have key {x y : Cfg} (e : blockKer J x y) : blockKer J (mix 0 1 x) (mix 0 1 y) :=
    (renames h).2 x y e
  refine Setoid.ext fun x y => ⟨fun e => ?_, fun e => key e⟩
  change blockKer J (mix 0 1 x) (mix 0 1 y) at e
  simpa only [mix_inv h x, mix_inv h y] using key e

section Partitions
variable {I : Finset N} {Y : Part}

theorem separated (I : Finset N) : blockKer I ⊓ outsideKer I = ⊥ := by
  apply le_bot_iff.mp
  intro x y e
  change blockKer I x y ∧ outsideKer I x y at e
  change x = y
  funext n
  by_cases hn : n ∈ I
  · exact blockKer_iff.mp e.1 n hn
  · exact outsideKer_iff.mp e.2 n hn

theorem stepLocal (h : blockKer I ≤ Y) : IsLocal (ofPartition Y) I := by
  constructor
  · intro a b hab
    unfold ofPartition
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | linarith
  · apply (((Set.finite_singleton (⊤ : Part)).insert Y).insert ⊥).subset
    rintro _ ⟨t,rfl⟩
    simp only [ofPartition]; split_ifs <;> simp
  · intro t
    by_cases ht : t ≤ 0
    · exact ⟨1,one_pos,fun s hs => by simp [ofPartition,ht,hs.2.trans ht]⟩
    by_cases ht' : t ≤ 1
    · refine ⟨t,not_le.mp ht,fun s hs => ?_⟩
      have hs0 : 0 < s := by simpa using hs.1
      simp [ofPartition,ht,ht',hs0.not_ge,hs.2.trans ht']
    · refine ⟨t-1,sub_pos.mpr (not_le.mp ht'),fun s hs => ?_⟩
      have hs1 : 1 < s := by simpa using hs.1
      simp [ofPartition,ht,ht',hs1.not_ge,(zero_lt_one.trans hs1).not_ge]
  · exact ⟨0,by simp [ofPartition]⟩
  · exact ⟨2,by norm_num [ofPartition]⟩
  · intro t ht
    simp only [Partition.IsDetermined,ofPartition,ite_eq_right ht.not_ge]
    split <;> first | exact h | exact le_top
  · intro t ht
    simp [withBlock,ofPartition,ht,separated]

theorem compatibleFull (h : blockKer I ≤ Y) :
    Compatible I (ofPartition (blockKer I)) (ofPartition Y) := by
  refine ⟨stepLocal le_rfl,stepLocal h,fun s t => ?_⟩
  simp only [withBlock,ofPartition]
  split_ifs <;> simp [h]

theorem add_step (Y Z : Part) : add (ofPartition Y) (ofPartition Z) = ofPartition (Y ⊓ Z) := by
  funext t
  simp only [add,ofPartition]; split_ifs <;> simp

theorem move_step (g : Equiv.Perm Cfg) (Y : Part) :
    move g (ofPartition Y) = ofPartition (Partition.move g Y) := by
  funext t
  simp only [move,ofPartition]; split_ifs
  · exact Setoid.ext fun _ _ => g.symm.injective.eq_iff
  · rfl
  · rfl
end Partitions

section Gram
abbrev Words (I : Finset N) := (n : I) → Fin (SizedAlphabet.size (n : N))
variable (I : Finset N)

theorem entropy_full : blockEntropy I (blockKer I) = Real.log (Fintype.card (Words I)) := by
  classical
  have h (a b : Words I) : blockKer I (zeroExtend I a) (zeroExtend I b) ↔ b = a := by
    constructor
    · intro h
      funext n
      simpa [zeroExtend,n.property] using (blockKer_iff.mp h n n.property).symm
    · rintro rfl; exact (blockKer I).refl' _
  unfold blockEntropy
  simp_rw [h]
  have card (a : Words I) : (Finset.univ.filter fun b : Words I => b = a) = {a} := by ext; simp
  simp_rw [card, Finset.dens_eq_card_div_card,Finset.card_singleton]
  rw [Finset.expect_const Finset.univ_nonempty]
  simp [one_div]; norm_cast

theorem entropy_top : blockEntropy I ⊤ = 0 := by
  classical
  have h (a b : Words I) : (⊤ : Part) (zeroExtend I a) (zeroExtend I b) := trivial
  simp [blockEntropy,h]

theorem quantile_pos {Y : Part} (h : blockKer I ≤ Y) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 (blockEntropy I (blockKer I))) :
    quantile (ofPartition Y) I r = if r ≤ blockEntropy I Y then 1 else 0 := by
  have botcase (t : ℝ) (ht : t ≤ 0) : r ≤ blockEntropy I (withBlock (ofPartition Y) I t) := by
    simpa [withBlock,ofPartition,ht] using hr.2
  have topcase (t : ℝ) (ht : 1 < t) : ¬ r ≤ blockEntropy I (withBlock (ofPartition Y) I t) := by
    simp [withBlock,ofPartition,ht.not_ge,(zero_lt_one.trans ht).not_ge, entropy_top,hr.1]
  have middle (t : ℝ) (h₁ : ¬ t ≤ 0) (h₂ : ¬ 1 < t) : withBlock (ofPartition Y) I t = Y := by
    simp [withBlock,ofPartition,h₁,not_lt.mp h₂,h]
  unfold quantile
  split
  next he =>
    convert csSup_Iic (a := (1 : ℝ)) using 2
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_Iic]
    by_cases hl : t ≤ 0
    · exact iff_of_true (botcase _ hl) (hl.trans zero_le_one)
    by_cases hu : 1 < t
    · exact iff_of_false (topcase _ hu) hu.not_ge
    rw [middle _ hl hu]
    exact iff_of_true he (not_lt.mp hu)
  next he =>
    convert csSup_Iic (a := (0 : ℝ)) using 2
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_Iic]
    by_cases hl : t ≤ 0
    · exact iff_of_true (botcase _ hl) hl
    by_cases hu : 1 < t
    · exact iff_of_false (topcase _ hu) hl
    rw [middle _ hl hu]
    exact iff_of_false he hl

theorem gram_full : gram I (ofPartition (blockKer I)) (ofPartition (blockKer I)) =
    Real.log (Fintype.card (Words I)) := by
  rw [← entropy_full I,gram,intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
  refine (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1:ℝ)) ?_).trans ?_
  · intro r hr
    simp [quantile_pos I le_rfl hr,hr.2]
  · simp [Real.volume_real_Ioc_of_le (blockEntropy_nonneg _ _)]

theorem card_one (i : ℕ) : Fintype.card (Words {bit i}) = 2 := by
  simp [Words, bit]; rfl

theorem card_J : Fintype.card (Words J) = 4 := by
  simp [Words, J]; rfl

-- Extra verification of the mixed pairing from the original covariance proof.
def slot (i : ℕ) (hi : bit i ∈ J) : J := ⟨bit i,hi⟩
def flip (i : ℕ) (hi : bit i ∈ J) (w : Words J) : Words J :=
  Function.update w (slot i hi) (show Fin 2 from 1 + bits i (zeroExtend J w))

theorem read_slot (i : ℕ) (hi : bit i ∈ J) (w : Words J) :
    bits i (zeroExtend J w) = w (slot i hi) := by
  unfold bits zeroExtend
  rw [dite_eq_left hi]
  rfl

theorem flip_eval (i : ℕ) (hi : bit i ∈ J) (w : Words J) :
    bits i (zeroExtend J (flip i hi w)) = 1 + bits i (zeroExtend J w) := by
  rw [read_slot i hi]
  exact Function.update_self _ _ _

theorem flip_inv (i : ℕ) (hi : bit i ∈ J) : Function.Involutive (flip i hi) := by
  intro w
  funext n
  by_cases hn : n = slot i hi
  · subst n
    rw [← read_slot i hi (flip i hi (flip i hi w)),← read_slot i hi w,flip_eval,flip_eval,twice]
  · exact (show flip i hi (flip i hi w) n = flip i hi w n from Function.update_of_ne hn _ _).trans
      (Function.update_of_ne hn _ _)

theorem entropy_binary (f : Cfg → Fin 2) (g : Words J → Words J) (hg : Function.Involutive g)
    (hf : ∀ w, f (zeroExtend J (g w)) = 1 + f (zeroExtend J w)) :
    blockEntropy J (Setoid.ker f) = Real.log 2 := by
  classical
  have h (a : Words J) : (Finset.univ.filter fun w : Words J =>
      Setoid.ker f (zeroExtend J a) (zeroExtend J w)).card = 2 := by
    let P (w : Words J) := Setoid.ker f (zeroExtend J a) (zeroExtend J w)
    have inv (w) : P (g w) ↔ ¬ P w := by
      change f _ = f _ ↔ ¬ f _ = f _
      rw [hf]
      exact (by decide : ∀ b c : Fin 2, b = 1+c ↔ ¬ b = c) _ _
    have e : (Finset.univ.filter P).card = (Finset.univ.filter (fun w => ¬ P w)).card := by
      exact Finset.card_bij' (fun w _ => g w) (fun w _ => g w)
        (by simp [inv]) (by simp [inv]) (fun w _ => hg w) (fun w _ => hg w)
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    rw [Finset.card_univ,card_J] at total
    change (Finset.univ.filter P).card = 2
    omega
  unfold blockEntropy
  simp_rw [Finset.dens_eq_card_div_card,h,card_J]
  rw [Finset.expect_const Finset.univ_nonempty]
  norm_num
  simp [one_div]

theorem entropy_one (i : ℕ) (hi : bit i ∈ J) : blockEntropy J (oneBit i) = Real.log 2 :=
  entropy_binary (bits i) _ (flip_inv i hi) (flip_eval i hi)

theorem entropy_parity : blockEntropy J (parity 0 1) = Real.log 2 := by
  have h0 : bit 0 ∈ J := by simp [J]
  have h1 : bit 1 ∈ J := by simp [J]
  apply entropy_binary (fun w => bits 0 w + bits 1 w) _ (flip_inv 0 h0)
  intro w
  have keep : bits 1 (zeroExtend J (flip 0 h0 w)) = bits 1 (zeroExtend J w) := by
    rw [read_slot 1 h1,read_slot 1 h1]
    exact Function.update_of_ne (show slot 1 h1 ≠ slot 0 h0 from fun e =>
      ne_bit (by decide : (1:ℕ) ≠ 0) (congrArg Subtype.val e)) _ _
  rw [keep,flip_eval,add_assoc]

theorem gram_pair {Y Z : Part} (hy : blockKer J ≤ Y) (hz : blockKer J ≤ Z)
    (h : blockEntropy J Y ≤ blockEntropy J (blockKer J)) (h' : blockEntropy J Y ≤ blockEntropy J Z) :
    gram J (ofPartition Y) (ofPartition Z) = blockEntropy J Y := by
  rw [gram,intervalIntegral.integral_of_le (blockEntropy_nonneg _ _)]
  refine (setIntegral_congr_fun measurableSet_Ioc
    (g := (Set.Ioc 0 (blockEntropy J Y)).indicator (fun _ => (1:ℝ))) ?_).trans ?_
  · intro r hr
    simp only [quantile_pos J hy hr,quantile_pos J hz hr,Set.indicator_apply]
    by_cases er : r ≤ blockEntropy J Y
    · simp [er,hr.1,er.trans h']
    · simp [er]
  · rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc le_rfl h)]
    simp [Real.volume_real_Ioc_of_le (blockEntropy_nonneg _ _)]

theorem mixed : gram J (ofPartition (blockKer J)) (ofPartition (parity 0 1)) = Real.log 2 := by
  have le : blockEntropy J (parity 0 1) ≤ blockEntropy J (blockKer J) := by
    rw [entropy_parity,entropy_full,card_J]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have e := gram_pair ker_parity (le_refl _) le le
  unfold gram at e ⊢
  simp_rw [mul_comm (quantile (ofPartition (blockKer J)) J _)]
  exact e.trans entropy_parity

end Gram

section Obstruction
variable {K : Type} [Field K] (A : LocalGaussianSpace K)

def X (Y : Part) := A.F (ofPartition Y)

theorem equivariant (g : localPerms N) {I : Finset N} {Y : Part} (h : blockKer I ≤ Y) (a : ℝ) :
    (A.act.hom g).app Unit ((X A Y).step a) = (X A (Partition.move g.1 Y)).step a := by
  unfold X
  rw [A.act_F g _ _ ⟨I,stepLocal h⟩, move_step]

theorem shearing (H : BoxCuts (A.M.Sub Unit)) (D : Distributes (A.M.Sub Unit)) :
    ∀ a, (X A (oneBit 1)).step a ≤ (X A (oneBit 0)).step a := by
  have h0 := (ker_one 0).le
  have h1 := (ker_one 1).le
  have e : X A (blockKer J) = L2Filtration.box (X A (oneBit 0)) (X A (oneBit 1)) := by
    unfold X
    rw [ker_j,← add_step,A.add _ _ _ _ (stepLocal h0) (stepLocal h1)
      (Finset.disjoint_singleton.mpr (ne_bit (by decide)))]
  have h : Sandwich (X A (oneBit 0)) (X A (oneBit 1)) (X A (blockKer J)) := by
    rw [e]; exact sandwich_box H _ _
  have ne : (0:ℕ) ≠ 1 := by decide
  have k : Sandwich (X A (oneBit 0)) (X A (parity 0 1)) (X A (blockKer J)) := by
    constructor
    · intro a b
      have t := OrderHomClass.mono ((A.act.hom (perm ne)).app Unit) (h.lower a b)
      rw [InfHomClass.map_inf, equivariant A _ h0, equivariant A _ h1, equivariant A _ (le_refl (blockKer J))] at t
      simpa only [perm,move_fixed ne,move_parity ne,move_J ne] using t
    · intro a b c hc
      have t := OrderHomClass.mono ((A.act.hom (perm ne)).app Unit) (h.upper a b c hc)
      rw [SupHomClass.map_sup, equivariant A _ h0, equivariant A _ h1, equivariant A _ (le_refl (blockKer J))] at t
      simpa only [perm,move_fixed ne,move_parity ne,move_J ne] using t
  intro a
  have t := OrderHomClass.mono ((A.act.hom (perm ne.symm)).app Unit) (cancel_le D h k a)
  rw [equivariant A _ h1, equivariant A _ ker_parity] at t
  have flip : Partition.move (shear ne.symm) (parity 0 1) = oneBit 0 := by
    rw [parity_comm,← move_parity ne.symm]
    refine Setoid.ext fun x y => ?_
    change (oneBit 0) (mix 1 0 (mix 1 0 x)) (mix 1 0 (mix 1 0 y)) ↔ _
    rw [mix_inv ne.symm x, mix_inv ne.symm y]
  simpa only [perm,move_fixed ne.symm,flip] using t

open ProbabilityTheory

theorem marginal (I : Finset N) (p : ℝ) (hp : p ^ 2 = Real.log (Fintype.card (Words I))) (a : ℝ) :
    A.M.val ((X A (blockKer I)).step (p*a)) =
      (gaussianReal 0 1).real {t | p*a ≤ p*t} := by
  rw [← gram_full] at hp
  have h := stepLocal (le_refl (blockKer I))
  have t := A.chain I _ _ ⟨I,h⟩ ⟨I,h⟩ (compatibleFull le_rfl) p p 0 hp
    (by rw [← hp,pow_two]) (by simpa using hp) (p*a) (p*a)
  rw [inf_idem,gaussianLaw_diag] at t
  exact t

/-- The clean interface plus just the raw general box-level theorem.
    Only act_F, add and the diagonal cases of chain are used. -/
theorem no_distributive (H : BoxCuts (A.M.Sub Unit)) : ¬ Distributes (A.M.Sub Unit) := by
  intro D
  let p := √(Real.log 2)
  let q := √(Real.log 4)
  have lh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < p := Real.sqrt_pos.mpr lh
  have hq : 0 < q := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hp2 : p^2 = Real.log 2 := Real.sq_sqrt lh.le
  have hq2 : q^2 = Real.log 4 := Real.sq_sqrt (Real.log_pos (by norm_num)).le
  have lt : q < p+p := by
    have hl : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have h := (sandwich_box H (X A (oneBit 0)) (X A (oneBit 1))).lower p p
  rw [inf_eq_right.mpr (shearing A H D p)] at h
  unfold X at h
  rw [← A.add _ _ _ _ (stepLocal (ker_one 0).le) (stepLocal (ker_one 1).le)
    (Finset.disjoint_singleton.mpr (ne_bit (by decide))),add_step,← ker_j,← ker_one 1] at h
  have m := RankedModuleSpace.val_strictMono.monotone h
  have s := marginal A {bit 1} p (by rw [card_one]; norm_num; exact hp2) 1
  have t := marginal A J q (by rw [card_J]; norm_num; exact hq2) ((p+p)/q)
  rw [mul_one] at s
  rw [mul_div_cancel₀ _ hq.ne'] at t
  have es : {a : ℝ | p ≤ p*a} = {a : ℝ | q ≤ q*a} := by
    ext a; simp [le_mul_iff_one_le_right hp,le_mul_iff_one_le_right hq]
  rw [es] at s
  exact (gaussianTail_strictAnti hq lt).not_ge (s.symm.le.trans (m.trans t.le))

end Obstruction
end Shtukas.Pruning.Xor
