module

public import Shtukas.AlpogeStage3Arakelov

@[expose] public section

/-! Formal consequences of the arithmetic comparison fields. No integral or
    residue realization is assumed to exist. -/

open Shtukas.AlpogeCore.Stage3
open scoped ENNReal
noncomputable section
namespace Shtukas.FrontA
open SubmoduleSystem

section Projection
variable {R : Type} [CommRing R] {S : SubmoduleSystem.{0} R}
  {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def selectMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun j i => if i = f j then 1 else 0

omit [Fintype κ] in
theorem matAct_selectMatrix (f : κ → ι) : matAct S.W (selectMatrix R f) = LinearMap.funLeft R S.W f := by
  classical
  ext x i
  simp [matAct,selectMatrix,LinearMap.funLeft]

theorem extSum_iff {A : S.Sub ι} {B : S.Sub κ} {x : ι ⊕ κ → S.W} :
    x ∈ (A.extSum B).1 ↔ (x ∘ Sum.inl) ∈ A.1 ∧ (x ∘ Sum.inr) ∈ B.1 := Iff.rfl

theorem extSum_map_left (A : S.Sub ι) (B : S.Sub κ) :
    (A.extSum B).map (selectMatrix R Sum.inl) = A := by
  apply Sub.ext
  ext x
  show x ∈ (A.extSum B).1.map (matAct S.W (selectMatrix R Sum.inl)) ↔ _
  rw [matAct_selectMatrix,Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (extSum_iff.mp hy).1
  · intro hx
    exact ⟨Sum.elim x 0, extSum_iff.mpr ⟨hx, B.1.zero_mem⟩, rfl⟩

theorem extSum_map_right (A : S.Sub ι) (B : S.Sub κ) :
    (A.extSum B).map (selectMatrix R Sum.inr) = B := by
  apply Sub.ext
  ext x
  show x ∈ (A.extSum B).1.map (matAct S.W (selectMatrix R Sum.inr)) ↔ _
  rw [matAct_selectMatrix,Submodule.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (extSum_iff.mp hy).2
  · intro hx
    exact ⟨Sum.elim 0 x, extSum_iff.mpr ⟨A.1.zero_mem, hx⟩, rfl⟩

theorem inf_comap_extSum_left (A A' : S.Sub ι) (B : S.Sub κ) :
    A.extSum B ⊓ A'.comap (selectMatrix R Sum.inl) = (A ⊓ A').extSum B := by
  apply Sub.ext
  ext x
  change (x ∈ (A.extSum B).1 ∧ x ∈ A'.1.comap (matAct S.W (selectMatrix R Sum.inl))) ↔ _
  rw [matAct_selectMatrix,extSum_iff,extSum_iff]
  change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
  tauto

theorem inf_comap_extSum_right (A : S.Sub ι) (B B' : S.Sub κ) :
    A.extSum B ⊓ B'.comap (selectMatrix R Sum.inr) = A.extSum (B ⊓ B') := by
  apply Sub.ext
  ext x
  change (x ∈ (A.extSum B).1 ∧ x ∈ B'.1.comap (matAct S.W (selectMatrix R Sum.inr))) ↔ _
  rw [matAct_selectMatrix,extSum_iff,extSum_iff]
  change ((_ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _)
  tauto

theorem bot_extSum_bot : (⊥ : S.Sub ι).extSum (⊥ : S.Sub κ) = ⊥ := by
  apply Sub.ext
  ext x
  rw [extSum_iff]
  change ((x ∘ Sum.inl) ∈ (⊥ : Submodule R (ι → S.W)) ∧ (x ∘ Sum.inr) ∈ (⊥ : Submodule R (κ → S.W))) ↔
    x ∈ (⊥ : Submodule R (ι ⊕ κ → S.W))
  simp only [Submodule.mem_bot]
  exact ⟨fun h => funext (fun i => Sum.casesOn i (congrFun h.1) (congrFun h.2)), fun h => h ▸ ⟨rfl,rfl⟩⟩

theorem top_extSum_top : (⊤ : S.Sub ι).extSum (⊤ : S.Sub κ) = ⊤ := by
  apply Sub.ext
  ext x
  rw [extSum_iff]
  exact ⟨fun _ => Submodule.mem_top,fun _ => ⟨Submodule.mem_top,Submodule.mem_top⟩⟩

open Classical in
def embLeft (R : Type) [CommRing R] (ι κ : Type) : Matrix (ι ⊕ κ) ι R :=
  fun k i => match k with
  | .inl j => if i = j then 1 else 0
  | .inr _ => 0

open Classical in
def embRight (R : Type) [CommRing R] (ι κ : Type) : Matrix (ι ⊕ κ) κ R :=
  fun k j => match k with
  | .inl _ => 0
  | .inr i => if j = i then 1 else 0

omit [Fintype κ] in
theorem matAct_embLeft (x : ι → S.W) :
    matAct S.W (embLeft R ι κ) x = Sum.elim x (0 : κ → S.W) := by
  classical
  funext k; cases k with
  | inl j => simp [matAct,embLeft,Finset.sum_ite_eq']
  | inr j => simp [matAct,embLeft]

omit [Fintype ι] in
theorem matAct_embRight (x : κ → S.W) :
    matAct S.W (embRight R ι κ) x = Sum.elim (0 : ι → S.W) x := by
  classical
  funext k; cases k with
  | inl j => simp [matAct,embRight]
  | inr j => simp [matAct,embRight,Finset.sum_ite_eq']

theorem map_embLeft_le (A : S.Sub ι) (B : S.Sub κ) : A.map (embLeft R ι κ) ≤ A.extSum B := by
  rintro x ⟨y,hy,rfl⟩
  rw [matAct_embLeft]
  exact extSum_iff.mpr ⟨hy,B.1.zero_mem⟩

theorem map_embRight_le (A : S.Sub ι) (B : S.Sub κ) : B.map (embRight R ι κ) ≤ A.extSum B := by
  rintro x ⟨y,hy,rfl⟩
  rw [matAct_embRight]
  exact extSum_iff.mpr ⟨A.1.zero_mem,hy⟩

theorem extSum_eq_sup_emb (A : S.Sub ι) (B : S.Sub κ) :
    A.extSum B = A.map (embLeft R ι κ) ⊔ B.map (embRight R ι κ) := by
  refine le_antisymm ?_ (sup_le (map_embLeft_le A B) (map_embRight_le A B))
  intro x hx
  obtain ⟨hl,hr⟩ := extSum_iff.mp hx
  change x ∈ A.1.map (matAct S.W (embLeft R ι κ)) ⊔ B.1.map (matAct S.W (embRight R ι κ))
  exact Submodule.mem_sup.mpr ⟨Sum.elim (x ∘ Sum.inl) 0,
    ⟨x ∘ Sum.inl,hl, matAct_embLeft _⟩, Sum.elim 0 (x ∘ Sum.inr),
    ⟨x ∘ Sum.inr,hr, matAct_embRight _⟩, funext fun k => by cases k <;> simp⟩

theorem map_comap_adj {t : Matrix κ ι R} {A : S.Sub ι} {B : S.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.comap t := Submodule.map_le_iff_le_comap

end Projection

section MatrixInclusions
variable {R R' : Type} [CommRing R] [CommRing R']
  {M : SubmoduleSystem.{0} R} {T : SubmoduleSystem.{0} R'}
  (j : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι)

/-- External sums follow from pushforward inclusions alone, regardless of ranks.
    Use both projections for one inclusion and both injections for the other. -/
theorem extSum_of_map_le
    (hm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (j S).map (intMat R' t) ≤ j (S.map (intMat R t)))
    {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    j (A.extSum B) = (j A).extSum (j B) := by
  have scast {γ : Type} (f : γ → ι ⊕ κ) (R : Type) [CommRing R] :
      intMat R (selectMatrix ℤ f) = selectMatrix R f := by
    ext i k; by_cases h : k = f i <;> simp [selectMatrix,h]
  have lcast (R : Type) [CommRing R] : intMat R (embLeft ℤ ι κ) = embLeft R ι κ := by
    ext k i; cases k with
    | inl j => by_cases h : i = j <;> simp [embLeft,h]
    | inr j => simp [embLeft]
  have rcast (R : Type) [CommRing R] : intMat R (embRight ℤ ι κ) = embRight R ι κ := by
    ext k i; cases k with
    | inl j => simp [embRight]
    | inr j => by_cases h : i = j <;> simp [embRight,h]
  have h₁ := hm (selectMatrix ℤ Sum.inl) (A.extSum B)
  have h₂ := hm (selectMatrix ℤ Sum.inr) (A.extSum B)
  simp only [scast, extSum_map_left] at h₁
  simp only [scast, extSum_map_right] at h₂
  refine le_antisymm ?_ ?_
  · intro x hx
    apply extSum_iff.mpr
    have hL := (map_comap_adj.mp h₁) (show x ∈ (j (A.extSum B)).1 from hx)
    have hR := (map_comap_adj.mp h₂) (show x ∈ (j (A.extSum B)).1 from hx)
    change matAct T.W (selectMatrix R' Sum.inl) x ∈ (j A).1 at hL
    change matAct T.W (selectMatrix R' Sum.inr) x ∈ (j B).1 at hR
    rw [matAct_selectMatrix] at hL hR
    exact ⟨hL,hR⟩
  · have hl := hm (embLeft ℤ ι κ) A
    have hr := hm (embRight ℤ ι κ) B
    rw [lcast,lcast] at hl; rw [rcast,rcast] at hr
    rw [extSum_eq_sup_emb]
    exact sup_le (hl.trans (j.monotone (map_embLeft_le A B))) (hr.trans (j.monotone (map_embRight_le A B)))

end MatrixInclusions

section Integral
variable {M : RankedModuleSpace.{0} ℚ} {T : PadicLattice}
  (j : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι)

/-- Pushforward inclusion is the mate of the stored equality on restricted pullbacks. -/
theorem intMap_map_of_inf_comap
    (hc : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      j (S ⊓ S'.comap (intMat ℚ t)) = j S ⊓ (j S').comap t)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (j S).map t ≤ j (S.map (intMat ℚ t)) := by
  apply map_comap_adj.mpr
  have h : S ≤ (S.map (intMat ℚ t)).comap (intMat ℚ t) := map_comap_adj.mp le_rfl
  have e := hc t S (S.map (intMat ℚ t))
  rw [inf_eq_left.mpr h] at e
  exact e.le.trans inf_le_right

end Integral

section Rank
variable {R : Type} [CommRing R] (M : RankedModuleSpace.{0} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_extSum_bot (A : M.Sub ι) (B : M.Sub κ) :
    M.rel (A.extSum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have hr := M.rel_map (selectMatrix R (Sum.inr : κ → ι ⊕ κ)) ((⊥ : M.Sub ι).extSum B) ⊥
  rw [extSum_map_right, sup_bot_eq, ← M.rel_inf ((⊥ : M.Sub ι).extSum B)
    ((⊥ : M.Sub κ).comap (selectMatrix R Sum.inr)), inf_comap_extSum_right, inf_bot_eq, bot_extSum_bot] at hr
  have hl := M.rel_map (selectMatrix R (Sum.inl : ι → ι ⊕ κ)) (A.extSum B) ⊥
  rw [extSum_map_left, sup_bot_eq, ← M.rel_inf (A.extSum B)
    ((⊥ : M.Sub ι).comap (selectMatrix R Sum.inl)), inf_comap_extSum_left, inf_bot_eq] at hl
  have he : (⊥ : M.Sub ι).extSum B ≤ A.extSum B := by
    intro x h
    exact extSum_iff.mpr ⟨(show (⊥ : M.Sub ι).1 ≤ A.1 from bot_le) (extSum_iff.mp h).1, (extSum_iff.mp h).2⟩
  rw [M.rel_add bot_le he, ← hl, ← hr]

theorem val_extSum (A : M.Sub ι) (B : M.Sub κ) : M.val (A.extSum B) = M.val A + M.val B := by
  rw [RankedModuleSpace.val,rel_extSum_bot,ENNReal.toReal_add (RankedModuleSpace.rel_ne_top _ _) (RankedModuleSpace.rel_ne_top _ _)]
  rfl
end Rank

end Shtukas.FrontA
