module

public import Mathlib

@[expose] public section

/-!
# Alpöge Dec 2026 — Stage 2 interface: placed tensors, spectral functionals, Euclidean `Flat`, minimal Liouville flats

Faithful human-named restatement of `project-11/src/P/M64375.lean` (lines 13-151) and `P/M82827.lean` (lines 13-51),
namespace `w357961`.  (`project-zeros` copies: `P/M82827.lean` byte-identical; `P/M64375.lean` declaration-identical.)

Design: every `structure`/`def` below is a 1-to-1 transcription (same fields, same order, same quantifiers,
same hypotheses); only names are changed. Additional sanity theorems are included at the end.

Scope & qualifiers:
- Interface library only; omits the interpolation extension `w615083` (`M64375:145-148`) and auxiliary
  helpers (`M64375:26,36,84`).
- `EuclideanFlat.nonTree4Point` proves the **converse** of raw `w219943.w284285` (`M16933:14`).
- Upstream homogeneous `Flat` yields the positive binary package (`w525525`), not full signed `w058570`;
  `w994856` is downstream-only via `P/M27339`.
-/

open Finset Filter Topology

namespace Shtukas.AlpogeCore.Stage2

variable {V V' : Type} {X Y : V → Type}

/-- `w488702` (M64375:13-15): local restriction `(A·T)(x) = Σ_y (Π_v A_v(x_v,y_v)) T(y)`. -/
def restrictEval [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

/-- `v949032` (M64375:17-18): `S ≤ T` via rational local maps. -/
def IsRestriction [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = restrictEval A T x

/-- `w356815` (M64375:20-21): `S ≤ T` via integer local maps. -/
def IsIntRestriction [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = restrictEval (fun v a b => (A v a b : ℚ)) T x

/-- `w595371` (M64375:23-24): vertex-wise Kronecker product. -/
def kron (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

/-- `w857491` (M64375:29): `n`-th vertex-wise tensor power. -/
def tensorPow (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ := ∏ i, T fun v => z v i

/-- `push` (M64375:31): merge vertices along `h : V → V'` (vertex `v'` receives the full alphabet `∀ v, X v`). -/
def pushTensor (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ := T fun v => z (h v) v

/-- `w472680` (M64375:33-34): GHZ / diagonal indicator `1[z constant on S]`. -/
def ghz {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

/-- `Integral` (M64375:38). -/
def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

/-- `w780338` (M64375:40-42): restriction by sign matrices. -/
def signRestrict [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → SignType)
    (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  restrictEval (fun v a b => (A v a b : ℚ)) T

/-- `w186463` (M64375:44-47): `θ·S ≈ Σ_j 2^{-h_j}(A_j·T)` modulo `ℤ`, accuracy `acc`. -/
def SignApprox [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ), ∀ x,
    |θ * S x - ∑ j, (signRestrict (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

/-- `w724855` (M64375:49-53): a class of admissible threshold functions `n₀(C)`. -/
structure ThresholdClass where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1, K * f (K * C) + K * C ≤ h C

/-- `w724855.v233276` (M64375:55-59): all thresholds. -/
def ThresholdClass.all : ThresholdClass where
  mem := Set.univ
  const _ := trivial
  max f _ g _ := ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

/-- `w724855.w670384 A` (M64375:61-77): polynomial thresholds `n₀(C) ≤ c·C^A` (`A = 3` gives `w630478`, M84683:72). -/
def ThresholdClass.poly (A : ℕ) (hA : 1 ≤ A) : ThresholdClass where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC => (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    nlinarith

/-- `w451035 O S T` (M64375:79-82): `S` is asymptotically (fast-)restricted from `T` at threshold class `O`. -/
def AsympRestricts (O : ThresholdClass) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ SignApprox θ (Real.exp (-C * n)) J (tensorPow n S) (tensorPow n T)

/-- `w048932 P` (M64375:88-95): a rational tensor on a finite vertex set with a placement `y : V → P`. -/
structure PlacedTensor (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [fintypeX : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] PlacedTensor.fintypeV PlacedTensor.decEqV PlacedTensor.fintypeX

/-- `w156992` (M64375:99-101). -/
abbrev place {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (y : V → P) :
    PlacedTensor P :=
  ⟨V, X, T, y⟩

/-- `w048932.v818434` (M64375:103): `Σ_v log |X_v|`. -/
noncomputable def PlacedTensor.logSize {P : Type} (x : PlacedTensor P) : ℝ := ∑ v, Real.log (Fintype.card (x.X v))

/-- `w048932.w185712` (M64375:105-106): support-entropy `≤ N`. -/
def PlacedTensor.SupportEntropyLE {P : Type} (x : PlacedTensor P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧ ∑ v, Real.log (A v).card ≤ N

/-- `v412880 P` (M64375:108-124): a log-valued asymptotic-spectrum functional on placed tensors. -/
structure SpectralFunctional (P : Type) where
  val : PlacedTensor P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (y : V → P),
    val (place (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), IsRestriction S T → S ≠ 0 →
      val (place S y) ≤ val (place T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
      val (place (kron S T) y) = val (place S y) + val (place T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P), T ≠ 0 →
      val (place (pushTensor h T) y) = val (place T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (S T : (∀ v, X v) → ℚ)
    (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 → val (place (S + T) y) ≤ max (val (place S y)) (val (place T y)) +
      val (place (ghz (A := Bool) (univ : Finset V)) y)
  collapse : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (place T y) = 0

namespace SpectralFunctional
variable {P : Type} (F : SpectralFunctional P)

/-- `v412880.g` (M64375:129-130): normalised GHZ value. -/
noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (place (ghz (A := Bool) (univ : Finset V)) y) / Real.log 2

/-- `v412880.d` (M64375:132): induced 2-point "distance". -/
noncomputable def d (p q : P) : ℝ := F.g ![p, q]

/-- `v412880.v974137 O` (M64375:134-137): monotone along asymptotic restriction of integral tensors. -/
def AsympMonotone (O : ThresholdClass) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S → Integral T → S ≠ 0 → T ≠ 0 →
      AsympRestricts O S T → F.val (place S y) ≤ F.val (place T y)

/-- `v412880.w078039` (M64375:139). -/
abbrev AsympMonotoneAll : Prop := F.AsympMonotone ThresholdClass.all

/-- `v412880.w098372` (M64375:141): pointwise order. -/
def LE (F G : SpectralFunctional P) : Prop := ∀ x, F.val x ≤ G.val x

/-- pull-back of a spectral functional along a map of placement spaces (new; = raw `v412880.v663963`, used at
M37296:38). -/
def pullback {Q : Type} (f : Q → P) : SpectralFunctional Q where
  val x := F.val ⟨x.V, x.X, x.T, f ∘ x.y⟩
  zero y := F.zero (f ∘ y)
  mono S T y h hS := F.mono S T (f ∘ y) h hS
  mul S T y hS hT := F.mul S T (f ∘ y) hS hT
  push h T y hT := F.push h T (f ∘ y) hT
  add S T y hS hT hST := F.add S T (f ∘ y) hS hT hST
  collapse T y hy := F.collapse T (f ∘ y) fun u v => congrArg f (hy u v)

theorem pullback_d {Q : Type} (f : Q → P) (p q : Q) : (F.pullback f).d p q = F.d (f p) (f q) := by
  simp only [d, g, pullback]
  congr 3
  funext i; fin_cases i <;> rfl

theorem pullback_asympMonotone {Q : Type} (f : Q → P) {O : ThresholdClass} (h : F.AsympMonotone O) :
    (F.pullback f).AsympMonotone O :=
  fun S T y hS hT hS0 hT0 hST => h S T (f ∘ y) hS hT hS0 hT0 hST

end SpectralFunctional

/-- `w219943 O` (M64375:150-151): a non-tree 4-point functional (crossing separation). -/
def NonTree4Point (O : ThresholdClass) : Prop :=
  ∃ F : SpectralFunctional (Fin 4), F.AsympMonotone O ∧ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

/-- `v297605` (M82827:13): the Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `Flat` (M82827:15-16): a spectral functional on the plane whose 2-point distance is Euclidean distance.
(**Only** this one extra field; the Crofton half-perimeter below is *not* a field.) -/
structure EuclideanFlat extends SpectralFunctional Plane where
  d_eq_dist : ∀ p q, toSpectralFunctional.d p q = dist p q

namespace EuclideanFlat
variable (F : EuclideanFlat)

/-- (M82827:21): topology of pointwise convergence of `val`. -/
instance : TopologicalSpace EuclideanFlat := TopologicalSpace.induced (fun F => F.val) inferInstance

/-- `Flat.w735106` (M82827:23): positive homogeneity under dilation of placements. -/
def Homogeneous : Prop :=
  ∀ (x : PlacedTensor Plane) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

/-- `Flat.w844658` (M82827:25-26): Crofton half-perimeter `½∫₀^{2π} max_v ⟨y_v, (cos θ, sin θ)⟩ dθ`. -/
noncomputable def croftonHalfPerimeter {V : Type} [Fintype V] (y : V → Plane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end EuclideanFlat

/-- `w303269 O` (M82827:30). -/
def ExistsFlat (O : ThresholdClass) : Prop := ∃ F : EuclideanFlat, F.AsympMonotone O

/-- `w873584` (M82827:32). -/
abbrev ExistsFlatAll : Prop := ExistsFlat ThresholdClass.all

/-- `Flat.w684939 F x S s H c` (M82827:34-38): for infinitely many `m` there are `S`-adic integral
approximants `y_p ≡ T^{⊗m} (mod p^{b_p})`, `|y_p| ≤ e^{Hm}`, `F(y_p) ≤ s·m`, and `|T^{⊗m}| e^{cm} ≤ Π_{p∈S} p^{b_p}`. -/
def EuclideanFlat.LiouvilleData (F : EuclideanFlat) (x : PlacedTensor Plane) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, tensorPow m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (place (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(tensorPow m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

/-- `w039973` (M82827:40-51): a closed set `K` of homogeneous flats (`K` is not required to be a cone), a pointwise-minimal `F ∈ K`, and the
`S`-adic Liouville inequality.  NB: `∃ C : ℝ` (no positivity), and "near `F` on `L`" is one-sided (`G ≤ F + δ`). -/
structure MinimalLiouvilleFlat where
  K : Set EuclideanFlat
  closed : IsClosed K
  homogeneous : ∀ G ∈ K, G.Homogeneous
  F : EuclideanFlat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.LE F.toSpectralFunctional → G = F
  liouville : ∀ (L : List (PlacedTensor Plane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : PlacedTensor Plane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.SupportEntropyLE N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.LiouvilleData x S s H (C * N) → v - κ * N ≤ max s 0

/-! ## Verified consequences (additional verified consequences) -/

namespace EuclideanFlat
variable (F : EuclideanFlat)

/-- The flat distance is a genuine metric on the plane (immediate from `d_eq_dist`). -/
theorem d_self (p : Plane) : F.d p p = 0 := by rw [F.d_eq_dist, dist_self]
theorem d_comm (p q : Plane) : F.d p q = F.d q p := by rw [F.d_eq_dist, F.d_eq_dist, dist_comm]
theorem d_triangle (p q r : Plane) : F.d p r ≤ F.d p q + F.d q r := by
  rw [F.d_eq_dist, F.d_eq_dist, F.d_eq_dist]; exact dist_triangle p q r

/-- Crofton half-perimeter of a one-point configuration is `0` (consistent with `collapse`). -/
theorem crofton_const {V : Type} [Fintype V] [Nonempty V] (p : Plane) :
    croftonHalfPerimeter (fun _ : V => p) = 0 := by
  simp only [croftonHalfPerimeter, ciSup_const]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · simp [integral_cos, integral_sin, Real.sin_two_pi, Real.cos_two_pi]
  · exact (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  · exact (Real.continuous_sin.const_mul _).intervalIntegrable _ _

/-- Crofton half-perimeter is positively homogeneous (matches `Homogeneous`). -/
theorem crofton_smul {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) {t : ℝ} (ht : 0 ≤ t) :
    croftonHalfPerimeter (fun v => t • y v) = t * croftonHalfPerimeter y := by
  simp only [croftonHalfPerimeter]
  have h : ∀ θ : ℝ, (⨆ v, ((t • y v) 0 * Real.cos θ + (t • y v) 1 * Real.sin θ)) =
      t * ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ) := by
    intro θ
    rw [Real.mul_iSup_of_nonneg ht]
    congr 1; funext v
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  simp only [h, intervalIntegral.integral_const_mul]
  ring

end EuclideanFlat

/-- the unit square `0=(0,0), 1=(1,0), 2=(1,1), 3=(0,1)` (cyclic labelling). -/
noncomputable def square : Fin 4 → Plane := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

private theorem dist_plane (a b c d : ℝ) : dist (!₂[a, b] : Plane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- **Converse direction to Alpöge's `w219943.w284285`** (M16933:14, `NonTree → Flat`): every Euclidean flat
yields a non-tree 4-point functional (pull back along the unit square: sides `1`, diagonals `√2`). -/
theorem EuclideanFlat.nonTree4Point (F : EuclideanFlat) {O : ThresholdClass} (hF : F.AsympMonotone O) :
    NonTree4Point O := by
  refine ⟨F.toSpectralFunctional.pullback square, F.pullback_asympMonotone square hF, ?_⟩
  have s0 : square 0 = !₂[0, 0] := rfl
  have s1 : square 1 = !₂[1, 0] := rfl
  have s2 : square 2 = !₂[1, 1] := rfl
  have s3 : square 3 = !₂[0, 1] := rfl
  simp only [SpectralFunctional.pullback_d, F.d_eq_dist, s0, s1, s2, s3, dist_plane]
  have h2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num
  linarith

/-- Hence `ExistsFlat O → NonTree4Point O`; with Alpöge's `w219943.w284285` this makes the two equivalent. -/
theorem ExistsFlat.nonTree4Point {O : ThresholdClass} (h : ExistsFlat O) : NonTree4Point O :=
  let ⟨F, hF⟩ := h; F.nonTree4Point hF

end Shtukas.AlpogeCore.Stage2
