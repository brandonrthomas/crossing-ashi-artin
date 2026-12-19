module

public import Mathlib

@[expose] public section

/-!
# Artin Euler factors over number fields

For a Galois extension `L/K` of number fields and a complex representation `ρ` of
`Gal(L/K)`, the Euler factor at a finite place `v` of `K` is `det(1 - z • Frob_Q)` acting
on the inertia invariants `V^{I_Q}`, for a prime `Q ∣ v` of `𝓞 L` and an arithmetic
Frobenius `Frob_Q` at `Q`. The definitions `inertiaInvariants`, `IsFrobeniusAt`,
`IsEulerFactor`, `RegularizedArtinGRH`, `RegularizedHolomorphy` and
`RegularizedArtinHolomorphy` below are verbatim copies of the target statements.

Main results (all proved from Mathlib, no analytic input):

* `IsEulerFactor.unique`: the Euler factor does not depend on the choice of `Q ∣ v` or of
  the Frobenius at `Q`, so `IsEulerFactor ρ v P` determines `P`.
* `exists_isEulerFactor`, `eulerFactor`, `isEulerFactor_iff`: existence and the canonical
  Euler factor.
* `IsEulerFactor.eq_det_of_inertia_eq_bot`: at an unramified prime the Euler factor is
  `det(1 - z • ρ Frob)` on all of `V`.
* `inertia_eq_bot_of_not_dvd_differentIdeal`, `finite_setOf_ramified`: primes not
  dividing the different ideal have trivial inertia, so only finitely many places ramify.
* `unramifiedFrobenii`, `mem_unramifiedFrobenii_iff_isConj`: the Frobenius elements at
  unramified primes over `v` form one conjugacy class.
* `eulerFactor_of_isCompl`, `finrank_invariants_of_isCompl`, `eulerFactor_of_trivial`,
  `eulerFactor_of_equiv`: Euler factors and invariants of direct sums, of trivial and of
  isomorphic representations.
* `exists_isCompl_invariants`, `eulerFactor_split_invariants`: Maschke splitting
  `V = V^G ⊕ W` with `W^G = 0`, and `P_v(z) = (1 - z) ^ dim V^G · P_v^W(z)`.
* `frobeniusWeight`: the arithmetic Frobenius class weights of a Galois number field
  `L/ℚ`, with nonnegativity, mass bounds, finiteness of the defective primes (through the
  different ideal) and centrality.
* `regularizedProduct_of_irreducible`: Maschke reduction of the regularized Euler product
  statement to nontrivial irreducible representations and the trivial character.
* `differentiable_zetaRegularized`, `hasProd_riemannZeta_places`: `(s - 1) ζ(s)` is entire
  and `ζ` is the Euler product over the finite places of `ℚ`.
* `coindInvariantsEquiv`, `invariants_comp_of_surjective`: Frobenius reciprocity
  `(Coind_H^G σ)^G ≃ σ^H` and invariants of inflations, giving
  `InducedRationalModel.finrank_invariants` (the pole order of an induced model).
* `regularizedArtinGRH_of_rational`, `regularizedArtinHolomorphy_of_rational`: the target
  propositions from the nontrivial irreducible case over `ℚ`, the Riemann hypothesis (only
  for the GRH statement) and the explicit inductivity hypothesis `ArtinInductionToRat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

open NumberField IsDedekindDomain
open scoped Pointwise

namespace Shtukas.Stage3g

section Definitions

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

def RegularizedHolomorphy (ρ : Representation ℂ (L ≃ₐ[K] L) V) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
  ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)

end Definitions

def RegularizedArtinGRH : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, IsEulerFactor ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)

def RegularizedArtinHolomorphy : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), RegularizedHolomorphy ρ

/-! ### Linear algebra: characteristic determinants under intertwining equivalences -/

section Determinants

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- `det (1 - z • g)` is unchanged under an intertwining linear equivalence. -/
theorem det_one_sub_smul_of_intertwine (e : M ≃ₗ[ℂ] N) {f : Module.End ℂ M}
    {g : Module.End ℂ N} (h : ∀ x, g (e x) = e (f x)) (z : ℂ) :
    LinearMap.det (1 - z • g) = LinearMap.det (1 - z • f) := by
  have hg : (1 - z • g) = (e : M →ₗ[ℂ] N) ∘ₗ (1 - z • f) ∘ₗ (e.symm : N →ₗ[ℂ] M) := by
    ext y
    have hy := h (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at hy
    simp [hy]
  rw [hg, LinearMap.det_conj]

end Determinants

/-! ### Inertia invariants, Frobenius elements and the Galois action on primes -/

section Galois

variable {K L : Type} [Field K] [Field L] [Algebra K L] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem mem_inertiaInvariants {ρ : Representation ℂ (L ≃ₐ[K] L) V} {Q : Ideal (𝓞 L)} {x : V} :
    x ∈ inertiaInvariants ρ Q ↔ ∀ τ ∈ Q.inertia (L ≃ₐ[K] L), ρ τ x = x := by
  simp [inertiaInvariants, Representation.mem_invariants]

/-- The specification's Frobenius condition is Mathlib's `IsArithFrobAt` for a prime
lying over `v`. -/
theorem isFrobeniusAt_iff_isArithFrobAt {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    {Q : Ideal (𝓞 L)} (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    IsFrobeniusAt v σ Q ↔ IsArithFrobAt (𝓞 K) σ Q := by
  have hu : Q.under (𝓞 K) = v.asIdeal := hQ
  unfold IsFrobeniusAt IsArithFrobAt AlgHom.IsArithFrobAt
  rw [hu]
  rfl

/-- A prime lying over a finite place is nonzero. -/
theorem ne_bot_of_comap_eq {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)}
    (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) : Q ≠ ⊥ := by
  rintro rfl
  apply v.ne_bot
  rw [← hQ]
  exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))

/-- Galois conjugates of `Q` lie over the same ideal of `𝓞 K`. -/
theorem smul_comap_eq (g : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) :
    (g • Q).comap (algebraMap (𝓞 K) (𝓞 L)) = Q.comap (algebraMap (𝓞 K) (𝓞 L)) := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

/-- Galois conjugates of a prime ideal are prime. -/
theorem smul_isPrime (g : L ≃ₐ[K] L) {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime) : (g • Q).IsPrime := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isPrime _ _

/-- Conjugating a Frobenius at `Q` by `g` gives a Frobenius at `g • Q`. -/
theorem IsFrobeniusAt.conj {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L} {Q : Ideal (𝓞 L)}
    (h : IsFrobeniusAt v σ Q) (g : L ≃ₐ[K] L) : IsFrobeniusAt v (g * σ * g⁻¹) (g • Q) := by
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow']
  simpa [mul_smul] using h (g⁻¹ • x)

/-- Two Frobenius elements at the same prime differ by an element of inertia. -/
theorem IsFrobeniusAt.mul_inv_mem_inertia {v : HeightOneSpectrum (𝓞 K)} {σ σ' : L ≃ₐ[K] L}
    {Q : Ideal (𝓞 L)} (h : IsFrobeniusAt v σ Q) (h' : IsFrobeniusAt v σ' Q) :
    σ * σ'⁻¹ ∈ Q.inertia (L ≃ₐ[K] L) := by
  intro x
  simpa [mul_smul] using sub_mem (h (σ'⁻¹ • x)) (h' (σ'⁻¹ • x))

/-- A Frobenius element at `Q` stabilizes `Q`. -/
theorem IsFrobeniusAt.smul_eq {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L} {Q : Ideal (𝓞 L)}
    (hQ : Q.IsPrime) (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (h : IsFrobeniusAt v σ Q) : σ • Q = Q :=
  IsArithFrobAt.mem_stabilizer ((isFrobeniusAt_iff_isArithFrobAt hQv).mp h)

/-- The Galois action transports inertia invariants: `ρ g` maps `V^{I_Q}` into `V^{I_{gQ}}`. -/
theorem apply_mem_inertiaInvariants_smul (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (Q : Ideal (𝓞 L)) (g : L ≃ₐ[K] L) {x : V} (hx : x ∈ inertiaInvariants ρ Q) :
    ρ g x ∈ inertiaInvariants ρ (g • Q) := by
  rw [mem_inertiaInvariants] at hx ⊢
  intro τ hτ
  rw [Ideal.inertia_smul, Subgroup.mem_map] at hτ
  obtain ⟨τ', hτ', rfl⟩ := hτ
  have : (MulAut.conj g : (L ≃ₐ[K] L) →* (L ≃ₐ[K] L)) τ' = g * τ' * g⁻¹ := rfl
  rw [this, ← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    map_mul, mul_apply_eq_comp, hx τ' hτ']

/-- `ρ g` as a linear equivalence `V^{I_Q} ≃ V^{I_{gQ}}`. -/
def inertiaInvariantsSmulEquiv (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L))
    (g : L ≃ₐ[K] L) : inertiaInvariants ρ Q ≃ₗ[ℂ] inertiaInvariants ρ (g • Q) where
  toFun x := ⟨ρ g x, apply_mem_inertiaInvariants_smul ρ Q g x.2⟩
  invFun y := ⟨ρ g⁻¹ y, by
    have h := apply_mem_inertiaInvariants_smul ρ (g • Q) g⁻¹ y.2
    rwa [inv_smul_smul] at h⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv x := by
    ext
    simp [← mul_apply_eq_comp, ← map_mul]
  right_inv y := by
    ext
    simp [← mul_apply_eq_comp, ← map_mul]

theorem inertiaInvariantsSmulEquiv_apply (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (Q : Ideal (𝓞 L)) (g : L ≃ₐ[K] L) (x : inertiaInvariants ρ Q) :
    (inertiaInvariantsSmulEquiv ρ Q g x : V) = ρ g x := rfl

theorem inertiaInvariantsSmulEquiv_symm_apply (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (Q : Ideal (𝓞 L)) (g : L ≃ₐ[K] L) (y : inertiaInvariants ρ (g • Q)) :
    ((inertiaInvariantsSmulEquiv ρ Q g).symm y : V) = ρ g⁻¹ y := rfl

/-- A Galois element stabilizing `Q` preserves `V^{I_Q}`. -/
theorem mapsTo_inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) {Q : Ideal (𝓞 L)}
    {σ : L ≃ₐ[K] L} (hσ : σ • Q = Q) {x : V} (hx : x ∈ inertiaInvariants ρ Q) :
    ρ σ x ∈ inertiaInvariants ρ Q := by
  have h := apply_mem_inertiaInvariants_smul ρ Q σ hx
  rwa [hσ] at h

/-- The restriction of `ρ σ` to the inertia invariants, for `σ` stabilizing `Q`. -/
def frobeniusRestrict (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L))
    (σ : L ≃ₐ[K] L) (hσ : σ • Q = Q) : Module.End ℂ (inertiaInvariants ρ Q) :=
  (ρ σ).restrict fun _ hx => mapsTo_inertiaInvariants ρ hσ hx

theorem frobeniusRestrict_apply (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L))
    (σ : L ≃ₐ[K] L) (hσ : σ • Q = Q) (x : inertiaInvariants ρ Q) :
    (frobeniusRestrict ρ Q σ hσ x : V) = ρ σ x := rfl

/-- Two Frobenius elements at the same prime induce the same endomorphism of the
inertia invariants. -/
theorem frobenius_endomorphism_eq {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} {σ σ' : L ≃ₐ[K] L}
    (hσ : IsFrobeniusAt v σ Q) (hσ' : IsFrobeniusAt v σ' Q)
    {A A' : Module.End ℂ (inertiaInvariants ρ Q)} (hA : ∀ x, (A x : V) = ρ σ x)
    (hA' : ∀ x, (A' x : V) = ρ σ' x) : A = A' := by
  ext x
  have hτ := hσ.mul_inv_mem_inertia hσ'
  have hfix := mem_inertiaInvariants.mp (A' x).2 _ hτ
  rw [hA, ← hfix, hA', ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]

end Galois

/-! ### Well-definedness, existence and the canonical Euler factor -/

section EulerFactor

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

omit [NumberField K] [NumberField L] in
/-- The data `(Q, σ, ρ σ|_{V^{I_Q}})` is a valid choice in `IsEulerFactor`. -/
theorem isEulerFactor_of_isFrobeniusAt (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime)
    (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : L ≃ₐ[K] L}
    (hσ : IsFrobeniusAt v σ Q) :
    IsEulerFactor ρ v
      (fun z => LinearMap.det (1 - z • frobeniusRestrict ρ Q σ (hσ.smul_eq hQ hQv))) :=
  ⟨Q, hQ, hQv, σ, hσ, _, frobeniusRestrict_apply ρ Q σ _, fun _ => rfl⟩

/-- **Well-definedness of Artin Euler factors.** Any two choices of a prime `Q ∣ v`, of a
Frobenius element at `Q`, and of the induced endomorphism of `V^{I_Q}` give the same
polynomial `det (1 - z • A)`. Primes over `v` are conjugate, conjugation transports
inertia invariants and Frobenius elements, and two Frobenius elements at one prime differ
by inertia. -/
theorem IsEulerFactor.unique [IsGalois K L] {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    {v : HeightOneSpectrum (𝓞 K)} {P P' : ℂ → ℂ} (h : IsEulerFactor ρ v P)
    (h' : IsEulerFactor ρ v P') : P = P' := by
  obtain ⟨Q, hQ, hQv, σ, hσ, A, hA, hP⟩ := h
  obtain ⟨Q', hQ', hQ'v, σ', hσ', A', hA', hP'⟩ := h'
  obtain ⟨g, rfl⟩ : ∃ g : L ≃ₐ[K] L, Q' = g • Q :=
    Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q Q'
      (hQv.trans hQ'v.symm)
  let e := inertiaInvariantsSmulEquiv ρ Q g
  let B : Module.End ℂ (inertiaInvariants ρ (g • Q)) :=
    (e : inertiaInvariants ρ Q →ₗ[ℂ] inertiaInvariants ρ (g • Q)) ∘ₗ A ∘ₗ
      (e.symm : inertiaInvariants ρ (g • Q) →ₗ[ℂ] inertiaInvariants ρ Q)
  have hB : ∀ y, (B y : V) = ρ (g * σ * g⁻¹) y := by
    intro y
    change (e (A (e.symm y)) : V) = _
    rw [inertiaInvariantsSmulEquiv_apply, hA, inertiaInvariantsSmulEquiv_symm_apply, map_mul,
      map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have hBA : B = A' := frobenius_endomorphism_eq (hσ.conj g) hσ' hB hA'
  funext z
  rw [hP, hP', ← hBA]
  refine (det_one_sub_smul_of_intertwine e (fun x => ?_) z).symm
  change e (A (e.symm (e x))) = e (A x)
  rw [LinearEquiv.symm_apply_apply]

omit [NumberField K] [NumberField L] in
/-- Every finite place of `K` has a prime of `𝓞 L` above it. -/
theorem exists_prime_over (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal := by
  obtain ⟨Q, -, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) v.asIdeal ⊥
    (by
      rw [Ideal.under, Ideal.comap_bot_of_injective _
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  exact ⟨Q, hQ, hQv⟩

/-- Every prime above a finite place has a Frobenius element (Mathlib's `IsArithFrobAt`). -/
theorem exists_isFrobeniusAt [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)}
    (hQ : Q.IsPrime) (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q := by
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ne_bot_of_comap_eq hQv)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  exact ⟨σ, (isFrobeniusAt_iff_isArithFrobAt hQv).mpr hσ⟩

/-- Euler factors exist at every finite place. -/
theorem exists_isEulerFactor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) : ∃ P : ℂ → ℂ, IsEulerFactor ρ v P := by
  obtain ⟨Q, hQ, hQv⟩ := exists_prime_over (L := L) v
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt hQ hQv
  exact ⟨_, isEulerFactor_of_isFrobeniusAt ρ hQ hQv hσ⟩

/-- The (unique) Artin Euler factor of `ρ` at `v`. -/
def eulerFactor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) : ℂ → ℂ :=
  (exists_isEulerFactor ρ v).choose

/-- The canonical Euler factor satisfies the specification predicate. -/
theorem isEulerFactor_eulerFactor [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : HeightOneSpectrum (𝓞 K)) : IsEulerFactor ρ v (eulerFactor ρ v) :=
  (exists_isEulerFactor ρ v).choose_spec

/-- `IsEulerFactor ρ v P` determines `P`. -/
theorem isEulerFactor_iff [IsGalois K L] {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ} : IsEulerFactor ρ v P ↔ P = eulerFactor ρ v :=
  ⟨fun h => h.unique (isEulerFactor_eulerFactor ρ v),
    fun h => h ▸ isEulerFactor_eulerFactor ρ v⟩

/-- The canonical Euler factor computed from any prime over `v` and any Frobenius at it. -/
theorem eulerFactor_eq_det [IsGalois K L] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime)
    (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : L ≃ₐ[K] L}
    (hσ : IsFrobeniusAt v σ Q) (z : ℂ) :
    eulerFactor ρ v z = LinearMap.det (1 - z • frobeniusRestrict ρ Q σ (hσ.smul_eq hQ hQv)) :=
  congrFun ((isEulerFactor_iff.mp (isEulerFactor_of_isFrobeniusAt ρ hQ hQv hσ)).symm) z

omit [NumberField K] [NumberField L] in
/-- With trivial inertia the inertia invariants are all of `V`. -/
theorem inertiaInvariants_eq_top {ρ : Representation ℂ (L ≃ₐ[K] L) V} {Q : Ideal (𝓞 L)}
    (hI : Q.inertia (L ≃ₐ[K] L) = ⊥) : inertiaInvariants ρ Q = ⊤ := by
  refine eq_top_iff.mpr fun x _ => mem_inertiaInvariants.mpr fun τ hτ => ?_
  rw [hI, Subgroup.mem_bot] at hτ
  simp [hτ]

/-- **Unramified Euler factors.** If some prime `Q ∣ v` has trivial inertia and `σ` is a
Frobenius at `Q`, then every Euler factor of `ρ` at `v` is `det (1 - z • ρ σ)` on `V`. -/
theorem IsEulerFactor.eq_det_of_inertia_eq_bot [IsGalois K L]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V} {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (h : IsEulerFactor ρ v P) {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime)
    (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) (hI : Q.inertia (L ≃ₐ[K] L) = ⊥)
    {σ : L ≃ₐ[K] L} (hσ : IsFrobeniusAt v σ Q) (z : ℂ) :
    P z = LinearMap.det (1 - z • ρ σ) := by
  rw [h.unique (isEulerFactor_of_isFrobeniusAt ρ hQ hQv hσ)]
  exact (det_one_sub_smul_of_intertwine (LinearEquiv.ofTop _ (inertiaInvariants_eq_top hI))
    (fun _ => rfl) z).symm

end EulerFactor

/-! ### Direct sums and trivial representations -/

section Decomposition

variable {H : Type*} [Group H] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Complementary subrepresentations have complementary underlying submodules. -/
theorem Subrepresentation.isCompl_toSubmodule {ρ : Representation ℂ H V}
    {W W' : Subrepresentation ρ} (h : IsCompl W W') :
    IsCompl W.toSubmodule W'.toSubmodule := by
  constructor
  · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, h.inf_eq_bot]
    rfl
  · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, h.sup_eq_top]
    rfl

/-- The sum map `W^H × W'^H → V^H` for invariant subspaces `W, W'`. -/
def invariantsSum (ρ : Representation ℂ H V) {W W' : Submodule ℂ V}
    (ρ₁ : Representation ℂ H W) (ρ₂ : Representation ℂ H W')
    (h₁ : ∀ h x, (ρ₁ h x : V) = ρ h x) (h₂ : ∀ h x, (ρ₂ h x : V) = ρ h x) :
    (ρ₁.invariants × ρ₂.invariants) →ₗ[ℂ] ρ.invariants where
  toFun x := ⟨((x.1 : W) : V) + ((x.2 : W') : V), by
    rw [Representation.mem_invariants]
    intro h
    rw [map_add, ← h₁, ← h₂, (Representation.mem_invariants _ _).mp x.1.2 h,
      (Representation.mem_invariants _ _).mp x.2.2 h]⟩
  map_add' x y := by
    ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' c x := by
    ext
    simp [smul_add]

theorem invariantsSum_apply (ρ : Representation ℂ H V) {W W' : Submodule ℂ V}
    (ρ₁ : Representation ℂ H W) (ρ₂ : Representation ℂ H W')
    (h₁ : ∀ h x, (ρ₁ h x : V) = ρ h x) (h₂ : ∀ h x, (ρ₂ h x : V) = ρ h x)
    (x : ρ₁.invariants × ρ₂.invariants) :
    (invariantsSum ρ ρ₁ ρ₂ h₁ h₂ x : V) = ((x.1 : W) : V) + ((x.2 : W') : V) := rfl

/-- For complementary `G`-stable submodules the invariants are the product of the invariants. -/
theorem invariantsSum_bijective (ρ : Representation ℂ H V) {W W' : Submodule ℂ V}
    (hc : IsCompl W W') (ρ₁ : Representation ℂ H W) (ρ₂ : Representation ℂ H W')
    (h₁ : ∀ h x, (ρ₁ h x : V) = ρ h x) (h₂ : ∀ h x, (ρ₂ h x : V) = ρ h x) :
    Function.Bijective (invariantsSum ρ ρ₁ ρ₂ h₁ h₂) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨a, b⟩ hx
    have h0 : ((a : W) : V) + ((b : W') : V) = 0 := congrArg Subtype.val hx
    have ha : ((a : W) : V) = 0 := by
      refine (Submodule.disjoint_def.mp hc.disjoint) _ (a : W).2 ?_
      rw [eq_neg_of_add_eq_zero_left h0]
      exact neg_mem (b : W').2
    have hb : ((b : W') : V) = 0 := by rwa [ha, zero_add] at h0
    simp only [Submodule.mem_bot, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    exact ⟨Subtype.ext (Subtype.ext ha), Subtype.ext (Subtype.ext hb)⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := u))
    have hfix : ∀ h, ρ h a = a ∧ ρ h b = b := by
      intro h
      have hab := (Representation.mem_invariants _ _).mp hu h
      rw [map_add] at hab
      have ha' : ρ h a ∈ W := h₁ h ⟨a, ha⟩ ▸ (ρ₁ h ⟨a, ha⟩).2
      have hb' : ρ h b ∈ W' := h₂ h ⟨b, hb⟩ ▸ (ρ₂ h ⟨b, hb⟩).2
      have hd : ρ h a - a = 0 := by
        refine (Submodule.disjoint_def.mp hc.disjoint) _ (sub_mem ha' ha) ?_
        rw [show ρ h a - a = b - ρ h b by rw [sub_eq_sub_iff_add_eq_add, add_comm b, hab]]
        exact sub_mem hb hb'
      refine ⟨sub_eq_zero.mp hd, ?_⟩
      rw [sub_eq_zero.mp hd] at hab
      exact add_left_cancel hab
    exact ⟨(⟨⟨a, ha⟩, (Representation.mem_invariants _ _).mpr fun h =>
        Subtype.ext ((h₁ h _).trans (hfix h).1)⟩,
      ⟨⟨b, hb⟩, (Representation.mem_invariants _ _).mpr fun h =>
        Subtype.ext ((h₂ h _).trans (hfix h).2)⟩), rfl⟩

/-- Invariants of complementary invariant subspaces add up: the sum map
`W^H × W'^H → V^H` is a linear equivalence. -/
def invariantsProdEquiv (ρ : Representation ℂ H V) {W W' : Submodule ℂ V} (hc : IsCompl W W')
    (ρ₁ : Representation ℂ H W) (ρ₂ : Representation ℂ H W')
    (h₁ : ∀ h x, (ρ₁ h x : V) = ρ h x) (h₂ : ∀ h x, (ρ₂ h x : V) = ρ h x) :
    (ρ₁.invariants × ρ₂.invariants) ≃ₗ[ℂ] ρ.invariants :=
  LinearEquiv.ofBijective (invariantsSum ρ ρ₁ ρ₂ h₁ h₂) (invariantsSum_bijective ρ hc ρ₁ ρ₂ h₁ h₂)

theorem invariantsProdEquiv_apply (ρ : Representation ℂ H V) {W W' : Submodule ℂ V}
    (hc : IsCompl W W') (ρ₁ : Representation ℂ H W) (ρ₂ : Representation ℂ H W')
    (h₁ : ∀ h x, (ρ₁ h x : V) = ρ h x) (h₂ : ∀ h x, (ρ₂ h x : V) = ρ h x)
    (x : ρ₁.invariants × ρ₂.invariants) :
    (invariantsProdEquiv ρ hc ρ₁ ρ₂ h₁ h₂ x : V) = ((x.1 : W) : V) + ((x.2 : W') : V) := rfl

/-- Dimensions of invariants are additive on complementary subrepresentations. -/
theorem finrank_invariants_of_isCompl [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)
    {W W' : Subrepresentation ρ} (hc : IsCompl W W') :
    Module.finrank ℂ ρ.invariants = Module.finrank ℂ W.toRepresentation.invariants +
      Module.finrank ℂ W'.toRepresentation.invariants := by
  rw [← (invariantsProdEquiv ρ (Subrepresentation.isCompl_toSubmodule hc) W.toRepresentation
    W'.toRepresentation (fun _ _ => rfl) (fun _ _ => rfl)).finrank_eq, Module.finrank_prod]

/-- A trivial representation is its own space of invariants. -/
theorem invariants_eq_top_of_trivial {ρ : Representation ℂ H V} (hρ : ∀ g, ρ g = 1) :
    ρ.invariants = ⊤ :=
  eq_top_iff.mpr fun x _ => (Representation.mem_invariants _ _).mpr fun g => by simp [hρ g]

/-- The invariants `V^H` as a subrepresentation. -/
def invariantsSubrepresentation (ρ : Representation ℂ H V) : Subrepresentation ρ :=
  ⟨ρ.invariants, fun g v hv => by
    rw [(Representation.mem_invariants _ _).mp hv g]
    exact hv⟩

/-- The group acts trivially on the invariants subrepresentation. -/
theorem invariantsSubrepresentation_trivial (ρ : Representation ℂ H V) (g : H) :
    (invariantsSubrepresentation ρ).toRepresentation g = 1 :=
  LinearMap.ext fun v => Subtype.ext ((Representation.mem_invariants _ _).mp v.2 g)

/-- **Trivial-factor splitting (Maschke).** `V = V^H ⊕ W` for a subrepresentation `W`
without nonzero invariants. -/
theorem exists_isCompl_invariants [Fintype H] (ρ : Representation ℂ H V) :
    ∃ W : Subrepresentation ρ, IsCompl (invariantsSubrepresentation ρ) W ∧
      W.toRepresentation.invariants = ⊥ := by
  have : ComplementedLattice (Subrepresentation ρ) :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
      inferInstance
  obtain ⟨W, hc⟩ := exists_isCompl (invariantsSubrepresentation ρ)
  refine ⟨W, hc, eq_bot_iff.mpr fun w hw => ?_⟩
  have hinv : (w : V) ∈ ρ.invariants := (Representation.mem_invariants _ _).mpr fun g =>
    congrArg Subtype.val ((Representation.mem_invariants _ _).mp hw g)
  have h0 := (Submodule.disjoint_def.mp (Subrepresentation.isCompl_toSubmodule hc).disjoint) _
    hinv w.2
  exact (Submodule.mem_bot ℂ).mpr (Subtype.ext h0)

/-- A nontrivial irreducible representation has no nonzero invariants. -/
theorem invariants_eq_bot_of_isIrreducible {ρ : Representation ℂ H V} (hirr : ρ.IsIrreducible)
    (hnt : ∃ g, ρ g ≠ 1) : ρ.invariants = ⊥ := by
  let W : Subrepresentation ρ := ⟨ρ.invariants, fun g v hv => by
    rw [(Representation.mem_invariants _ _).mp hv g]
    exact hv⟩
  rcases hirr.eq_bot_or_eq_top W with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · obtain ⟨g, hg⟩ := hnt
    refine absurd (LinearMap.ext fun v => ?_) hg
    have hv : v ∈ W := h ▸ trivial
    exact (Representation.mem_invariants _ _).mp hv g

/-- A nontrivial irreducible representation has no nonzero invariants. -/
theorem finrank_invariants_eq_zero_of_isIrreducible {ρ : Representation ℂ H V}
    (hirr : ρ.IsIrreducible) (hnt : ∃ g, ρ g ≠ 1) : Module.finrank ℂ ρ.invariants = 0 := by
  rw [invariants_eq_bot_of_isIrreducible hirr hnt, finrank_bot]

end Decomposition

section GaloisDecomposition

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **Euler factors of direct sums.** The Euler factor of `ρ = W ⊕ W'` is the product of
the Euler factors of the two complementary subrepresentations. -/
theorem eulerFactor_of_isCompl [IsGalois K L] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) {W W' : Subrepresentation ρ} (hc : IsCompl W W')
    (v : HeightOneSpectrum (𝓞 K)) (z : ℂ) :
    eulerFactor ρ v z = eulerFactor W.toRepresentation v z *
      eulerFactor W'.toRepresentation v z := by
  obtain ⟨Q, hQ, hQv⟩ := exists_prime_over (L := L) v
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt hQ hQv
  rw [eulerFactor_eq_det ρ hQ hQv hσ, eulerFactor_eq_det _ hQ hQv hσ,
    eulerFactor_eq_det _ hQ hQv hσ]
  let I := Q.inertia (L ≃ₐ[K] L)
  let e : (inertiaInvariants W.toRepresentation Q × inertiaInvariants W'.toRepresentation Q)
      ≃ₗ[ℂ] inertiaInvariants ρ Q :=
    invariantsProdEquiv (ρ.comp I.subtype) (Subrepresentation.isCompl_toSubmodule hc)
      (W.toRepresentation.comp I.subtype) (W'.toRepresentation.comp I.subtype)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hstab := hσ.smul_eq hQ hQv
  rw [det_one_sub_smul_of_intertwine e
    (f := (frobeniusRestrict W.toRepresentation Q σ hstab).prodMap
      (frobeniusRestrict W'.toRepresentation Q σ hstab)) (fun x => ?_) z]
  · have h1 : (1 - z • ((frobeniusRestrict W.toRepresentation Q σ hstab).prodMap
        (frobeniusRestrict W'.toRepresentation Q σ hstab))) =
        (1 - z • frobeniusRestrict W.toRepresentation Q σ hstab).prodMap
          (1 - z • frobeniusRestrict W'.toRepresentation Q σ hstab) := by
      ext x <;> simp
    rw [h1, LinearMap.det_prodMap]
  · apply Subtype.ext
    change ρ σ (((x.1 : W.toSubmodule) : V) + ((x.2 : W'.toSubmodule) : V)) =
      ((frobeniusRestrict W.toRepresentation Q σ hstab x.1 : W.toSubmodule) : V) +
        ((frobeniusRestrict W'.toRepresentation Q σ hstab x.2 : W'.toSubmodule) : V)
    rw [map_add]
    rfl

/-- The Euler factor of a trivial representation is `(1 - z) ^ dim V`. -/
theorem eulerFactor_of_trivial [IsGalois K L] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V} (hρ : ∀ g, ρ g = 1) (v : HeightOneSpectrum (𝓞 K))
    (z : ℂ) : eulerFactor ρ v z = (1 - z) ^ Module.finrank ℂ V := by
  obtain ⟨Q, hQ, hQv⟩ := exists_prime_over (L := L) v
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt hQ hQv
  have htop : inertiaInvariants ρ Q = ⊤ :=
    eq_top_iff.mpr fun x _ => mem_inertiaInvariants.mpr fun τ _ => by simp [hρ τ]
  rw [eulerFactor_eq_det ρ hQ hQv hσ, ← det_one_sub_smul_of_intertwine
    (LinearEquiv.ofTop _ htop) (g := ρ σ) (fun _ => rfl) z, hρ σ,
    show (1 : Module.End ℂ V) - z • 1 = (1 - z) • 1 by rw [sub_smul, one_smul],
    LinearMap.det_smul, Module.End.one_eq_id, LinearMap.det_id, mul_one]

/-- **Euler factors split off the trivial part.** `ρ = V^G ⊕ ρ_nt` with `ρ_nt` free of
invariants, and `P_v(z) = (1 - z) ^ dim V^G · P_v^{nt}(z)`: the Artin L-function is
`ζ_K(s) ^ dim V^G · L(s, ρ_nt)`. -/
theorem eulerFactor_split_invariants [IsGalois K L] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ W : Subrepresentation ρ, W.toRepresentation.invariants = ⊥ ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) (z : ℂ), eulerFactor ρ v z =
        (1 - z) ^ Module.finrank ℂ ρ.invariants * eulerFactor W.toRepresentation v z := by
  obtain ⟨W, hc, hW⟩ := exists_isCompl_invariants ρ
  refine ⟨W, hW, fun v z => ?_⟩
  rw [eulerFactor_of_isCompl ρ hc, eulerFactor_of_trivial
    (invariantsSubrepresentation_trivial ρ)]
  rfl

end GaloisDecomposition

/-! ### Ramification: the different ideal and unramified Frobenius elements -/

section Ramification

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

attribute [local instance] FractionRing.liftAlgebra in
/-- A prime of `𝓞 L` not dividing the different ideal of `𝓞 L / 𝓞 K` has trivial
inertia group (Dedekind's criterion and `#I_P = e(P)`). -/
theorem inertia_eq_bot_of_not_dvd_differentIdeal [IsGalois K L] (P : Ideal (𝓞 L)) [P.IsPrime]
    (h : ¬ P ∣ differentIdeal (𝓞 K) (𝓞 L)) : P.inertia (L ≃ₐ[K] L) = ⊥ := by
  have : Algebra.IsUnramifiedAt (𝓞 K) P := not_dvd_differentIdeal_iff.mp h
  have he : P.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) (P.under (𝓞 K)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 K)) P (L ≃ₐ[K] L), he] at hc
  exact Subgroup.eq_bot_of_card_eq _ hc

attribute [local instance] FractionRing.liftAlgebra in
/-- Only finitely many places of `K` have a prime above them with nontrivial inertia. -/
theorem finite_setOf_ramified [IsGalois K L] :
    {v : HeightOneSpectrum (𝓞 K) | ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧
      Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧ Q.inertia (L ≃ₐ[K] L) ≠ ⊥}.Finite := by
  have hD : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hD' : (differentIdeal (𝓞 K) (𝓞 L)).comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
    fun h => hD (Ideal.eq_bot_of_under_eq_bot h)
  refine (Ideal.finite_factors hD').subset ?_
  rintro v ⟨Q, hQ, hQv, hI⟩
  have hdvd : Q ∣ differentIdeal (𝓞 K) (𝓞 L) :=
    by_contra fun h => hI (inertia_eq_bot_of_not_dvd_differentIdeal Q h)
  change v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le] at hdvd ⊢
  rw [← hQv]
  exact Ideal.comap_mono hdvd

variable (K L) in
open Classical in
/-- The Frobenius elements at the primes above `v` with trivial inertia. For an
unramified place this is exactly the Frobenius conjugacy class. -/
def unramifiedFrobenii (v : HeightOneSpectrum (𝓞 K)) : Finset (L ≃ₐ[K] L) :=
  Finset.univ.filter fun σ => ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧
    Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧ Q.inertia (L ≃ₐ[K] L) = ⊥ ∧
      IsFrobeniusAt v σ Q

/-- Membership in `unramifiedFrobenii`. -/
theorem mem_unramifiedFrobenii {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L} :
    σ ∈ unramifiedFrobenii K L v ↔ ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧
      Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧ Q.inertia (L ≃ₐ[K] L) = ⊥ ∧
        IsFrobeniusAt v σ Q := by
  classical
  simp [unramifiedFrobenii]

/-- Conjugates of unramified Frobenius elements are unramified Frobenius elements. -/
theorem conj_mem_unramifiedFrobenii {v : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ unramifiedFrobenii K L v) (g : L ≃ₐ[K] L) :
    g * σ * g⁻¹ ∈ unramifiedFrobenii K L v := by
  obtain ⟨Q, hQ, hQv, hI, hF⟩ := mem_unramifiedFrobenii.mp hσ
  refine mem_unramifiedFrobenii.mpr ⟨g • Q, smul_isPrime g hQ, (smul_comap_eq g Q).trans hQv,
    ?_, hF.conj g⟩
  rw [Ideal.inertia_smul, hI, Subgroup.map_bot]

/-- The set of unramified Frobenius elements is stable under conjugation. -/
theorem conj_mem_unramifiedFrobenii_iff {v : HeightOneSpectrum (𝓞 K)} {σ g : L ≃ₐ[K] L} :
    g * σ * g⁻¹ ∈ unramifiedFrobenii K L v ↔ σ ∈ unramifiedFrobenii K L v := by
  refine ⟨fun h => ?_, fun h => conj_mem_unramifiedFrobenii h g⟩
  simpa [mul_assoc] using conj_mem_unramifiedFrobenii h g⁻¹

/-- Any two unramified Frobenius elements over `v` are conjugate. -/
theorem isConj_of_mem_unramifiedFrobenii [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ unramifiedFrobenii K L v) (hτ : τ ∈ unramifiedFrobenii K L v) :
    IsConj σ τ := by
  obtain ⟨Q, hQ, hQv, -, hFσ⟩ := mem_unramifiedFrobenii.mp hσ
  obtain ⟨Q', hQ', hQ'v, hI', hFτ⟩ := mem_unramifiedFrobenii.mp hτ
  obtain ⟨g, rfl⟩ : ∃ g : L ≃ₐ[K] L, Q' = g • Q :=
    Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q Q'
      (hQv.trans hQ'v.symm)
  have hmem := hFτ.mul_inv_mem_inertia (hFσ.conj g)
  rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact isConj_iff.mpr ⟨g, hmem.symm⟩

/-- The unramified Frobenius elements over `v` form a single conjugacy class: the
conjugacy class of any one of them. -/
theorem mem_unramifiedFrobenii_iff_isConj [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    {σ τ : L ≃ₐ[K] L} (hσ : σ ∈ unramifiedFrobenii K L v) :
    τ ∈ unramifiedFrobenii K L v ↔ IsConj σ τ := by
  refine ⟨isConj_of_mem_unramifiedFrobenii hσ, fun h => ?_⟩
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact conj_mem_unramifiedFrobenii hσ g

/-- At a place with an unramified prime above it, unramified Frobenius elements exist. -/
theorem unramifiedFrobenii_nonempty [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime) (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (hI : Q.inertia (L ≃ₐ[K] L) = ⊥) : (unramifiedFrobenii K L v).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt hQ hQv
  exact ⟨σ, mem_unramifiedFrobenii.mpr ⟨Q, hQ, hQv, hI, hσ⟩⟩

/-- If no unramified Frobenius exists over `v`, then every prime above `v` is ramified. -/
theorem inertia_ne_bot_of_unramifiedFrobenii_eq_empty [IsGalois K L]
    {v : HeightOneSpectrum (𝓞 K)} (h : unramifiedFrobenii K L v = ∅) {Q : Ideal (𝓞 L)}
    (hQ : Q.IsPrime) (hQv : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    Q.inertia (L ≃ₐ[K] L) ≠ ⊥ := fun hI => by
  simpa [h] using unramifiedFrobenii_nonempty hQ hQv hI

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- At an unramified Frobenius element `σ`, every Euler factor is `det (1 - z • ρ σ)`. -/
theorem IsEulerFactor.eq_det_of_mem_unramifiedFrobenii [IsGalois K L]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V} {v : HeightOneSpectrum (𝓞 K)} {P : ℂ → ℂ}
    (h : IsEulerFactor ρ v P) {σ : L ≃ₐ[K] L} (hσ : σ ∈ unramifiedFrobenii K L v) (z : ℂ) :
    P z = LinearMap.det (1 - z • ρ σ) := by
  obtain ⟨Q, hQ, hQv, hI, hF⟩ := mem_unramifiedFrobenii.mp hσ
  exact h.eq_det_of_inertia_eq_bot hQ hQv hI hF z

end Ramification

/-! ### Arithmetic Frobenius class weights of a Galois number field `L/ℚ` -/

section FrobeniusWeight

/-- The finite place of `ℚ` attached to a rational prime. -/
def ratPlace (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm p

/-- Every finite place of `ℚ` is `ratPlace` of its rational prime. -/
theorem ratPlace_symm (v : HeightOneSpectrum (𝓞 ℚ)) :
    ratPlace (Rat.HeightOneSpectrum.primesEquiv v) = v :=
  Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v

/-- The absolute norm of the place of `ℚ` attached to `p` is `p`. -/
theorem absNorm_ratPlace (p : Nat.Primes) : Ideal.absNorm (ratPlace p).asIdeal = p := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hI : (ratPlace p).asIdeal = (Ideal.span {(p : ℤ)}).map (e.symm : ℤ →+* 𝓞 ℚ) := rfl
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hI,
    ← Nat.card_congr (Ideal.quotientEquiv _ _ e.symm rfl).toEquiv,
    Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

/-- The absolute norm of a finite place of `ℚ` is its rational prime. -/
theorem absNorm_eq_primesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  conv_lhs => rw [← ratPlace_symm v]
  exact absNorm_ratPlace _

variable (L : Type) [Field L] [NumberField L]

open Classical in
/-- **Arithmetic Frobenius class weights.** At a rational prime `p` the weight is the
uniform probability on the unramified Frobenius elements over `p` (the Frobenius
conjugacy class when `p` is unramified in `L`), and zero at ramified primes and at
non-primes. The group argument comes first, matching the host convention `sh c p`. -/
def frobeniusWeight : (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun c p =>
  if hp : p.Prime then
    if c ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩) then
      ((unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)).card : ℝ)⁻¹
    else 0
  else 0

variable {L}

/-- The weight of an unramified Frobenius element at `p`. -/
theorem frobeniusWeight_of_mem {p : ℕ} (hp : p.Prime) {c : L ≃ₐ[ℚ] L}
    (hc : c ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)) :
    frobeniusWeight L c p = ((unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)).card : ℝ)⁻¹ := by
  classical
  simp [frobeniusWeight, hp, hc]

/-- Elements that are not unramified Frobenius elements at `p` have weight zero. -/
theorem frobeniusWeight_of_not_mem {p : ℕ} (hp : p.Prime) {c : L ≃ₐ[ℚ] L}
    (hc : c ∉ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)) : frobeniusWeight L c p = 0 := by
  classical
  simp [frobeniusWeight, hp, hc]

/-- The weights vanish away from the primes. -/
theorem frobeniusWeight_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (c : L ≃ₐ[ℚ] L) :
    frobeniusWeight L c p = 0 := by
  classical
  simp [frobeniusWeight, hp]

/-- **Nonnegativity** of the Frobenius weights. -/
theorem frobeniusWeight_nonneg (c : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ frobeniusWeight L c p := by
  by_cases hp : p.Prime
  · by_cases hc : c ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)
    · rw [frobeniusWeight_of_mem hp hc]
      positivity
    · rw [frobeniusWeight_of_not_mem hp hc]
  · rw [frobeniusWeight_of_not_prime hp]

/-- A nonzero weight is carried by an unramified Frobenius element at a prime. -/
theorem frobeniusWeight_ne_zero {c : L ≃ₐ[ℚ] L} {p : ℕ} (h : frobeniusWeight L c p ≠ 0) :
    ∃ hp : p.Prime, c ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩) := by
  by_cases hp : p.Prime
  · by_contra hc
    exact h (frobeniusWeight_of_not_mem hp fun hc' => hc ⟨hp, hc'⟩)
  · exact absurd (frobeniusWeight_of_not_prime hp c) h

/-- **Centrality** of the Frobenius weights. -/
theorem frobeniusWeight_conj (g c : L ≃ₐ[ℚ] L) (p : ℕ) :
    frobeniusWeight L (g * c * g⁻¹) p = frobeniusWeight L c p := by
  by_cases hp : p.Prime
  · by_cases hc : c ∈ unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)
    · rw [frobeniusWeight_of_mem hp hc,
        frobeniusWeight_of_mem hp (conj_mem_unramifiedFrobenii_iff.mpr hc)]
    · rw [frobeniusWeight_of_not_mem hp hc,
        frobeniusWeight_of_not_mem hp (fun h => hc (conj_mem_unramifiedFrobenii_iff.mp h))]
  · rw [frobeniusWeight_of_not_prime hp, frobeniusWeight_of_not_prime hp]

/-- The total mass of the weights at a prime `p`. -/
theorem sum_frobeniusWeight_of_prime {p : ℕ} (hp : p.Prime) :
    ∑ c, frobeniusWeight L c p = ((unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)).card : ℝ) *
      ((unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)).card : ℝ)⁻¹ := by
  rw [← Finset.sum_subset (Finset.subset_univ (unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)))
    (fun c _ hc => frobeniusWeight_of_not_mem hp hc),
    Finset.sum_congr rfl (fun c hc => frobeniusWeight_of_mem hp hc), Finset.sum_const,
    nsmul_eq_mul]

/-- **Mass at most one** at every `p`. -/
theorem sum_frobeniusWeight_le_one (p : ℕ) : ∑ c, frobeniusWeight L c p ≤ 1 := by
  by_cases hp : p.Prime
  · rw [sum_frobeniusWeight_of_prime hp]
    rcases eq_or_ne ((unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)).card : ℝ) 0 with h | h
    · simp [h]
    · rw [mul_inv_cancel₀ h]
  · simp [frobeniusWeight_of_not_prime hp]

/-- **Mass one** at every prime with an unramified prime of `𝓞 L` above it. -/
theorem sum_frobeniusWeight_eq_one {p : ℕ} (hp : p.Prime)
    (hne : (unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩)).Nonempty) :
    ∑ c, frobeniusWeight L c p = 1 := by
  rw [sum_frobeniusWeight_of_prime hp, mul_inv_cancel₀]
  exact_mod_cast hne.card_pos.ne'

/-- The Frobenius weights have total mass one at every unramified prime: only the
finitely many primes below the different ideal of `𝓞 L` are defective. -/
theorem finite_setOf_sum_frobeniusWeight_ne_one [IsGalois ℚ L] :
    {p : ℕ | p.Prime ∧ ∑ c, frobeniusWeight L c p ≠ 1}.Finite := by
  refine ((finite_setOf_ramified (K := ℚ) (L := L)).image
    fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)).subset ?_
  rintro p ⟨hp, hsum⟩
  have hempty : unramifiedFrobenii ℚ L (ratPlace ⟨p, hp⟩) = ∅ := by
    by_contra hne
    exact hsum (sum_frobeniusWeight_eq_one hp (Finset.ne_empty_iff_nonempty.mp hne))
  obtain ⟨Q, hQ, hQv⟩ := exists_prime_over (L := L) (ratPlace ⟨p, hp⟩)
  refine ⟨ratPlace ⟨p, hp⟩, ⟨Q, hQ, hQv,
    inertia_ne_bot_of_unramifiedFrobenii_eq_empty hempty hQ hQv⟩, ?_⟩
  exact congrArg Subtype.val
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))

/-- An explicit cutoff beyond which every prime has Frobenius mass exactly one. -/
theorem exists_cutoff_sum_frobeniusWeight_eq_one [IsGalois ℚ L] :
    ∃ K₀ : ℕ, ∀ p : ℕ, p.Prime → K₀ < p → ∑ c, frobeniusWeight L c p = 1 := by
  obtain ⟨K₀, hK₀⟩ := (finite_setOf_sum_frobeniusWeight_ne_one (L := L)).bddAbove
  exact ⟨K₀, fun p hp hlt => by_contra fun h => absurd (hK₀ ⟨hp, h⟩) (not_le.mpr hlt)⟩

end FrobeniusWeight

/-! ### The regularized Euler product and its reduction to irreducible representations -/

section Regularized

/-- All zeros of `f` in the open right half-plane lie on the critical line. -/
def ZerosOnCriticalLine (f : ℂ → ℂ) : Prop := ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

/-- Products of functions with zeros on the critical line have zeros on the critical line. -/
theorem ZerosOnCriticalLine.mul {f g : ℂ → ℂ} (hf : ZerosOnCriticalLine f)
    (hg : ZerosOnCriticalLine g) : ZerosOnCriticalLine fun s => f s * g s := fun s hs h0 => by
  rcases mul_eq_zero.mp h0 with h | h
  exacts [hf s hs h, hg s hs h]

/-- The constant `1` has no zeros. -/
theorem zerosOnCriticalLine_one : ZerosOnCriticalLine fun _ => 1 :=
  fun _ _ h => absurd h one_ne_zero

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The regularized Euler-product conclusion of the target statements for one
representation, with an extra predicate `Z` on the entire function: `Z = ZerosOnCriticalLine`
gives the GRH statement, `Z = fun _ => True` the holomorphy statement. -/
def RegularizedProduct (Z : (ℂ → ℂ) → Prop) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Z f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)

omit [NumberField L] in
/-- Weakening the predicate on the entire function. -/
theorem RegularizedProduct.mono {Z Z' : (ℂ → ℂ) → Prop} (hZ : ∀ f, Z f → Z' f) {V : Type}
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    (h : RegularizedProduct Z ρ) : RegularizedProduct Z' ρ := fun P hP => by
  obtain ⟨f, hf, hZf, hp⟩ := h P hP
  exact ⟨f, hf, hZ f hZf, hp⟩

/-- By uniqueness of Euler factors it suffices to treat the canonical Euler factors. -/
theorem regularizedProduct_iff [IsGalois K L] {Z : (ℂ → ℂ) → Prop} {V : Type} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V} :
    RegularizedProduct Z ρ ↔ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Z f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants) := by
  refine ⟨fun h => h _ (isEulerFactor_eulerFactor ρ), fun h P hP => ?_⟩
  obtain rfl : P = eulerFactor ρ := funext fun v => isEulerFactor_iff.mp (hP v)
  exact h

variable (K) in
/-- The trivial-character input over `K`: an entire `F` with
`∏_v (1 - N v^{-s})⁻¹ = F s / (s - 1)` on `Re s > 1` (the pole-removed Dedekind zeta
function of `K`), with the predicate `Z`. Over `ℚ` it is proved below from Mathlib's
Riemann zeta function (`trivialCharacterInput_rat`). -/
def TrivialCharacterInput (Z : (ℂ → ℂ) → Prop) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Z F ∧ ∀ s : ℂ, 1 < s.re →
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (F s / (s - 1))

/-- A predicate closed under products and containing `1` is closed under powers. -/
theorem pow_of_mul_closed {Z : (ℂ → ℂ) → Prop}
    (hmul : ∀ f g, Z f → Z g → Z fun s => f s * g s) (hone : Z fun _ => 1) {F : ℂ → ℂ}
    (hF : Z F) (n : ℕ) : Z fun s => F s ^ n := by
  induction n with
  | zero => simpa using hone
  | succ n ih => simpa [pow_succ] using hmul _ _ ih hF

/-- Trivial representations: the regularized product is `F ^ dim V`. -/
theorem regularizedProduct_of_trivial [IsGalois K L] {Z : (ℂ → ℂ) → Prop}
    (hmul : ∀ f g, Z f → Z g → Z fun s => f s * g s) (hone : Z fun _ => 1)
    (hT : TrivialCharacterInput K Z) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V} (hρ : ∀ g, ρ g = 1) :
    RegularizedProduct Z ρ := by
  obtain ⟨F, hF, hZF, hprod⟩ := hT
  rw [regularizedProduct_iff]
  refine ⟨fun s => F s ^ Module.finrank ℂ V, hF.pow _, pow_of_mul_closed hmul hone hZF _,
    fun s hs => ?_⟩
  rw [invariants_eq_top_of_trivial hρ, finrank_top]
  have h := (hprod s hs).pow (Module.finrank ℂ V)
  simp_rw [inv_pow, div_pow] at h
  simp_rw [eulerFactor_of_trivial hρ]
  exact h

/-- Direct sums: regularized products multiply. -/
theorem regularizedProduct_of_isCompl [IsGalois K L] {Z : (ℂ → ℂ) → Prop}
    (hmul : ∀ f g, Z f → Z g → Z fun s => f s * g s) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V) {W W' : Subrepresentation ρ}
    (hc : IsCompl W W') (h₁ : RegularizedProduct Z W.toRepresentation)
    (h₂ : RegularizedProduct Z W'.toRepresentation) : RegularizedProduct Z ρ := by
  rw [regularizedProduct_iff] at h₁ h₂ ⊢
  obtain ⟨f₁, hf₁, hZ₁, hp₁⟩ := h₁
  obtain ⟨f₂, hf₂, hZ₂, hp₂⟩ := h₂
  refine ⟨fun s => f₁ s * f₂ s, hf₁.mul hf₂, hmul _ _ hZ₁ hZ₂, fun s hs => ?_⟩
  have h := (hp₁ s hs).mul (hp₂ s hs)
  rw [finrank_invariants_of_isCompl ρ hc, pow_add, ← div_mul_div_comm]
  simp_rw [eulerFactor_of_isCompl ρ hc, mul_inv]
  exact h

omit [NumberField K] [NumberField L] in
/-- A representation with a nontrivial action that is not irreducible has a proper nonzero
subrepresentation. -/
theorem exists_proper_subrepresentation {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V} (hnt : ∃ g, ρ g ≠ 1) (hirr : ¬ ρ.IsIrreducible) :
    ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
  have hV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨g, hg⟩ := hnt
    exact hg (LinearMap.ext fun _ => Subsingleton.elim _ _)
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  by_contra h
  push Not at h
  exact hirr ⟨fun W => or_iff_not_imp_left.mpr (h W)⟩

omit [NumberField K] [NumberField L] in
/-- A proper subrepresentation has smaller dimension. -/
theorem finrank_lt_of_ne_top {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (L ≃ₐ[K] L) V} {W : Subrepresentation ρ} (hW : W ≠ ⊤) :
    Module.finrank ℂ W.toSubmodule < Module.finrank ℂ V :=
  Submodule.finrank_lt fun h => hW (Subrepresentation.toSubmodule_injective h)

/-- **Maschke reduction.** If the regularized product statement holds for every
nontrivial irreducible representation of `Gal(L/K)`, and for the trivial character, then
it holds for every finite-dimensional representation: `ρ` splits (Maschke) into
complementary subrepresentations, Euler factors multiply and invariant dimensions add,
and a trivial representation contributes `F ^ dim V`. -/
theorem regularizedProduct_of_irreducible [IsGalois K L] {Z : (ℂ → ℂ) → Prop}
    (hmul : ∀ f g, Z f → Z g → Z fun s => f s * g s) (hone : Z fun _ => 1)
    (hT : TrivialCharacterInput K Z)
    (hirr : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ (L ≃ₐ[K] L) W), σ.IsIrreducible → (∃ g, σ g ≠ 1) →
        RegularizedProduct Z σ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) : RegularizedProduct Z ρ := by
  suffices h : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V), Module.finrank ℂ V = n → RegularizedProduct Z ρ from
    h _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ ρ hn
    by_cases htr : ∀ g, ρ g = 1
    · exact regularizedProduct_of_trivial hmul hone hT htr
    push Not at htr
    by_cases hirrρ : ρ.IsIrreducible
    · exact hirr V ρ hirrρ htr
    obtain ⟨W, hW₀, hW₁⟩ := exists_proper_subrepresentation htr hirrρ
    have : ComplementedLattice (Subrepresentation ρ) :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
        inferInstance
    obtain ⟨W', hc⟩ := exists_isCompl W
    have hW'₁ : W' ≠ ⊤ := fun h => hW₀ (by rw [← hc.inf_eq_bot, h, inf_top_eq])
    exact regularizedProduct_of_isCompl hmul ρ hc
      (ih _ (hn ▸ finrank_lt_of_ne_top hW₁) _ W.toRepresentation rfl)
      (ih _ (hn ▸ finrank_lt_of_ne_top hW'₁) _ W'.toRepresentation rfl)

end Regularized

/-! ### The trivial character over `ℚ`: the Riemann zeta function -/

section RiemannZeta

open Filter Topology

/-- `(s - 1) ζ(s)`, extended by its residue `1` at `s = 1`. -/
def zetaRegularized : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

/-- `zetaRegularized s = (s - 1) ζ(s)` away from `s = 1`. -/
theorem zetaRegularized_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaRegularized s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

/-- `zetaRegularized` is differentiable away from `s = 1`. -/
theorem differentiableAt_zetaRegularized_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaRegularized s := by
  have he : (fun t => (t - 1) * riemannZeta t) =ᶠ[𝓝 s] zetaRegularized := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact (zetaRegularized_of_ne_one ht).symm
  exact ((differentiableAt_id.sub_const 1).mul
    (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq he.symm

/-- `(s - 1) ζ(s)` is entire (removable singularity at `s = 1`). -/
theorem differentiable_zetaRegularized : Differentiable ℂ zetaRegularized := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact differentiableAt_zetaRegularized_of_ne_one hs
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    ?_).differentiableAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact differentiableAt_zetaRegularized_of_ne_one ht
  · simpa only [zetaRegularized, continuousAt_update_same] using riemannZeta_residue_one

/-- Under the Riemann hypothesis the zeros of `(s - 1) ζ(s)` in `Re s > 0` lie on the
critical line. -/
theorem zerosOnCriticalLine_zetaRegularized (RH : RiemannHypothesis) :
    ZerosOnCriticalLine zetaRegularized := by
  intro s hs h0
  rcases ne_or_eq s 1 with hs1 | rfl
  · rw [zetaRegularized_of_ne_one hs1] at h0
    have hζ : riemannZeta s = 0 :=
      (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hs1)
    refine RH s hζ ?_ hs1
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.natCast_re,
        Complex.one_re, Complex.add_im, Complex.natCast_im, Complex.one_im]
      norm_num
      positivity
    linarith
  · simp [zetaRegularized] at h0

/-- Euler's product for `ζ`, indexed by the finite places of `ℚ`. -/
theorem hasProd_riemannZeta_places {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (riemannZeta s) := by
  rw [← Rat.HeightOneSpectrum.primesEquiv.symm.hasProd_iff]
  convert riemannZeta_eulerProduct_hasProd hs using 2 with p
  simp only [Function.comp_apply]
  rw [show Rat.HeightOneSpectrum.primesEquiv.symm p = ratPlace p from rfl, absNorm_ratPlace]

/-- The trivial-character input over `ℚ`, from Mathlib's `riemannZeta`. -/
theorem trivialCharacterInput_rat {Z : (ℂ → ℂ) → Prop} (hZ : Z zetaRegularized) :
    TrivialCharacterInput ℚ Z := by
  refine ⟨zetaRegularized, differentiable_zetaRegularized, hZ, fun s hs => ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [zetaRegularized_of_ne_one hs1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)]
  exact hasProd_riemannZeta_places hs

/-- Over `ℚ`, the regularized product statement for all representations follows from
the nontrivial irreducible case (the trivial character is `ζ`). -/
theorem regularizedProduct_rat {Z : (ℂ → ℂ) → Prop}
    (hmul : ∀ f g, Z f → Z g → Z fun s => f s * g s) (hone : Z fun _ => 1)
    (hZ : Z zetaRegularized) {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hirr : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ (L ≃ₐ[ℚ] L) W), σ.IsIrreducible → (∃ g, σ g ≠ 1) →
        RegularizedProduct Z σ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) : RegularizedProduct Z ρ :=
  regularizedProduct_of_irreducible hmul hone (trivialCharacterInput_rat hZ) hirr V ρ

end RiemannZeta

/-! ### Frobenius reciprocity for invariants, inflation, and isomorphic representations -/

section Reciprocity

open Representation

variable {G H : Type*} [Group G] [Group H] {A : Type*} [AddCommGroup A] [Module ℂ A]

theorem coind_apply_coe (φ : G →* H) (ρ : Representation ℂ G A) (h : H) (f : coindV φ ρ)
    (x : H) : ((coind φ ρ h f : coindV φ ρ) : H → A) x = (f : H → A) (x * h) := rfl

/-- `H`-invariant elements of the coinduced representation are constant functions. -/
theorem coind_invariant_apply (φ : G →* H) (ρ : Representation ℂ G A) {f : coindV φ ρ}
    (hf : f ∈ (coind φ ρ).invariants) (h : H) : (f : H → A) h = (f : H → A) 1 := by
  have := congrArg (fun F : coindV φ ρ => (F : H → A) 1) ((mem_invariants _ _).mp hf h)
  simpa [coind_apply_coe] using this

/-- **Frobenius reciprocity for invariants**: `(Coind_G^H ρ)^H ≃ ρ^G`, by evaluation at `1`.
(For a subgroup of finite index, coinduction is induction.) -/
def coindInvariantsEquiv (φ : G →* H) (ρ : Representation ℂ G A) :
    (coind φ ρ).invariants ≃ₗ[ℂ] ρ.invariants where
  toFun f := ⟨((f : coindV φ ρ) : H → A) 1, (mem_invariants _ _).mpr fun g => by
      have h1 := (f : coindV φ ρ).2 g 1
      rw [mul_one, coind_invariant_apply φ ρ f.2] at h1
      exact h1.symm⟩
  invFun v := ⟨⟨fun _ => (v : A), fun g _ => ((mem_invariants _ _).mp v.2 g).symm⟩,
    (mem_invariants _ _).mpr fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (Subtype.ext (funext fun h => (coind_invariant_apply φ ρ f.2 h).symm))
  right_inv _ := rfl

/-- Frobenius reciprocity for invariant dimensions: `dim (Coind ρ)^H = dim ρ^G`. -/
theorem finrank_coind_invariants (φ : G →* H) (ρ : Representation ℂ G A) :
    Module.finrank ℂ (coind φ ρ).invariants = Module.finrank ℂ ρ.invariants :=
  (coindInvariantsEquiv φ ρ).finrank_eq

/-- Inflation along a surjection does not change the invariants. -/
theorem invariants_comp_of_surjective {G' : Type*} [Group G'] (ρ : Representation ℂ G A)
    (π : G' →* G) (hπ : Function.Surjective π) :
    Representation.invariants (ρ.comp π) = ρ.invariants := by
  ext v
  simp only [mem_invariants]
  exact ⟨fun h g => by obtain ⟨g', rfl⟩ := hπ g; exact h g', fun h g' => h (π g')⟩

/-- Coinduction along the identity is isomorphic to `ρ` (evaluation at `1`). -/
def coindIdEquiv (σ : Representation ℂ G A) : coindV (MonoidHom.id G) σ ≃ₗ[ℂ] A where
  toFun f := (f : G → A) 1
  invFun v := ⟨fun h => σ h v, fun g h => by simp [map_mul, mul_apply_eq_comp]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun h => by
    have := f.2 h 1
    simp only [MonoidHom.id_apply, mul_one] at this
    exact this.symm)
  right_inv v := by simp

theorem coindIdEquiv_apply (σ : Representation ℂ G A) (g : G) (f : coindV (MonoidHom.id G) σ) :
    coindIdEquiv σ (coind (MonoidHom.id G) σ g f) = σ g (coindIdEquiv σ f) := by
  have := f.2 g 1
  simp only [MonoidHom.id_apply, mul_one] at this
  change (f : G → A) (1 * g) = _
  rw [one_mul, this]
  rfl

variable {A' : Type*} [AddCommGroup A'] [Module ℂ A']

/-- An intertwining linear equivalence maps invariants onto invariants. -/
theorem invariants_map_of_equiv {σ : Representation ℂ G A} {σ' : Representation ℂ G A'}
    (e : A ≃ₗ[ℂ] A') (he : ∀ g x, e (σ g x) = σ' g (e x)) :
    σ.invariants.map (e : A →ₗ[ℂ] A') = σ'.invariants := by
  ext y
  simp only [Submodule.mem_map, mem_invariants, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨x, hx, hxy⟩ g => by rw [← hxy, ← he, hx], fun hy => ⟨e.symm y, fun g => ?_, by simp⟩⟩
  apply e.injective
  rw [he, LinearEquiv.apply_symm_apply, hy]

/-- Isomorphic representations have invariants of the same dimension. -/
theorem finrank_invariants_of_equiv {σ : Representation ℂ G A} {σ' : Representation ℂ G A'}
    (e : A ≃ₗ[ℂ] A') (he : ∀ g x, e (σ g x) = σ' g (e x)) :
    Module.finrank ℂ σ.invariants = Module.finrank ℂ σ'.invariants :=
  (LinearEquiv.ofSubmodules e _ _ (invariants_map_of_equiv e he)).finrank_eq

end Reciprocity

section EulerCongr

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- **Euler factors of isomorphic representations agree.** -/
theorem eulerFactor_of_equiv [IsGalois K L] {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    {ρ' : Representation ℂ (L ≃ₐ[K] L) V'} (e : V ≃ₗ[ℂ] V') (he : ∀ g x, e (ρ g x) = ρ' g (e x))
    (v : HeightOneSpectrum (𝓞 K)) : eulerFactor ρ v = eulerFactor ρ' v := by
  funext z
  obtain ⟨Q, hQ, hQv⟩ := exists_prime_over (L := L) v
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt hQ hQv
  rw [eulerFactor_eq_det ρ hQ hQv hσ, eulerFactor_eq_det ρ' hQ hQv hσ]
  let eI : inertiaInvariants ρ Q ≃ₗ[ℂ] inertiaInvariants ρ' Q :=
    LinearEquiv.ofSubmodules e _ _ (invariants_map_of_equiv (σ := ρ.comp (Q.inertia _).subtype)
      (σ' := ρ'.comp (Q.inertia _).subtype) e fun g x => he g x)
  exact (det_one_sub_smul_of_intertwine eI (f := frobeniusRestrict ρ Q σ (hσ.smul_eq hQ hQv))
    (g := frobeniusRestrict ρ' Q σ (hσ.smul_eq hQ hQv)) (fun x => Subtype.ext (he σ x).symm) z).symm

end EulerCongr

/-! ### Reduction of an arbitrary base field to `ℚ` -/

section Induction

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A rational model of `ρ`: a representation of `Gal(M/ℚ)`, for a Galois number field
`M`, with the same dimension of invariants and the same Euler product on `Re s > 1`.
Classically, with `M` the Galois closure of `L/ℚ`, the model is
`Ind_{Gal(M/K)}^{Gal(M/ℚ)} Inf ρ`; `finrank_invariants` is Frobenius reciprocity and
`eulerProduct` is the inductivity of Artin L-functions (the local identity
`∏_{v ∣ p} P_v(N v^{-s}) = P'_p(p^{-s})`). -/
structure RationalArtinModel [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) where
  M : Type
  [field : Field M]
  [numberField : NumberField M]
  [isGalois : IsGalois ℚ M]
  W : Type
  [addCommGroup : AddCommGroup W]
  [module : Module ℂ W]
  [finiteDimensional : FiniteDimensional ℂ W]
  rep : Representation ℂ (M ≃ₐ[ℚ] M) W
  finrank_invariants : Module.finrank ℂ rep.invariants = Module.finrank ℂ ρ.invariants
  eulerProduct : ∀ s : ℂ, 1 < s.re → ∀ a : ℂ,
    HasProd (fun p : HeightOneSpectrum (𝓞 ℚ) =>
      (eulerFactor rep p ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))⁻¹) a →
    HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) a

attribute [instance] RationalArtinModel.field RationalArtinModel.numberField
  RationalArtinModel.isGalois RationalArtinModel.addCommGroup RationalArtinModel.module
  RationalArtinModel.finiteDimensional

/-- The regularized product statement transfers from a rational model. -/
theorem RationalArtinModel.regularizedProduct [IsGalois K L] {V : Type} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V} (R : RationalArtinModel ρ)
    {Z : (ℂ → ℂ) → Prop} (h : RegularizedProduct Z R.rep) : RegularizedProduct Z ρ := by
  rw [regularizedProduct_iff] at h ⊢
  obtain ⟨f, hf, hZ, hp⟩ := h
  exact ⟨f, hf, hZ, fun s hs => R.eulerProduct s hs _ (R.finrank_invariants ▸ hp s hs)⟩

/-- Over `ℚ` every representation is its own rational model (so the hypothesis below is
consistent with, and literally true for, the base field `ℚ`). -/
def RationalArtinModel.self {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (M ≃ₐ[ℚ] M) V) :
    RationalArtinModel ρ where
  M := M
  W := V
  rep := ρ
  finrank_invariants := rfl
  eulerProduct _ _ _ h := h

/-- The classical shape of a rational model: `M/ℚ` Galois, a group `D` (classically
`Gal(M/K)`) with a homomorphism `ι : D → Gal(M/ℚ)` (classically the inclusion) and a
surjection `π : D → Gal(L/K)` (classically restriction), and the representation
`Coind_D^{Gal(M/ℚ)} (ρ ∘ π)`. The invariant dimension is *proved* (Frobenius reciprocity and
inflation, `InducedRationalModel.finrank_invariants`); the only remaining field is the
Euler product identity (inductivity and inflation invariance of Artin L-functions). -/
structure InducedRationalModel [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) where
  M : Type
  [field : Field M]
  [numberField : NumberField M]
  [isGalois : IsGalois ℚ M]
  D : Type
  [group : Group D]
  ι : D →* (M ≃ₐ[ℚ] M)
  π : D →* (L ≃ₐ[K] L)
  π_surjective : Function.Surjective π
  eulerProduct : ∀ s : ℂ, 1 < s.re → ∀ a : ℂ,
    HasProd (fun p : HeightOneSpectrum (𝓞 ℚ) =>
      (eulerFactor (Representation.coind ι (ρ.comp π)) p
        ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))⁻¹) a →
    HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      (eulerFactor ρ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) a

attribute [instance] InducedRationalModel.field InducedRationalModel.numberField
  InducedRationalModel.isGalois InducedRationalModel.group

/-- The invariant dimension of the induced model (Frobenius reciprocity and inflation). -/
theorem InducedRationalModel.finrank_invariants [IsGalois K L] {V : Type} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V} (R : InducedRationalModel ρ) :
    Module.finrank ℂ (Representation.coind R.ι (ρ.comp R.π)).invariants =
      Module.finrank ℂ ρ.invariants := by
  rw [finrank_coind_invariants, invariants_comp_of_surjective ρ R.π R.π_surjective]

/-- An induced model is a rational model. -/
def InducedRationalModel.toRationalArtinModel [IsGalois K L] {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    (R : InducedRationalModel ρ) : RationalArtinModel ρ where
  M := R.M
  W := Representation.coindV R.ι (ρ.comp R.π)
  rep := Representation.coind R.ι (ρ.comp R.π)
  finrank_invariants := R.finrank_invariants
  eulerProduct := R.eulerProduct

/-- Over `ℚ` the induced model along the identity exists: its Euler factors are those of
`ρ` because `Coind_{id} ρ ≅ ρ` (`eulerFactor_of_equiv`). -/
def InducedRationalModel.self {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (M ≃ₐ[ℚ] M) V) :
    InducedRationalModel ρ where
  M := M
  D := M ≃ₐ[ℚ] M
  ι := MonoidHom.id _
  π := MonoidHom.id _
  π_surjective := Function.surjective_id
  eulerProduct _ _ _ h := by
    have hE : ∀ p, eulerFactor (Representation.coind (MonoidHom.id (M ≃ₐ[ℚ] M))
        (ρ.comp (MonoidHom.id _))) p = eulerFactor ρ p := fun p =>
      eulerFactor_of_equiv (ρ' := ρ) (coindIdEquiv (ρ.comp (MonoidHom.id _)))
        (fun g f => coindIdEquiv_apply _ g f) p
    simpa only [hE] using h

end Induction

/-- **Explicit classical hypothesis: inductivity of Artin L-functions.** Every
representation of every finite Galois group `Gal(L/K)` of number fields has a rational
model (`RationalArtinModel`): a representation of `Gal(M/ℚ)` with the same invariant
dimension and the same Euler product on `Re s > 1`. It contains no analytic
continuation, no zero location and no holomorphy statement. -/
def ArtinInductionToRat : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nonempty (RationalArtinModel ρ)

/-- The concrete form of the inductivity hypothesis: every representation has an induced
rational model (only its Euler product identity is assumed; see `InducedRationalModel`). -/
def ArtinInductionToRatInduced : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nonempty (InducedRationalModel ρ)

/-- The concrete inductivity hypothesis implies the abstract one. -/
theorem artinInductionToRat_of_induced (h : ArtinInductionToRatInduced) : ArtinInductionToRat :=
  fun K L _ _ _ _ _ _ V _ _ _ ρ => (h K L V ρ).map InducedRationalModel.toRationalArtinModel

/-- The nontrivial irreducible case over `ℚ`, with predicate `Z`. -/
def RationalIrreducibleRegularized (Z : (ℂ → ℂ) → Prop) : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (W : Type) [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ (M ≃ₐ[ℚ] M) W),
    σ.IsIrreducible → (∃ g, σ g ≠ 1) → RegularizedProduct Z σ

/-- `RegularizedArtinGRH` from: inductivity of Artin L-functions, the Riemann
hypothesis (for the trivial character `ζ`), and the nontrivial irreducible case over `ℚ`. -/
theorem regularizedArtinGRH_of_rational (red : ArtinInductionToRat) (RH : RiemannHypothesis)
    (hirr : RationalIrreducibleRegularized ZerosOnCriticalLine) : RegularizedArtinGRH := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨R⟩ := red K L V ρ
  exact R.regularizedProduct (regularizedProduct_rat (fun _ _ => ZerosOnCriticalLine.mul)
    zerosOnCriticalLine_one (zerosOnCriticalLine_zetaRegularized RH) (hirr R.M) R.W R.rep) P hP

/-- `RegularizedArtinHolomorphy` from inductivity and the nontrivial irreducible case over
`ℚ` (no zero-location input: `(s - 1) ζ(s)` is entire by Mathlib). The existence half of
`RegularizedHolomorphy` is `exists_isEulerFactor`. -/
theorem regularizedArtinHolomorphy_of_rational (red : ArtinInductionToRat)
    (hirr : RationalIrreducibleRegularized fun _ => True) : RegularizedArtinHolomorphy := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨exists_isEulerFactor ρ, fun P hP => ?_⟩
  obtain ⟨R⟩ := red K L V ρ
  obtain ⟨f, hf, -, hp⟩ := R.regularizedProduct (regularizedProduct_rat (Z := fun _ => True)
    (fun _ _ _ _ => trivial) trivial trivial (hirr R.M) R.W R.rep) P hP
  exact ⟨f, hf, hp⟩

end Shtukas.Stage3g
