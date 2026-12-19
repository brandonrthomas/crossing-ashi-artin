module

public import Shtukas.Tier1Correlation

@[expose] public section

/-!
# The fixed finite contacts are a quadratic form

The finite contacts `finiteE E u` of `Tier1Concrete` are a sum over prime numbers `p`,
over the prime ideals `Q` above `p`, and over Frobenius powers, of correlations of the
components of `u`. This file shows that they are the diagonal of a bilinear form on
the admissible profiles (`contactForm`, `contactForm_self`); no hypothesis on the
field is needed.

The pairing `finitePairing E u v` is obtained from `finiteE E u` by putting `v` in the
second slot of every correlation. Three finiteness facts make it bilinear.

* A correlation of two admissible profiles vanishes for delays beyond their windows,
  so the sum over Frobenius powers `(j + 1) log p` is finite (`summable_frob`).
* Only finitely many prime ideals contain a given prime number
  (`finite_primes_above`).
* For all but finitely many `p` the summand at `p` vanishes
  (`finite_support_primePairing`). For large `p` the Frobenius delays lie beyond the
  windows. The term with the lower ramification number vanishes unless the automorphism
  `σ` acts trivially modulo `Q`; for `σ ≠ 1` choose an algebraic integer `z` moved by
  `σ`, then `Q` contains `σ z - z` and hence the absolute norm `N` of the ideal it
  generates, so `p` divides `N` (`finite_ramified`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Shtukas.Tier1.Concrete

open NumberField MeasureTheory Set Finset Filter Stage3i Classical
open Shtukas.Tier1.Correlation

section FrobeniusSum

/-- The sum of a function over the Frobenius delays `(j + 1) log p` selected by `c`. -/
def frobSum (p : ℕ) (c : ℕ → Prop) (f : ℝ → ℝ) : ℝ :=
  ∑' j : ℕ, if c j then f (((j : ℝ) + 1) * Real.log p) else 0

/-- For a function vanishing beyond `B` the Frobenius sum is finite. -/
theorem summable_frob {p : ℕ} (hp : 1 < p) (c : ℕ → Prop) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x, B < x → f x = 0) :
    Summable fun j : ℕ => if c j then f (((j : ℝ) + 1) * Real.log p) else 0 := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  refine summable_of_hasFiniteSupport <|
    (Set.finite_Iic ⌊B / Real.log p⌋₊).subset fun j hj => ?_
  have hne : f (((j : ℝ) + 1) * Real.log p) ≠ 0 := fun h0 =>
    hj (by simp only [h0, ite_self])
  have hle : ((j : ℝ) + 1) * Real.log p ≤ B := not_lt.mp fun h => hne (hf _ h)
  have hj' : (j : ℝ) ≤ B / Real.log p := by
    rw [le_div_iff₀ hl]
    nlinarith
  exact Nat.le_floor hj'

theorem frobSum_add {p : ℕ} (hp : 1 < p) (c : ℕ → Prop) {f f' : ℝ → ℝ} {B B' : ℝ}
    (hf : ∀ x, B < x → f x = 0) (hf' : ∀ x, B' < x → f' x = 0) :
    frobSum p c (f + f') = frobSum p c f + frobSum p c f' := by
  unfold frobSum
  rw [← (summable_frob hp c hf).tsum_add (summable_frob hp c hf')]
  refine tsum_congr fun j => ?_
  split_ifs
  · rfl
  · rw [add_zero]

theorem frobSum_smul (p : ℕ) (c : ℕ → Prop) (a : ℝ) (f : ℝ → ℝ) :
    frobSum p c (a • f) = a * frobSum p c f := by
  unfold frobSum
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  split_ifs
  · rfl
  · rw [mul_zero]

/-- The Frobenius sum vanishes when `log p` lies beyond the support of the function. -/
theorem frobSum_eq_zero {p : ℕ} (c : ℕ → Prop) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x, B < x → f x = 0) (hB : B < Real.log p) : frobSum p c f = 0 := by
  have h0 : ∀ j : ℕ, (if c j then f (((j : ℝ) + 1) * Real.log p) else 0) = 0 := fun j => by
    have h1 : Real.log p ≤ ((j : ℝ) + 1) * Real.log p := by
      nlinarith [Real.log_natCast_nonneg p, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    rw [hf _ (hB.trans_le h1), ite_self]
  unfold frobSum
  simp only [h0, tsum_zero]

end FrobeniusSum

variable (E : Type) [Field E] [NumberField E]

section Primes

/-- A nonidentity automorphism moves some algebraic integer. -/
theorem exists_smul_ne {σ : G E} (hσ : σ ≠ 1) : ∃ z : 𝓞 E, σ • z ≠ z := by
  by_contra hne
  have h : ∀ z : 𝓞 E, σ • z = z := fun z => by_contra fun hz => hne ⟨z, hz⟩
  refine hσ (AlgEquiv.ext fun x => ?_)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have ha : σ (a : E) = a := congrArg (fun z : 𝓞 E => (z : E)) (h a)
  have hb : σ (b : E) = b := congrArg (fun z : 𝓞 E => (z : E)) (h b)
  rw [map_div₀, ha, hb, AlgEquiv.one_apply]

variable {E}

/-- A proper ideal containing a prime number `p` and a natural number `N` forces `p ∣ N`. -/
theorem prime_dvd_of_mem {Q : Ideal (𝓞 E)} (hQ : Q ≠ ⊤) {p N : ℕ} (hp : p.Prime)
    (hpQ : (p : 𝓞 E) ∈ Q) (hN : (N : 𝓞 E) ∈ Q) : p ∣ N := by
  by_contra h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  refine hQ ((Ideal.eq_top_iff_one Q).mpr ?_)
  have h1 : (a : 𝓞 E) * (p : 𝓞 E) + (b : 𝓞 E) * (N : 𝓞 E) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E) hab
  rw [← h1]
  exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hN)

/-- If the lower ramification number of `σ` at `Q` is nonzero then `σ` acts trivially
modulo `Q`. -/
theorem smul_sub_mem_of_lowerNumber_ne_zero {Q : Ideal (𝓞 E)} {σ : G E}
    (h : lowerNumber E Q σ ≠ 0) (z : 𝓞 E) : σ • z - z ∈ Q := by
  by_contra hz
  refine h ?_
  have h0 : ∀ n : ℕ, (if ∀ z : 𝓞 E, σ • z - z ∈ Q ^ (n + 1) then (1 : ℝ) else 0) = 0 :=
    fun n => ite_eq_right fun hn => hz (Ideal.pow_le_self n.succ_ne_zero (hn z))
  unfold lowerNumber
  simp only [h0, tsum_zero, ite_self]

theorem lowerNumber_one (Q : Ideal (𝓞 E)) : lowerNumber E Q 1 = 0 := by
  unfold lowerNumber
  rw [ite_eq_left rfl]

variable (E)

/-- For each automorphism, only finitely many prime numbers lie in a proper ideal at
which its lower ramification number is nonzero. -/
theorem finite_ramified (σ : G E) :
    {p : ℕ | p.Prime ∧ ∃ Q : Ideal (𝓞 E), Q ≠ ⊤ ∧ (p : 𝓞 E) ∈ Q ∧
      lowerNumber E Q σ ≠ 0}.Finite := by
  by_cases hσ : σ = 1
  · subst hσ
    refine Set.finite_empty.subset ?_
    rintro p ⟨-, Q, -, -, hl⟩
    exact hl (lowerNumber_one Q)
  · obtain ⟨z, hz⟩ := exists_smul_ne E hσ
    have hN0 : Ideal.absNorm (Ideal.span {σ • z - z}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact sub_ne_zero.mpr hz
    refine (Set.finite_Iic (Ideal.absNorm (Ideal.span {σ • z - z}))).subset ?_
    rintro p ⟨hp, Q, hQ, hpQ, hl⟩
    have hw : σ • z - z ∈ Q := smul_sub_mem_of_lowerNumber_ne_zero hl z
    have hNQ : (Ideal.absNorm (Ideal.span {σ • z - z}) : 𝓞 E) ∈ Q :=
      (Ideal.span_singleton_le_iff_mem Q).mpr hw (Ideal.absNorm_mem _)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (prime_dvd_of_mem hQ hp hpQ hNQ)

/-- Only finitely many prime ideals contain a given nonzero natural number. -/
theorem finite_primes_above {p : ℕ} (hp : p ≠ 0) :
    Finite {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q} := by
  have hp0 : (p : 𝓞 E) ≠ 0 := by exact_mod_cast hp
  have hI : Ideal.span {(p : 𝓞 E)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hp0
  have hfin := (Ideal.finite_factors hI).to_subtype
  have hbot : ∀ Q : {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q}, Q.1 ≠ ⊥ := fun Q h => by
    have hmem := Q.2.2
    rw [h, Ideal.mem_bot] at hmem
    exact hp0 hmem
  let f : {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q} →
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ Ideal.span {(p : 𝓞 E)}} :=
    fun Q => ⟨⟨Q.1, Q.2.1, hbot Q⟩,
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q.1).mpr Q.2.2)⟩
  refine Finite.of_injective f fun Q Q' h => Subtype.ext ?_
  exact congrArg (fun v => v.1.asIdeal) h

end Primes

/-- The local term of the contact pairing at a prime ideal `Q` above `p`, for one
automorphism `σ` and one component `g`: the ramification term at delay zero and the sum
over Frobenius powers. -/
def placeTerm (u v : Profile E) (p : ℕ) (Q : Ideal (𝓞 E)) (σ g : G E) : ℝ :=
  lowerNumber E Q σ / 2 * pair (u.1 g) (v.1 (σ * g)) 0 +
    frobSum p (fun j => ∀ z : 𝓞 E, σ • z - z ^ (p ^ (j + 1)) ∈ Q)
      (pair (u.1 g) (v.1 (σ * g)))

/-- The contact pairing at a prime ideal `Q` and a prime number `p`: the local term of
the finite contacts with the second profile in the second slot of each correlation. -/
def placePairing (u v : Profile E) (p : ℕ) (Q : Ideal (𝓞 E)) : ℝ :=
  Real.log p / (Nat.card ↥(Q.inertia (G E)) : ℝ) *
    ∑ σ : G E, ∑ g : G E, placeTerm E u v p Q σ g

theorem placePairing_self (u : Profile E) (p : ℕ) (Q : Ideal (𝓞 E)) :
    placePairing E u u p Q = placeContact E u p Q := rfl

/-- The contact pairing at a prime number: the average over the prime ideals above it. -/
def primePairing (u v : Profile E) (p : ℕ) : ℝ :=
  (∑' Q : {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q}, placePairing E u v p Q.val) /
    Nat.card {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q}

/-- The contact pairing of two profiles. -/
def finitePairing (u v : Profile E) : ℝ :=
  ∑' p : ℕ, if p.Prime then primePairing E u v p else 0

/-- On the diagonal the contact pairing is the fixed finite contact form. -/
theorem finitePairing_self (u : Profile E) : finitePairing E u u = finiteE E u := rfl

section Place

variable {E}
variable {p : ℕ} (u u' v v' : Profile E) (a : ℝ) (Q : Ideal (𝓞 E))

theorem placeTerm_add_left (hp : 1 < p) (σ g : G E) :
    placeTerm E (u + u') v p Q σ g = placeTerm E u v p Q σ g + placeTerm E u' v p Q σ g := by
  obtain ⟨M, lo, hi, hU⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hU'⟩ := exists_window u'.2
  obtain ⟨M'', lo'', hi'', hV⟩ := exists_window v.2
  have hadd : pair ((u + u').1 g) (v.1 (σ * g)) =
      pair (u.1 g) (v.1 (σ * g)) + pair (u'.1 g) (v.1 (σ * g)) :=
    funext fun x => (hU g).pair_add_left (hU' g) (hV (σ * g)) x
  unfold placeTerm
  rw [hadd, frobSum_add hp _ (fun x hx => (hU g).pair_eq_zero (hV (σ * g)) hx)
    (fun x hx => (hU' g).pair_eq_zero (hV (σ * g)) hx), Pi.add_apply]
  ring

theorem placeTerm_add_right (hp : 1 < p) (σ g : G E) :
    placeTerm E u (v + v') p Q σ g = placeTerm E u v p Q σ g + placeTerm E u v' p Q σ g := by
  obtain ⟨M, lo, hi, hU⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hV⟩ := exists_window v.2
  obtain ⟨M'', lo'', hi'', hV'⟩ := exists_window v'.2
  have hadd : pair (u.1 g) ((v + v').1 (σ * g)) =
      pair (u.1 g) (v.1 (σ * g)) + pair (u.1 g) (v'.1 (σ * g)) :=
    funext fun x => (hU g).pair_add_right (hV (σ * g)) (hV' (σ * g)) x
  unfold placeTerm
  rw [hadd, frobSum_add hp _ (fun x hx => (hU g).pair_eq_zero (hV (σ * g)) hx)
    (fun x hx => (hU g).pair_eq_zero (hV' (σ * g)) hx), Pi.add_apply]
  ring

theorem placeTerm_smul_left (σ g : G E) :
    placeTerm E (a • u) v p Q σ g = a * placeTerm E u v p Q σ g := by
  have hsmul : pair ((a • u).1 g) (v.1 (σ * g)) = a • pair (u.1 g) (v.1 (σ * g)) :=
    funext fun x => pair_smul_left a (u.1 g) (v.1 (σ * g)) x
  unfold placeTerm
  rw [hsmul, frobSum_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem placeTerm_smul_right (σ g : G E) :
    placeTerm E u (a • v) p Q σ g = a * placeTerm E u v p Q σ g := by
  have hsmul : pair (u.1 g) ((a • v).1 (σ * g)) = a • pair (u.1 g) (v.1 (σ * g)) :=
    funext fun x => pair_smul_right a (u.1 g) (v.1 (σ * g)) x
  unfold placeTerm
  rw [hsmul, frobSum_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem placePairing_add_left (hp : 1 < p) :
    placePairing E (u + u') v p Q = placePairing E u v p Q + placePairing E u' v p Q := by
  unfold placePairing
  simp only [placeTerm_add_left u u' v Q hp, Finset.sum_add_distrib]
  ring

theorem placePairing_add_right (hp : 1 < p) :
    placePairing E u (v + v') p Q = placePairing E u v p Q + placePairing E u v' p Q := by
  unfold placePairing
  simp only [placeTerm_add_right u v v' Q hp, Finset.sum_add_distrib]
  ring

theorem placePairing_smul_left :
    placePairing E (a • u) v p Q = a * placePairing E u v p Q := by
  unfold placePairing
  simp only [placeTerm_smul_left u v a Q, ← Finset.mul_sum]
  ring

theorem placePairing_smul_right :
    placePairing E u (a • v) p Q = a * placePairing E u v p Q := by
  unfold placePairing
  simp only [placeTerm_smul_right u v a Q, ← Finset.mul_sum]
  ring

end Place

section Prime

variable {E}
variable {p : ℕ} (u u' v v' : Profile E) (a : ℝ)

theorem primePairing_add_left (hp : p.Prime) :
    primePairing E (u + u') v p = primePairing E u v p + primePairing E u' v p := by
  have := finite_primes_above E hp.ne_zero
  unfold primePairing
  rw [← add_div, ← Summable.tsum_add Summable.of_finite Summable.of_finite]
  congr 1
  exact tsum_congr fun Q => placePairing_add_left u u' v Q.1 hp.one_lt

theorem primePairing_add_right (hp : p.Prime) :
    primePairing E u (v + v') p = primePairing E u v p + primePairing E u v' p := by
  have := finite_primes_above E hp.ne_zero
  unfold primePairing
  rw [← add_div, ← Summable.tsum_add Summable.of_finite Summable.of_finite]
  congr 1
  exact tsum_congr fun Q => placePairing_add_right u v v' Q.1 hp.one_lt

theorem primePairing_smul_left :
    primePairing E (a • u) v p = a * primePairing E u v p := by
  unfold primePairing
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun Q => placePairing_smul_left u v a Q.1

theorem primePairing_smul_right :
    primePairing E u (a • v) p = a * primePairing E u v p := by
  unfold primePairing
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun Q => placePairing_smul_right u v a Q.1

end Prime

/-- For two admissible profiles the contact pairing vanishes at all but finitely many
prime numbers. -/
theorem finite_support_primePairing (u v : Profile E) :
    (Function.support fun p : ℕ => if p.Prime then primePairing E u v p else 0).Finite := by
  obtain ⟨M, lo, hi, hU⟩ := exists_window u.2
  obtain ⟨M', lo', hi', hV⟩ := exists_window v.2
  have hbad : (⋃ σ : G E, {p : ℕ | p.Prime ∧ ∃ Q : Ideal (𝓞 E), Q ≠ ⊤ ∧ (p : 𝓞 E) ∈ Q ∧
      lowerNumber E Q σ ≠ 0}).Finite := Set.finite_iUnion fun σ => finite_ramified E σ
  refine ((Set.finite_Iic ⌊Real.exp (hi' - lo)⌋₊).union hbad).subset fun p hp => ?_
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  obtain ⟨h1, h2⟩ := hnot
  refine hp ?_
  by_cases hpp : p.Prime
  · have hlog : hi' - lo < Real.log p := by
      have h3 : ⌊Real.exp (hi' - lo)⌋₊ < p := not_le.mp h1
      rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hpp.pos)]
      exact (Nat.floor_lt (Real.exp_pos _).le).mp h3
    have hlow : ∀ Q : Ideal (𝓞 E), Q.IsPrime → (p : 𝓞 E) ∈ Q → ∀ σ : G E,
        lowerNumber E Q σ = 0 := by
      intro Q hQ hpQ σ
      by_contra hne
      exact h2 (Set.mem_iUnion.mpr ⟨σ, hpp, Q, hQ.ne_top, hpQ, hne⟩)
    have hz : ∀ Q : {Q : Ideal (𝓞 E) // Q.IsPrime ∧ (p : 𝓞 E) ∈ Q},
        placePairing E u v p Q.val = 0 := by
      intro Q
      have h0 : ∀ σ g : G E, placeTerm E u v p Q.1 σ g = 0 := by
        intro σ g
        unfold placeTerm
        rw [hlow Q.1 Q.2.1 Q.2.2 σ,
          frobSum_eq_zero _ (fun x hx => (hU g).pair_eq_zero (hV (σ * g)) hx) hlog]
        ring
      unfold placePairing
      simp only [h0, Finset.sum_const_zero, mul_zero]
    simp only [ite_eq_left hpp, primePairing, hz, tsum_zero, zero_div]
  · simp only [ite_eq_right hpp]

section Bilinear

variable {E}
variable (u u' v v' : Profile E) (a : ℝ)

theorem finitePairing_add_left :
    finitePairing E (u + u') v = finitePairing E u v + finitePairing E u' v := by
  unfold finitePairing
  rw [← Summable.tsum_add (summable_of_hasFiniteSupport (finite_support_primePairing E u v))
    (summable_of_hasFiniteSupport (finite_support_primePairing E u' v))]
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · exact primePairing_add_left u u' v hp
  · rw [add_zero]

theorem finitePairing_add_right :
    finitePairing E u (v + v') = finitePairing E u v + finitePairing E u v' := by
  unfold finitePairing
  rw [← Summable.tsum_add (summable_of_hasFiniteSupport (finite_support_primePairing E u v))
    (summable_of_hasFiniteSupport (finite_support_primePairing E u v'))]
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · exact primePairing_add_right u v v' hp
  · rw [add_zero]

theorem finitePairing_smul_left : finitePairing E (a • u) v = a * finitePairing E u v := by
  unfold finitePairing
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · exact primePairing_smul_left u v a
  · rw [mul_zero]

theorem finitePairing_smul_right : finitePairing E u (a • v) = a * finitePairing E u v := by
  unfold finitePairing
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · exact primePairing_smul_right u v a
  · rw [mul_zero]

end Bilinear

/-- The fixed finite contacts as a bilinear form on the admissible profiles. -/
def contactForm : Profile E →ₗ[ℝ] Profile E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (finitePairing E) (fun u u' v => finitePairing_add_left u u' v)
    (fun a u v => finitePairing_smul_left u v a) (fun u v v' => finitePairing_add_right u v v')
    (fun a u v => finitePairing_smul_right u v a)

theorem contactForm_apply (u v : Profile E) : contactForm E u v = finitePairing E u v := rfl

/-- **The fixed finite contacts are a quadratic form**: the diagonal of `contactForm`. -/
theorem contactForm_self (u : Profile E) : contactForm E u u = finiteE E u := rfl

/-- A symmetric bilinear form with the fixed finite contacts on its diagonal. -/
theorem exists_contact_form :
    ∃ contact : Profile E →ₗ[ℝ] Profile E →ₗ[ℝ] ℝ,
      (∀ u v, contact u v = contact v u) ∧ ∀ u : Profile E, contact u u = finiteE E u := by
  refine ⟨(1 / 2 : ℝ) • (contactForm E + (contactForm E).flip), fun u v => ?_, fun u => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, add_comm]
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
      contactForm_self, smul_eq_mul]
    ring

end Shtukas.Tier1.Concrete
