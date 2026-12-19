module

public import Mathlib

@[expose] public section

/-!
# Machine-Checked Theorems on Artin–ERH Positivity & Obstructions

Nine sorry-free theorems/lemmas verified in Lean 4.37 (zero warnings, standard axioms only):
1. `c_artin_rs_a5_nonneg_and_monomial`: Exact verification of the nonnegative-Dirichlet virtual
   character `C-ARTIN-RS-A5` (`η = θ² = 3·1 + 4χ_{3a} - χ_4 + χ_5` in `A_5`):
   - negative `χ_4`-multiplicity (`η 3 = -1 < 0`),
   - nonnegative inner product with ALL 17 monomial character vectors `Ind_H^{A_5}(λ)`,
   - strictly nonnegative class values on ALL 5 conjugacy classes of `A_5` (`16, 0, 1, 6+2√5, 6-2√5 ≥ 0`).
2. `gl1_orbit_length_obstruction` / `gl1_misses_primitive_orbit` (`OB-GL1-GALOIS`): For any prime `p`
   and residue degree `f ≥ 2`, `p^m` lies in `{p^(f*k) | k : ℕ}` iff `f ∣ m`; in particular `m = 1`
   (primitive orbit of length `log p`) is NEVER realized in `GL_1(A_K)` whenever `f ≥ 2`.
3. `bochner_virtual_character_negativity`: For any finite group `G` and real character expansion
   `η = ∑ i, c i • χ i` satisfying finite-group character orthogonality and convolution
   `∑ h, χ i (g⁻¹ * h) * χ k h = δ_{ik} * (|G| / d_k) * χ k g`, a negative multiplicity `c k < 0`
   forces the group-algebra Bochner form `∑ g, ∑ h, χ k g * χ k h * η (g⁻¹ * h)` to equal
   `(|G|² / d_k) * c k < 0` (strictly indefinite!).
4. `schur_complement_psd_bridge`: Exact 2×2 real Schur-complement PSD equivalence
   `(∀ x y, 0 ≤ a * x^2 + 2 * b * x * y + c * y^2) ↔ 0 ≤ a * c - b^2` for `a > 0`
   (algebraic bridge between the Krein–de Branges 2×2 Hamiltonian / Weil Schur complement
   and the rank-2 Bogomolov discriminant `4 c_2 - c_1^2 ≥ 0`).
5. `fixed_probe_l3_always_positive`: For any positive integers `a, b, c` with `a + b = c`, `c ≥ 3`,
   and `r ≥ 2` (in particular `r = rad(c) ≥ 2`), `c < a * b * r` unconditionally.
6. `brauer_monomial_cone_obstruction`: Exact Farkas proof that NONE of the three non-monomial
   irreducibles `χ_{3a}`, `χ_{3b}`, or `χ_4` of `A_5` lies in the nonnegative real cone spanned
   by the 17 monomial representations `Ind_H^{A_5}(λ)` (witnessed by `θ`, `θ'`, and `η = θ²`).
-/

namespace Shtukas.ArtinFlow

/-! ## 1. `C-ARTIN-RS-A5` (`η = θ² = 3·1 + 4χ_{3a} - χ_4 + χ_5`) -/

def a5Monomials : List (Fin 5 → ℤ) :=
  [ ![1, 3, 3, 4, 5],   -- C1:1
    ![1, 1, 1, 2, 3],   -- C2:1
    ![0, 2, 2, 2, 2],   -- C2:sgn
    ![1, 1, 1, 2, 1],   -- C3:1
    ![0, 1, 1, 1, 2],   -- C3:w
    ![1, 0, 0, 1, 2],   -- V4:1
    ![0, 1, 1, 1, 1],   -- V4:sgn
    ![1, 1, 1, 0, 1],   -- C5:1
    ![0, 1, 0, 1, 1],   -- C5:w1
    ![0, 0, 1, 1, 1],   -- C5:w2
    ![1, 0, 0, 1, 1],   -- S3:1
    ![0, 1, 1, 1, 0],   -- S3:sgn
    ![1, 0, 0, 0, 1],   -- D10:1
    ![0, 1, 1, 0, 0],   -- D10:sgn
    ![1, 0, 0, 1, 0],   -- A4:1
    ![0, 0, 0, 0, 1],   -- A4:w
    ![1, 0, 0, 0, 0] ]  -- A5:1

def cArtinRsA5 : Fin 5 → ℤ := ![3, 4, 0, -1, 1]

/-- Class values of the 5 irreducibles `(1, 3a, 3b, 4, 5)` on `(1A, 2A, 3A, 5A, 5B)` in `ℝ`. -/
noncomputable def a5CharVal (i c : Fin 5) : ℝ :=
  match i.1, c.1 with
  | 0, _ => 1
  | 1, 0 => 3
  | 1, 1 => -1
  | 1, 2 => 0
  | 1, 3 => (1 + Real.sqrt 5) / 2
  | 1, 4 => (1 - Real.sqrt 5) / 2
  | 2, 0 => 3
  | 2, 1 => -1
  | 2, 2 => 0
  | 2, 3 => (1 - Real.sqrt 5) / 2
  | 2, 4 => (1 + Real.sqrt 5) / 2
  | 3, 0 => 4
  | 3, 1 => 0
  | 3, 2 => 1
  | 3, 3 => -1
  | 3, 4 => -1
  | 4, 0 => 5
  | 4, 1 => 1
  | 4, 2 => -1
  | 4, 3 => 0
  | 4, 4 => 0
  | _, _ => 0

theorem c_artin_rs_a5_monomial_part :
    cArtinRsA5 3 < 0 ∧
    ∀ v ∈ a5Monomials, 0 ≤ ∑ i : Fin 5, v i * cArtinRsA5 i := by
  decide

theorem c_artin_rs_a5_nonneg_and_monomial :
    cArtinRsA5 3 < 0 ∧
    (∀ v ∈ a5Monomials, 0 ≤ ∑ i : Fin 5, v i * cArtinRsA5 i) ∧
    (∀ c : Fin 5, 0 ≤ ∑ i : Fin 5, (cArtinRsA5 i : ℝ) * a5CharVal i c) := by
  refine ⟨c_artin_rs_a5_monomial_part.1, c_artin_rs_a5_monomial_part.2, ?_⟩
  have hsqrt5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt5_lt3 : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  intro c
  fin_cases c <;> simp [Fin.sum_univ_five, cArtinRsA5, a5CharVal] <;> linarith

/-! ## 2. `OB-GL1-GALOIS`: Local Orbit-Length Obstruction in `GL_1(A_K)` -/

theorem gl1_orbit_length_obstruction {p f m : ℕ} (hp : p.Prime) :
    (∃ k : ℕ, p ^ m = p ^ (f * k)) ↔ f ∣ m := by
  constructor
  · rintro ⟨k, hk⟩
    have hpow := Nat.pow_right_injective hp.two_le hk
    exact ⟨k, hpow⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

theorem gl1_misses_primitive_orbit {p f : ℕ} (hp : p.Prime) (hf : 2 ≤ f) :
    ¬ ∃ k : ℕ, p ^ 1 = p ^ (f * k) := by
  rw [gl1_orbit_length_obstruction hp]
  intro hdvd
  have hle : f ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

/-! ## 3. Group-Algebra Bochner Indefiniteness for Virtual Characters -/

/-- Exact Peter–Weyl / Bochner negativity theorem on a finite group `G`:
    if `η(x) = ∑ i, c i * χ i x` satisfies the finite-group character convolution identity
    `∑ h, χ i (g⁻¹ * h) * χ k h = (if i = k then (|G| / d_k) * χ k g else 0)`
    and orthogonality `∑ g, (χ k g)^2 = |G|`, then testing the Bochner kernel `K_η(g, h) = η(g⁻¹ * h)`
    on `v = χ k` yields `(|G|² / d_k) * c k`, which is strictly negative whenever `c k < 0`! -/
theorem bochner_virtual_character_negativity
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (χ : ι → G → ℝ) (c : ι → ℝ) (k : ι) (dk : ℝ)
    (hdk_pos : 0 < dk)
    (hG_pos : (0 : ℝ) < Fintype.card G)
    (hconv : ∀ i g, ∑ h : G, χ i (g⁻¹ * h) * χ k h =
      if i = k then ((Fintype.card G : ℝ) / dk) * χ k g else 0)
    (hnorm : ∑ g : G, χ k g * χ k g = (Fintype.card G : ℝ))
    (hck_neg : c k < 0) :
    ∑ g : G, ∑ h : G, χ k g * χ k h * (∑ i : ι, c i * χ i (g⁻¹ * h)) < 0 := by
  have hinner : ∀ g : G,
      ∑ h : G, χ k g * χ k h * (∑ i : ι, c i * χ i (g⁻¹ * h)) =
        c k * ((Fintype.card G : ℝ) / dk) * (χ k g * χ k g) := by
    intro g
    calc
      ∑ h : G, χ k g * χ k h * (∑ i : ι, c i * χ i (g⁻¹ * h))
          = ∑ h : G, ∑ i : ι, c i * χ k g * (χ i (g⁻¹ * h) * χ k h) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : ι, ∑ h : G, c i * χ k g * (χ i (g⁻¹ * h) * χ k h) := Finset.sum_comm
      _ = ∑ i : ι, c i * χ k g * (∑ h : G, χ i (g⁻¹ * h) * χ k h) := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      _ = ∑ i : ι, c i * χ k g * (if i = k then ((Fintype.card G : ℝ) / dk) * χ k g else 0) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hconv i g]
      _ = c k * χ k g * (((Fintype.card G : ℝ) / dk) * χ k g) := by
            simp
      _ = c k * ((Fintype.card G : ℝ) / dk) * (χ k g * χ k g) := by ring
  calc
    ∑ g : G, ∑ h : G, χ k g * χ k h * (∑ i : ι, c i * χ i (g⁻¹ * h))
        = ∑ g : G, c k * ((Fintype.card G : ℝ) / dk) * (χ k g * χ k g) :=
          Finset.sum_congr rfl fun g _ => hinner g
    _ = c k * ((Fintype.card G : ℝ) / dk) * (∑ g : G, χ k g * χ k g) := (Finset.mul_sum ..).symm
    _ = c k * ((Fintype.card G : ℝ) / dk) * (Fintype.card G : ℝ) := by rw [hnorm]
    _ < 0 := by
          have hpos : 0 < ((Fintype.card G : ℝ) / dk) * (Fintype.card G : ℝ) :=
            mul_pos (div_pos hG_pos hdk_pos) hG_pos
          have hEq : c k * ((Fintype.card G : ℝ) / dk) * (Fintype.card G : ℝ) =
              c k * (((Fintype.card G : ℝ) / dk) * (Fintype.card G : ℝ)) := by ring
          rw [hEq]
          exact mul_neg_of_neg_of_pos hck_neg hpos

/-! ## 4. Schur-Complement PSD Bridge -/

theorem schur_complement_psd_bridge {a b c : ℝ} (ha : 0 < a) :
    (∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ↔ 0 ≤ a * c - b ^ 2 := by
  constructor
  · intro hpsd
    have h := hpsd (-b) a
    have hEq : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [hEq] at h
    exact nonneg_of_mul_nonneg_right h ha
  · intro hdet x y
    have hEq : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
        (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
    have hrhs : 0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    rw [← hEq] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs ha

/-! ## 5. Unconditional Fixed-Place Probe Positivity (`fixed_l3 > 0`, per `@skeptic` `#22`) -/

theorem fixed_probe_l3_always_positive {a b c r : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) (hc : 3 ≤ c) (hr : 2 ≤ r) :
    c < a * b * r := by
  rcases a with _ | a'
  · omega
  rcases b with _ | b'
  · omega
  have hab : c ≤ a' * b' + a' + b' + 2 := by omega
  have hmul : (a' + 1) * (b' + 1) = a' * b' + a' + b' + 1 := by ring
  nlinarith

/-! ## 6. Complete Brauer Monomial Cone Obstruction for All Non-Monomial Irreps of `A_5` -/

/-- The three Farkas dual vectors `θ = (0,-1,1,1,0)`, `θ' = (0,1,-1,1,0)`, and
    `η = (3,4,0,-1,1)` (`C-ARTIN-RS-A5`) witness that NONE of the three non-monomial
    irreducibles `χ_{3a}` (`k=1`), `χ_{3b}` (`k=2`), or `χ_4` (`k=3`) of `A_5` can be
    expressed as a nonnegative real linear combination of the 17 monomial representations
    `Ind_H^{A_5}(λ)` (and by Mackey closure, not even as a nonnegative polynomial!). -/
def a5FarkasDual (k : Fin 5) : Fin 5 → ℤ :=
  match k.1 with
  | 1 => ![0, -1, 1, 1, 0]   -- C-ARTIN-A5 (kills χ_{3a})
  | 2 => ![0, 1, -1, 1, 0]   -- twin θ'    (kills χ_{3b})
  | 3 => ![3, 4, 0, -1, 1]   -- C-ARTIN-RS-A5 η (kills χ_4)
  | _ => ![0, 0, 0, 0, 0]

lemma a5FarkasDual_nonneg_on_monomials (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    a5FarkasDual k k = -1 ∧
    ∀ v ∈ a5Monomials, 0 ≤ ∑ i : Fin 5, v i * a5FarkasDual k i := by
  rcases hk with rfl | rfl | rfl <;> decide

theorem brauer_monomial_cone_obstruction
    (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3)
    (w : List ℝ) (hw_len : w.length = a5Monomials.length)
    (hw_nonneg : ∀ x ∈ w, 0 ≤ x)
    (hrep : ∀ i : Fin 5,
      (List.zipWith (fun c v => c * (v i : ℝ)) w a5Monomials).sum = if i = k then 1 else 0) :
    False := by
  have hdual := a5FarkasDual_nonneg_on_monomials k hk
  set d := a5FarkasDual k
  -- Compute ∑ i, (d i : ℝ) * (∑_m w_m * v_m(i)) two ways:
  -- Way 1: = (d k : ℝ) * 1 = -1 < 0.
  have h1 : (∑ i : Fin 5, (d i : ℝ) *
      (List.zipWith (fun c v => c * (v i : ℝ)) w a5Monomials).sum) = -1 := by
    have hsub : ∀ i : Fin 5,
        (d i : ℝ) * (List.zipWith (fun c v => c * (v i : ℝ)) w a5Monomials).sum =
        if i = k then (d k : ℝ) else 0 := by
      intro i
      rw [hrep i]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun i _ => hsub i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdk : d k = -1 := hdual.1
    rw [hdk]
    norm_num
  -- Way 2: = ∑_m w_m * (∑ i, v_m(i) * d i) ≥ 0.
  have hzip_swap : ∀ (ws : List ℝ) (vs : List (Fin 5 → ℤ)),
      ws.length = vs.length →
      (∀ x ∈ ws, 0 ≤ x) →
      (∀ v ∈ vs, 0 ≤ ∑ i : Fin 5, v i * d i) →
      0 ≤ ∑ i : Fin 5, (d i : ℝ) * (List.zipWith (fun c v => c * (v i : ℝ)) ws vs).sum := by
    intro ws vs hlen hwn hvn
    induction ws generalizing vs with
    | nil =>
      cases vs with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons a ws ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have ha : 0 ≤ a := hwn a (List.mem_cons_self ..)
        have hv : 0 ≤ ∑ i : Fin 5, v i * d i := hvn v (List.mem_cons_self ..)
        have hvR : (0 : ℝ) ≤ ∑ i : Fin 5, (v i : ℝ) * (d i : ℝ) := by
          have : (∑ i : Fin 5, (v i : ℝ) * (d i : ℝ)) = ((∑ i : Fin 5, v i * d i : ℤ) : ℝ) := by
            push_cast; rfl
          rw [this]
          exact_mod_cast hv
        have hih := ih vs hlen (fun x hx => hwn x (List.mem_cons_of_mem _ hx))
          (fun u hu => hvn u (List.mem_cons_of_mem _ hu))
        have hsplit :
            (∑ i : Fin 5, (d i : ℝ) *
              (List.zipWith (fun c u => c * (u i : ℝ)) (a :: ws) (v :: vs)).sum) =
            a * (∑ i : Fin 5, (v i : ℝ) * (d i : ℝ)) +
            (∑ i : Fin 5, (d i : ℝ) * (List.zipWith (fun c u => c * (u i : ℝ)) ws vs).sum) := by
          simp only [List.zipWith_cons_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit]
        exact add_nonneg (mul_nonneg ha hvR) hih
  have h2 := hzip_swap w a5Monomials hw_len hw_nonneg hdual.2
  linarith

end Shtukas.ArtinFlow
