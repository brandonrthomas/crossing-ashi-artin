module

public import Shtukas.Stage3fScalarBlockPresentation

@[expose] public section

/-!
# Pivot overlap for scalar slot certificates

Fix packet rows `L i` supported on the first `m` columns. A slot certificate
(`Stage3f.ScalarSlot`) for orders `q` provides, at every level `j`, an echelon basis
of the span of the packet rows of order above `j`, with distinct leading columns.
The output order `Stage3f.blockOrder q lead h` at a column `h` is the sum of the
orders of the adapted rows that lead at `h`.

For two certificates of the same packet rows, with orders `q` and `q'`, we prove

`∑ i, q i * q' i ≤ ∑ h < m, blockOrder q lead h * blockOrder q' lead' h`

(`pivotOverlap`), with equality when the two certificates coincide
(`pivotOverlap_self`). The same argument gives the inequality for certificates at any
finite nonempty family of slots, with products over the slots in place of the products
of two orders (`pivotOverlap_multi`).

The proof is by levels. For a subspace `U` of the row space, call a column `h` a
*last column* of `U` if some vector of `U` has its last nonzero coordinate at `h`.
The coordinates at the last columns separate the vectors of `U`, so `U` has at
least `dim U` last columns (`finrank_le_card_of_last_mem`). A last column of the
level-`j` span is a leading column of the certificate at level `j`
(`last_mem_leadSet`). For levels `j` and `k` the packet rows of order
above `j` in the first certificate and above `k` in the second are independent and
lie in both level spans; hence the two sets of leading columns have at least that
many common elements (`card_common_le`). Summing over the levels gives
the inequality. For several slots one level is chosen at every slot: the packet rows
above all the chosen levels are independent and lie in every one of the level spans
(`card_common_le_multi`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Shtukas.Tier1.PivotOverlap

open Finset Stage3f

/-- A natural number is the number of levels below it. -/
theorem sum_levels {n N : ℕ} (h : n ≤ N) : (∑ j ∈ range N, if j < n then 1 else 0) = n := by
  rw [← card_filter]
  have he : (range N).filter (fun j => j < n) = range n := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [he, card_range]

section Flag

variable {F I : Type} [Field F] [Fintype I]

/-- The leading columns of the adapted rows of order above `j`. -/
def leadSet (q lead : I → ℕ) (j : ℕ) : Finset ℕ := (univ.filter fun i => j < q i).image lead

theorem mem_leadSet {q lead : I → ℕ} {j h : ℕ} :
    h ∈ leadSet q lead j ↔ ∃ i, j < q i ∧ lead i = h := by
  simp [leadSet]

/-- If the last nonzero coordinate of every vector of `U` lies in `T`, then
`dim U ≤ |T|`: the coordinates in `T` separate the vectors of `U`. -/
theorem finrank_le_card_of_last_mem {m : ℕ} {U : Submodule F (ℕ → F)} (hU : U ≤ through F m)
    (T : Finset ℕ)
    (hT : ∀ v ∈ U, ∀ h, v h ≠ 0 → (∀ k, h < k → v k = 0) → h ∈ T) :
    Module.finrank F U ≤ T.card := by
  classical
  let φ : U →ₗ[F] (T → F) := LinearMap.pi fun h => (LinearMap.proj (h : ℕ)).comp U.subtype
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hne' : (v : ℕ → F) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne'
    have hkm : k < m := by
      by_contra hk'
      exact hk (hU v.property k (not_lt.mp hk'))
    let s := (range m).filter fun k => (v : ℕ → F) k ≠ 0
    have hs : s.Nonempty := ⟨k, mem_filter.mpr ⟨mem_range.mpr hkm, hk⟩⟩
    have hmax := s.max'_mem hs
    have hlast : ∀ k', s.max' hs < k' → (v : ℕ → F) k' = 0 := by
      intro k' hk'
      by_contra hne2
      have hk'm : k' < m := by
        by_contra hk''
        exact hne2 (hU v.property k' (not_lt.mp hk''))
      have hle : k' ≤ s.max' hs := s.le_max' k' (mem_filter.mpr ⟨mem_range.mpr hk'm, hne2⟩)
      omega
    have hmem := hT v v.property (s.max' hs) (mem_filter.mp hmax).2 hlast
    exact (mem_filter.mp hmax).2 (congrFun hv ⟨s.max' hs, hmem⟩)
  calc Module.finrank F U ≤ Module.finrank F (T → F) :=
        LinearMap.finrank_le_finrank_of_injective hφ
    _ = T.card := by simp

variable {L row row' : I → ℕ → F} {q q' lead lead' : I → ℕ}

/-- A vector of the level-`j` span whose last nonzero coordinate is at `h` exhibits `h`
as a leading column of the certificate at level `j`. -/
theorem last_mem_leadSet (T : ScalarSlot L q row lead) {j h : ℕ} {v : ℕ → F}
    (hv : v ∈ filteredSpan L q j) (hh : v h ≠ 0) (hl : ∀ k, h < k → v k = 0) :
    h ∈ leadSet q lead j := by
  classical
  rw [T.level, filteredSpan] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  have hs := (T.triangular j).support c (h := h + 1) (fun k hk => hl k hk)
  by_contra hn
  apply hh
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (lead i.val) h with hlt | heq | hgt
  · rw [(T.triangular j).later i h hlt, mul_zero]
  · exact absurd (mem_leadSet.mpr ⟨i.val, i.property, heq⟩) hn
  · rw [hs i hgt, zero_mul]

/-- The packets of order above `j` at the first slot and above `k` at the second are
independent and lie in both level spans, so the two certificates share at least as many
leading columns. -/
theorem card_common_le {m : ℕ} (hL : ∀ i, L i ∈ through F m)
    (T : ScalarSlot L q row lead) (T' : ScalarSlot L q' row' lead') (j k : ℕ) :
    (univ.filter fun i => j < q i ∧ k < q' i).card ≤
      ((range m).filter fun h => h ∈ leadSet q lead j ∧ h ∈ leadSet q' lead' k).card := by
  classical
  let b : {i : I // j < q i ∧ k < q' i} → ℕ → F := fun i => L i.val
  have hb : LinearIndependent F b :=
    (T.packets j).comp (fun i : {i : I // j < q i ∧ k < q' i} =>
      (⟨i.val, i.property.1⟩ : {i // j < q i}))
      (fun a a' h => by
        have hval := congrArg Subtype.val h
        exact Subtype.ext hval)
  have hUm : Submodule.span F (Set.range b) ≤ through F m :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hL i.val)
  have hU1 : Submodule.span F (Set.range b) ≤ filteredSpan L q j :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, i.property.1⟩, rfl⟩)
  have hU2 : Submodule.span F (Set.range b) ≤ filteredSpan L q' k :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, i.property.2⟩, rfl⟩)
  have h := finrank_le_card_of_last_mem hUm
    ((range m).filter fun h => h ∈ leadSet q lead j ∧ h ∈ leadSet q' lead' k)
    (fun v hv h hh hl => by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,
        last_mem_leadSet T (hU1 hv) hh hl, last_mem_leadSet T' (hU2 hv) hh hl⟩
      by_contra hm
      exact hh (hUm hv h (not_lt.mp hm)))
  rw [finrank_span_eq_card hb, Fintype.card_subtype] at h
  exact h

/-- The output order at a column is at least the number of levels at which the column
leads. (With the certificate this is an equality; only the bound is needed.) -/
theorem levels_le_blockOrder (q lead : I → ℕ) {N : ℕ} (hN : ∀ i, q i ≤ N) (h : ℕ) :
    (∑ j ∈ range N, if h ∈ leadSet q lead j then 1 else 0) ≤ blockOrder q lead h := by
  classical
  unfold blockOrder
  have he : ∀ i, (if lead i = h then q i else 0) =
      ∑ j ∈ range N, if lead i = h ∧ j < q i then 1 else 0 := by
    intro i
    by_cases hi : lead i = h
    · simp only [hi, true_and, ↓reduceIte]
      exact (sum_levels (hN i)).symm
    · simp [hi]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  split_ifs with hm
  · obtain ⟨i, hi, hl⟩ := mem_leadSet.mp hm
    have h1 : (if lead i = h ∧ j < q i then 1 else 0 : ℕ) = 1 := by simp [hi, hl]
    exact h1.symm.le.trans (single_le_sum (f := fun i => if lead i = h ∧ j < q i then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  · exact Nat.zero_le _

/-- **Pivot overlap.** For two slot certificates of the same packet rows, the outputs
overlap at least as much as the packets. -/
theorem pivotOverlap {m : ℕ} (hL : ∀ i, L i ∈ through F m)
    (T : ScalarSlot L q row lead) (T' : ScalarSlot L q' row' lead') :
    ∑ i, q i * q' i ≤ ∑ h ∈ range m, blockOrder q lead h * blockOrder q' lead' h := by
  classical
  have hN : ∀ i, q i ≤ ∑ i, q i := fun i =>
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hN' : ∀ i, q' i ≤ ∑ i, q' i := fun i =>
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  calc ∑ i, q i * q' i
      = ∑ i, (∑ j ∈ range (∑ i, q i), if j < q i then 1 else 0) *
          (∑ k ∈ range (∑ i, q' i), if k < q' i then 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_levels (hN i), sum_levels (hN' i)]
    _ = ∑ j ∈ range (∑ i, q i), ∑ k ∈ range (∑ i, q' i),
          (univ.filter fun i => j < q i ∧ k < q' i).card := by
        simp_rw [sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [card_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases h1 : j < q i <;> by_cases h2 : k < q' i <;> simp [h1, h2]
    _ ≤ ∑ j ∈ range (∑ i, q i), ∑ k ∈ range (∑ i, q' i),
          ((range m).filter fun h => h ∈ leadSet q lead j ∧ h ∈ leadSet q' lead' k).card :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => card_common_le hL T T' j k
    _ = ∑ h ∈ range m, (∑ j ∈ range (∑ i, q i), if h ∈ leadSet q lead j then 1 else 0) *
          (∑ k ∈ range (∑ i, q' i), if h ∈ leadSet q' lead' k then 1 else 0) := by
        simp_rw [sum_mul_sum, card_filter]
        symm
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        refine sum_congr rfl fun h _ => ?_
        by_cases h1 : h ∈ leadSet q lead j <;> by_cases h2 : h ∈ leadSet q' lead' k <;>
          simp [h1, h2]
    _ ≤ ∑ h ∈ range m, blockOrder q lead h * blockOrder q' lead' h :=
        sum_le_sum fun h _ =>
          Nat.mul_le_mul (levels_le_blockOrder q lead hN h) (levels_le_blockOrder q' lead' hN' h)

/-- At one slot the leading columns of the active rows are distinct, so squaring the
output order at a column squares the single order it carries. -/
theorem blockOrder_mul_self (T : ScalarSlot L q row lead) (h : ℕ) :
    blockOrder q lead h * blockOrder q lead h = blockOrder (fun i => q i * q i) lead h := by
  classical
  unfold blockOrder
  dsimp only
  by_cases hex : ∃ i, 0 < q i ∧ lead i = h
  · obtain ⟨i₀, hq, hl⟩ := hex
    have huniq : ∀ i, i ≠ i₀ → lead i = h → q i = 0 := by
      intro i hne hli
      by_contra hqi
      have hpos : 0 < q i := Nat.pos_of_ne_zero hqi
      have hinj := (T.triangular 0).distinct (a₁ := ⟨i, hpos⟩) (a₂ := ⟨i₀, hq⟩)
        (hli.trans hl.symm)
      exact hne (congrArg Subtype.val hinj)
    rw [sum_eq_single i₀ (fun i _ hne => by
        split_ifs with hli
        · exact huniq i hne hli
        · rfl) (fun hn => absurd (mem_univ i₀) hn),
      sum_eq_single i₀ (fun i _ hne => by
        split_ifs with hli
        · rw [huniq i hne hli, mul_zero]
        · rfl) (fun hn => absurd (mem_univ i₀) hn)]
    simp [hl]
  · have hz : ∀ i, lead i = h → q i = 0 := by
      intro i hli
      by_contra hqi
      exact hex ⟨i, Nat.pos_of_ne_zero hqi, hli⟩
    rw [sum_eq_zero (fun i _ => by
        split_ifs with hli
        · exact hz i hli
        · rfl),
      sum_eq_zero (fun i _ => by
        split_ifs with hli
        · rw [hz i hli, mul_zero]
        · rfl), mul_zero]

/-- **Pivot overlap, diagonal case.** At one slot the squares of the output orders and
of the packet orders have the same sum. -/
theorem pivotOverlap_self (T : ScalarSlot L q row lead) {m : ℕ}
    (hm : ∀ i, lead i < m) :
    ∑ h ∈ range m, blockOrder q lead h * blockOrder q lead h = ∑ i, q i * q i := by
  simp_rw [blockOrder_mul_self T]
  exact dmass _ lead m hm

section Multi

variable {S : Type} [Fintype S] {qs lds : S → I → ℕ} {rws : S → I → ℕ → F}

/-- Several slots, with one level `J s` at every slot `s`: the packets of order above
`J s` at every slot are independent and lie in every level span, so the certificates
share at least as many leading columns. -/
theorem card_common_le_multi [Nonempty S] {m : ℕ} (hL : ∀ i, L i ∈ through F m)
    (T : ∀ s, ScalarSlot L (qs s) (rws s) (lds s)) (J : S → ℕ) :
    (univ.filter fun i => ∀ s, J s < qs s i).card ≤
      ((range m).filter fun h => ∀ s, h ∈ leadSet (qs s) (lds s) (J s)).card := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let b : {i : I // ∀ s, J s < qs s i} → ℕ → F := fun i => L i.val
  have hb : LinearIndependent F b :=
    ((T s₀).packets (J s₀)).comp (fun i : {i : I // ∀ s, J s < qs s i} =>
      (⟨i.val, i.property s₀⟩ : {i // J s₀ < qs s₀ i}))
      (fun a a' h => by
        have hval := congrArg Subtype.val h
        exact Subtype.ext hval)
  have hUm : Submodule.span F (Set.range b) ≤ through F m :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hL i.val)
  have hUs : ∀ s, Submodule.span F (Set.range b) ≤ filteredSpan L (qs s) (J s) := fun s =>
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i.val, i.property s⟩, rfl⟩)
  have h := finrank_le_card_of_last_mem hUm
    ((range m).filter fun h => ∀ s, h ∈ leadSet (qs s) (lds s) (J s))
    (fun v hv h hh hl => by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,
        fun s => last_mem_leadSet (T s) (hUs s hv) hh hl⟩
      by_contra hm
      exact hh (hUm hv h (not_lt.mp hm)))
  rw [finrank_span_eq_card hb, Fintype.card_subtype] at h
  exact h

/-- **Pivot overlap for several slots.** For slot certificates of the same packet rows at
a finite nonempty family of slots, the products of the outputs over the slots overlap at
least as much as the products of the packets. For two slots this is `pivotOverlap`. -/
theorem pivotOverlap_multi [Nonempty S] {m : ℕ} (hL : ∀ i, L i ∈ through F m)
    (T : ∀ s, ScalarSlot L (qs s) (rws s) (lds s)) :
    ∑ i, ∏ s, qs s i ≤ ∑ h ∈ range m, ∏ s, blockOrder (qs s) (lds s) h := by
  classical
  have hN : ∀ s i, qs s i ≤ ∑ i, qs s i := fun s i =>
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  calc ∑ i, ∏ s, qs s i
      = ∑ i, ∏ s, ∑ j ∈ range (∑ i, qs s i), (if j < qs s i then 1 else 0) := by
        refine sum_congr rfl fun i _ => prod_congr rfl fun s _ => ?_
        rw [sum_levels (hN s i)]
    _ = ∑ J ∈ Fintype.piFinset (fun s => range (∑ i, qs s i)),
          (univ.filter fun i => ∀ s, J s < qs s i).card := by
        simp_rw [prod_univ_sum]
        rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [card_filter]
        refine sum_congr rfl fun i _ => ?_
        rw [prod_boole]
        simp
    _ ≤ ∑ J ∈ Fintype.piFinset (fun s => range (∑ i, qs s i)),
          ((range m).filter fun h => ∀ s, h ∈ leadSet (qs s) (lds s) (J s)).card :=
        sum_le_sum fun J _ => card_common_le_multi hL T J
    _ = ∑ h ∈ range m, ∏ s, ∑ j ∈ range (∑ i, qs s i),
          (if h ∈ leadSet (qs s) (lds s) j then 1 else 0) := by
        simp_rw [prod_univ_sum, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun h _ => sum_congr rfl fun J _ => ?_
        rw [prod_boole]
        simp
    _ ≤ ∑ h ∈ range m, ∏ s, blockOrder (qs s) (lds s) h :=
        sum_le_sum fun h _ => prod_le_prod
          (fun s _ => levels_le_blockOrder (qs s) (lds s) (hN s) h)

end Multi

end Flag

end Shtukas.Tier1.PivotOverlap
