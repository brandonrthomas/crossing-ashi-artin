module

public import Shtukas.Stage3hRouteALimit

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Residue bounds along horizontal rays

If a twisted Laplace sum `Q = Qsum χ q` (absolutely convergent on `Re z > 0`) agrees on
`Re z > 1/2` with a function `R` meromorphic on `Re z > 0`, and `R = a/(z - iγ) + H` near
`iγ` with `H` analytic, then `‖Q(r + iγ) - a/r‖` is bounded on `r > 0`: near `r = 0` by the
local form (identity theorem on the half-plane), for `r ≥ δ` by the uniform Laplace bound.
The local form for `-L'/L` comes from the Laurent factorization `L = (s - s₀)^m g`.
-/

noncomputable section

namespace Shtukas.Stage3h

open MeasureTheory Set Filter Topology
open Shtukas.Stage3e (harm G₀ ray Lap damp Qsum J weight)

section Generic

variable {ι : Type} [Fintype ι]

theorem measurable_Qsum_line (χ : ι → ℂ) {q : ι → ℝ → ℝ} (hm : ∀ i, Measurable (q i)) (w : ℂ) :
    Measurable fun r : ℝ => Qsum χ q (r + w) := by
  unfold Qsum
  exact Finset.measurable_sum _ fun i _ => (measurable_Lap_line (hm i) w).const_mul (χ i)

theorem norm_Qsum_le (χ : ι → ℂ) {q : ι → ℝ → ℝ} {v : ℝ}
    (hi : ∀ i, Integrable (damp (q i) v) ray) {z : ℂ} (hz : v ≤ z.re) :
    ‖Qsum χ q z‖ ≤ ∑ i, ‖χ i‖ * ∫ x, |damp (q i) v x| ∂ray := by
  unfold Qsum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_Lap_le (hi i) hz) (norm_nonneg _)

/-- **Residue bound along the ray `r + iγ`.** -/
theorem residue_bound (χ : ι → ℂ) {q : ι → ℝ → ℝ} (hm : ∀ i, Measurable (q i))
    (hi : ∀ i, ∀ v > 0, Integrable (damp (q i) v) ray)
    {R : ℂ → ℂ} (hR : MeromorphicOn R {z | 0 < z.re})
    (hQR : ∀ z : ℂ, 1 / 2 < z.re → Qsum χ q z = R z)
    {γ : ℝ} {a : ℂ} {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (γ * Complex.I))
    (hloc : ∀ᶠ z in 𝓝[≠] ((γ : ℂ) * Complex.I), R z = a / (z - γ * Complex.I) + H z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → ‖Qsum χ q (r + γ * Complex.I) - a / r‖ ≤ M := by
  set z₀ : ℂ := γ * Complex.I with hz₀
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hQan : ∀ z ∈ U, AnalyticAt ℂ (Qsum χ q) z := fun z hz =>
    (Shtukas.Stage3e.Q_holomorphic χ hm hi).analyticAt (hUo.mem_nhds hz)
  have hf : MeromorphicOn (fun z => Qsum χ q z - R z) U := fun z hz =>
    (hQan z hz).meromorphicAt.sub (hR z hz)
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have htop1 : meromorphicOrderAt (fun z => Qsum χ q z - R z) 1 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds this] with z hz
    rw [hQR z hz, sub_self]
  have htop : ∀ w ∈ U, ∀ᶠ z in 𝓝[≠] w, Qsum χ q z - R z = 0 := fun w hw => by
    by_contra h
    have hne : meromorphicOrderAt (fun z => Qsum χ q z - R z) w ≠ ⊤ := fun h' =>
      h (meromorphicOrderAt_eq_top_iff.mp h')
    exact hf.meromorphicOrderAt_ne_top_of_isPreconnected hUc hw h1 hne htop1
  have heq : ∀ w ∈ U, ContinuousAt R w → Qsum χ q w = R w := fun w hw hc => by
    have hcont : ContinuousAt (fun z => Qsum χ q z - R z) w := (hQan w hw).continuousAt.sub hc
    have hlim : Tendsto (fun z => Qsum χ q z - R z) (𝓝[≠] w) (𝓝 (Qsum χ q w - R w)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun z => Qsum χ q z - R z) (𝓝[≠] w) (𝓝 0) :=
      tendsto_const_nhds.congr' ((htop w hw).mono fun z hz => hz.symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim h0)
  obtain ⟨δ₁, hδ₁, hball⟩ : ∃ δ > 0, ∀ z, dist z z₀ < δ → z ≠ z₀ → R z = a / (z - z₀) + H z := by
    have h := hloc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨δ, hδ, fun z hz hne => h hz (Set.mem_compl_singleton_iff.mpr hne)⟩
  obtain ⟨δ₂, hδ₂, hH2⟩ : ∃ δ > 0, ∀ z, dist z z₀ < δ →
      AnalyticAt ℂ H z ∧ dist (H z) (H z₀) < 1 := by
    have h := hH.eventually_analyticAt.and
      (hH.continuousAt.eventually (Metric.ball_mem_nhds (H z₀) one_pos))
    rw [Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨δ, hδ, fun z hz => ⟨(h hz).1, (h hz).2⟩⟩
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set B := ∑ i, ‖χ i‖ * ∫ x, |damp (q i) δ x| ∂ray with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (integral_abs_damp_nonneg _ _)
  refine ⟨max (‖H z₀‖ + 1) (B + ‖a‖ / δ), le_max_of_le_left (by positivity), fun r hr => ?_⟩
  set w : ℂ := r + z₀ with hw
  have hwz : w - z₀ = r := by rw [hw]; ring
  have hdist : dist w z₀ = r := by
    rw [dist_eq_norm, hwz, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hwU : w ∈ U := by simp [U, w, z₀, hr]
  by_cases hrδ : r < δ
  · refine le_max_of_le_left ?_
    have hw1 : dist w z₀ < δ₁ := by rw [hdist]; exact hrδ.trans_le (min_le_left _ _)
    have hw2 : dist w z₀ < δ₂ := by rw [hdist]; exact hrδ.trans_le (min_le_right _ _)
    have hne : w ≠ z₀ := by
      intro h; rw [h, sub_self] at hwz; exact hr.ne' (by exact_mod_cast hwz.symm)
    have hRw : R =ᶠ[𝓝 w] fun z => a / (z - z₀) + H z := by
      have ho : IsOpen {z : ℂ | dist z z₀ < δ₁ ∧ z ≠ z₀} :=
        (Metric.isOpen_ball (x := z₀) (ε := δ₁)).inter isOpen_compl_singleton
      filter_upwards [ho.mem_nhds ⟨hw1, hne⟩] with z hz
      exact hball z hz.1 hz.2
    have hcR : ContinuousAt R w := by
      refine ContinuousAt.congr ?_ hRw.symm
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hne)).add (hH2 w hw2).1.continuousAt
    rw [heq w hwU hcR, hball w hw1 hne, hwz, add_sub_cancel_left]
    have h2 := (hH2 w hw2).2
    rw [dist_eq_norm] at h2
    calc ‖H w‖ = ‖(H w - H z₀) + H z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖H w - H z₀‖ + ‖H z₀‖ := norm_add_le _ _
      _ ≤ ‖H z₀‖ + 1 := by linarith
  · rw [not_lt] at hrδ
    refine le_max_of_le_right ?_
    have hQ : ‖Qsum χ q w‖ ≤ B :=
      norm_Qsum_le χ (fun i => hi i δ hδ) (by simp [w, z₀]; exact hrδ)
    have ha : ‖a / (r : ℂ)‖ ≤ ‖a‖ / δ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hrδ
    calc ‖Qsum χ q w - a / r‖ ≤ ‖Qsum χ q w‖ + ‖a / (r : ℂ)‖ := norm_sub_le _ _
      _ ≤ B + ‖a‖ / δ := add_le_add hQ ha

end Generic

section Laurent

/-- **Laurent form of `-L'/L`** at a point of finite order `m`. -/
theorem laurent_neg_logDeriv {L : ℂ → ℂ} {s₀ : ℂ} (hL : MeromorphicAt L s₀) {m : ℤ}
    (hm : meromorphicOrderAt L s₀ = m) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h s₀ ∧
      ∀ᶠ s in 𝓝[≠] s₀, -deriv L s / L s = -(m : ℂ) / (s - s₀) + h s := by
  obtain ⟨g, hg, hg0, hev⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  refine ⟨fun s => -(deriv g s / g s), (hg.deriv.div hg hg0).neg, ?_⟩
  have hgev : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ g s ∧ g s ≠ 0 :=
    hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne hg0)
  have hev' : ∀ᶠ t in 𝓝[≠] s₀, L t = (t - s₀) ^ m * g t :=
    hev.mono fun t ht => by rw [ht, smul_eq_mul]
  have hev2 := eventually_eventually_nhdsWithin.mpr hev'
  filter_upwards [hev2, self_mem_nhdsWithin, nhdsWithin_le_nhds hgev] with s hs hne hgs
  have hne' : s ≠ s₀ := hne
  have hloc : L =ᶠ[𝓝 s] fun t => (t - s₀) ^ m * g t := by
    rwa [isOpen_compl_singleton.nhdsWithin_eq hne] at hs
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hne'
  have h1 : HasDerivAt (fun t => (t - s₀) ^ m) (m * (s - s₀) ^ (m - 1)) s :=
    (hasDerivAt_zpow m (s - s₀) (Or.inl hsub)).comp_sub_const s s₀
  have h2 : HasDerivAt g (deriv g s) s := hgs.1.differentiableAt.hasDerivAt
  rw [hloc.deriv_eq, (h1.fun_mul h2).deriv, hloc.eq_of_nhds, zpow_sub_one₀ hsub]
  have hz : (s - s₀) ^ m ≠ 0 := zpow_ne_zero m hsub
  have hgs0 := hgs.2
  field_simp
  ring

end Laurent

end Shtukas.Stage3h
