module

public import QS.Defs.AxialData
import QS.Proofs.AxialStrengthCore
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AxialStrengthCurve
import QS.Lib.SmoothFlowBasic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Strength along straight arcs of the core, by integral curves of `Z_F`.

Notation: `F = |B|²`, `G = B·∇F = dF(B)`, `Z_F = B × ∇F`.

On the leaves below `t₁` the identity `A G + a Z_F s = 0` and `A ≠ 0` give the potential form
`G = k(s) Z_F s` with `k = -a/A`. With `R' = k`, the function `ρ = R ∘ s` on the punctured solid
satisfies `Z_F ρ = G`: along integral curves of `Z_F` off the core, `ρ` changes at rate `G`.

* `potential_cauchy`: `R` has the Cauchy property at the core end of the interval. At a curved
  point `a` of the axis, `Z_F(a) ≠ 0` is orthogonal to the axis, so the integral curve from `a`
  leaves the core at once (tangent cone of the axis) and stays off it for a short time; along it
  `R ∘ s` is Lipschitz (`|G|` bounded), and its label values fill a whole end of the interval
  (intermediate values).
* `field_strength_eq_zero_of_potential_straight`: at a point `x₀` inside a straight arc,
  `Z_F = 0` on the arc, so integral curves from points near `x₀` stay near `x₀` for a fixed
  time and never reach the core (backward uniqueness at rest points); `ρ` changes by about
  `τ G(x₀)` along them, while both ends have small labels, where `R` varies by less. Hence
  `G(x₀) = 0`.
* `field_strength_eq_zero_of_potential`: the potential identity implies `G = 0` at all core
  points.
* `action_potential`: the potential form for every regular action (`k = -a/A`, `R = ∫ k`).
* `field_strength_eq_zero_on_axis`: `G = 0` on the core for every regular action.

The flows come from `QS.Lib.SmoothFlowBasic` (local existence with continuous
dependence, uniqueness). No coarea formula, divergence theorem or leaf measure is used. -/

public section

namespace QS

namespace Axial

open Set Filter Topology Metric

open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

/-- Points of `inside t` off the core are regular points with label at most `t`. -/
theorem mem_inside_off_core {t : ℝ} {x : E3} (hx : x ∈ inside U Γ s t) (hΓ : x ∉ Γ) :
    x ∈ U \ Γ ∧ s x ≤ t :=
  hx.resolve_left hΓ

/-- `Z_F` is `C¹` on the solid. -/
theorem contDiffAt_one_strength_drift (h : IsAngularFilling U Γ B p s I) {x : E3} (hx : x ∈ U) :
    ContDiffAt ℝ 1 (fun y => cross (B y) (gradient (strengthSq B) y)) x :=
  ((contDiffOn_strength_drift h).contDiffAt (h.equilibrium.isOpen.mem_nhds hx)).of_le (by simp)

/-- `Z_F` vanishes at straight points of the core: there `∇F = 2 DB·B` is parallel to `B`. -/
theorem drift_eq_zero_of_straight (h : IsAngularFilling U Γ B p s I) {z : E3} (hz : z ∈ Γ)
    (hc : fieldCurvature B z = 0) : cross (B z) (gradient (strengthSq B) z) = 0 := by
  have hzU := h.axis.1 hz
  have hB := differentiableAt_field h hzU
  have h0 := h.equilibrium.nonzero z hzU
  have hF0 : strengthSq B z ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  rw [gradient_strengthSq_eq hB (h.equilibrium.balance z hzU) (pressure_critical_on_axis h z hz)]
  have e := fieldCurvature_eq_general hB h0
  rw [hc] at e
  have hD : fderiv ℝ B z (B z) = (strengthSq B z * ((strengthSq B z)⁻¹ ^ 2 *
      inner ℝ (B z) (fderiv ℝ B z (B z)))) • B z := by
    have e2 := congrArg (fun v => strengthSq B z • v) e
    simp only [smul_zero, smul_sub, smul_smul, mul_inv_cancel₀ hF0, one_smul] at e2
    exact sub_eq_zero.1 e2.symm
  rw [hD, smul_smul, cross_smul_right, cross_self_eq_zero, smul_zero]

/-- Along an integral curve of `Z_F` in the punctured solid below `t₁`, `R ∘ s` has derivative `G`. -/
theorem hasDerivAt_potential_comp (h : IsAngularFilling U Γ B p s I) {t₁ : ℝ} {R k : ℝ → ℝ}
    (hR : ∀ t ∈ I, t < t₁ → HasDerivAt R (k t) t)
    (hpot : ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
      k (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)))
    {γ : ℝ → E3} {σ : ℝ}
    (hγ : HasDerivAt γ (cross (B (γ σ)) (gradient (strengthSq B) (γ σ))) σ)
    (hV : γ σ ∈ U \ Γ) (hst : s (γ σ) < t₁) :
    HasDerivAt (fun τ => R (s (γ τ))) (fderiv ℝ (strengthSq B) (γ σ) (B (γ σ))) σ := by
  have hs : DifferentiableAt ℝ s (γ σ) :=
    (h.label.smooth.contDiffAt (h.label.isOpen.mem_nhds hV)).differentiableAt (by simp)
  have h1 := hs.hasFDerivAt.comp_hasDerivAt σ hγ
  have hsI : s (γ σ) ∈ I := h.label.image_eq ▸ mem_image_of_mem s hV
  have h2 := (hR _ hsI hst).comp σ h1
  rw [hpot _ hV hst.le]
  exact h2

/-- Mean value form of `Z_F (R ∘ s) = G` along an integral curve off the core. -/
theorem exists_potential_slope (h : IsAngularFilling U Γ B p s I) {t₁ : ℝ} {R k : ℝ → ℝ}
    (hR : ∀ t ∈ I, t < t₁ → HasDerivAt R (k t) t)
    (hpot : ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
      k (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)))
    {γ : ℝ → E3} {σ₁ σ₂ : ℝ} (hlt : σ₁ < σ₂)
    (hγ : ∀ σ ∈ Icc σ₁ σ₂, HasDerivAt γ (cross (B (γ σ)) (gradient (strengthSq B) (γ σ))) σ ∧
      γ σ ∈ U \ Γ ∧ s (γ σ) < t₁) :
    ∃ c ∈ Ioo σ₁ σ₂, R (s (γ σ₂)) - R (s (γ σ₁)) =
      (σ₂ - σ₁) * fderiv ℝ (strengthSq B) (γ c) (B (γ c)) := by
  have hd : ∀ σ ∈ Icc σ₁ σ₂, HasDerivAt (fun τ => R (s (γ τ)))
      (fderiv ℝ (strengthSq B) (γ σ) (B (γ σ))) σ := fun σ hσ =>
    hasDerivAt_potential_comp h hR hpot (hγ σ hσ).1 (hγ σ hσ).2.1 (hγ σ hσ).2.2
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun τ => R (s (γ τ)))
    (fun τ => fderiv ℝ (strengthSq B) (γ τ) (B (γ τ))) hlt
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => hd σ (Ioo_subset_Icc_self hσ))
  refine ⟨c, hc, ?_⟩
  have hne : σ₂ - σ₁ ≠ 0 := (sub_pos.2 hlt).ne'
  rw [eq_div_iff hne] at hceq
  linear_combination -hceq

/-- A label threshold strictly below a given one. -/
theorem exists_lt_mem (h : IsAngularFilling U Γ B p s I) {t₁ : ℝ} (ht₁ : t₁ ∈ I) :
    ∃ t ∈ I, t < t₁ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.label.interval_open t₁ ht₁
  refine ⟨t₁ - ε / 2, hball ?_, by linarith [half_pos hε]⟩
  rw [mem_ball, Real.dist_eq, abs_sub_comm, sub_sub_cancel, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- **The potential is Cauchy at the core.** If `G = k(s) Z_F s` below `t₁` and `R' = k`, then `R`
varies by less than any `δ > 0` on a whole end of the label interval.

Proof: integral curve of `Z_F` from a curved point `a` of the axis. `Z_F(a) ≠ 0` is orthogonal to
`B(a)`, so by the tangent cone of the axis the curve is off the core for short positive times.
There `R ∘ s` has derivative `G`, bounded near `a`, so it is Lipschitz; its label values form an
interval reaching every small label (intermediate values), since the curve tends to `a ∈ Γ`. -/
theorem potential_cauchy (h : IsAngularFilling U Γ B p s I) {t₁ : ℝ} (ht₁ : t₁ ∈ I)
    {R k : ℝ → ℝ} (hR : ∀ t ∈ I, t < t₁ → HasDerivAt R (k t) t)
    (hpot : ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
      k (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t' ∈ I, t' < t₁ ∧ ∀ u ∈ I, ∀ v ∈ I, u ≤ t' → v ≤ t' → |R u - R v| < δ := by
  -- a curved point and the drift there
  obtain ⟨a, ha, hκ⟩ := exists_curved_on_axis h.axis
    (fun y hy => differentiableAt_field h (h.axis.1 hy))
    (fun y hy => h.equilibrium.nonzero y (h.axis.1 hy))
  have haU : a ∈ U := h.axis.1 ha
  set z : E3 := cross (B a) (gradient (strengthSq B) a) with hz_def
  have hza : cross z (B a) ≠ 0 :=
    cross_drift_field_ne_zero (differentiableAt_field h haU) (h.equilibrium.nonzero a haU)
      (h.equilibrium.balance a haU) (pressure_critical_on_axis h a ha) (norm_pos_iff.1 hκ)
  have hz0 : z ≠ 0 := fun h0 => hza (by rw [h0, cross_zero_left])
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hBz : inner ℝ (B a) z = 0 := by rw [real_inner_comm]; exact inner_cross_self_left _ _
  -- the integral curve from `a`
  obtain ⟨ε, hε, r, hr, ψ, hψ, -⟩ :=
    SmoothFlow.exists_local_flow h.equilibrium.isOpen haU (contDiffAt_one_strength_drift h haU)
  set γ : ℝ → E3 := fun σ => ψ (σ, a) with hγ_def
  have hγa := hψ a (mem_ball_self hr)
  have hγ0 : γ 0 = a := hγa.1
  have hγd : ∀ σ ∈ Ioo (-ε) ε,
      HasDerivAt γ (cross (B (γ σ)) (gradient (strengthSq B) (γ σ))) σ :=
    fun σ hσ => (hγa.2 σ hσ).2
  have hγ0d : HasDerivAt γ z 0 := by
    have := hγd 0 ⟨by linarith, hε⟩
    rwa [hγ0] at this
  have hγc : ContinuousAt γ 0 := hγ0d.continuousAt
  -- neighbourhoods of `a`
  obtain ⟨t₁', ht₁', ht₁'lt⟩ := exists_lt_mem h ht₁
  have hN1 : interior (inside U Γ s t₁') ∈ 𝓝 a :=
    isOpen_interior.mem_nhds ((h.enclosed t₁' ht₁').2 ha)
  have hGc : ContinuousAt (fun y => fderiv ℝ (strengthSq B) y (B y)) a :=
    (continuousOn_field_strength h).continuousAt (h.equilibrium.isOpen.mem_nhds haU)
  have hN2 : ∀ᶠ y in 𝓝 a, dist (fderiv ℝ (strengthSq B) y (B y))
      (fderiv ℝ (strengthSq B) a (B a)) < 1 := hGc.eventually (ball_mem_nhds _ one_pos)
  obtain ⟨r₂, hr₂, hcone⟩ := axis_tangent_cone h.axis ha hBz (half_pos hnz)
  have hN3 : ball a r₂ ∈ 𝓝 a := ball_mem_nhds a hr₂
  have hP : ∀ᶠ σ in 𝓝 (0 : ℝ), γ σ ∈ interior (inside U Γ s t₁') ∧
      dist (fderiv ℝ (strengthSq B) (γ σ) (B (γ σ))) (fderiv ℝ (strengthSq B) a (B a)) < 1 ∧
      γ σ ∈ ball a r₂ := by
    have hc : Tendsto γ (𝓝 0) (𝓝 a) := by rw [← hγ0]; exact hγc.tendsto
    exact (hc.eventually hN1).and ((hc.eventually hN2).and (hc.eventually hN3))
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.1 hγ0d).def (c := ‖z‖ / 4) (by positivity)
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 (hP.and hlo)
  set M : ℝ := |fderiv ℝ (strengthSq B) a (B a)| + 1 with hM_def
  have hM : 0 < M := by positivity
  set σ₀ : ℝ := min (ρ / 2) (ε / 2) with hσ₀_def
  have hσ₀ : 0 < σ₀ := lt_min (half_pos hρ) (half_pos hε)
  have hσ₀ρ : σ₀ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hσ₀ε : σ₀ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hdistσ : ∀ σ, 0 < σ → σ ≤ σ₀ → dist σ 0 < ρ := fun σ hσ hσ' => by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]; exact hσ'.trans_lt hσ₀ρ
  -- off the core for short positive times
  have hoff : ∀ σ, 0 < σ → σ ≤ σ₀ → γ σ ∉ Γ := by
    intro σ hσ hσ' hΓ
    obtain ⟨⟨-, -, hr2⟩, hlo'⟩ := hρP (hdistσ σ hσ hσ')
    rw [zero_add, hγ0, Real.norm_eq_abs, abs_of_pos hσ] at hlo'
    have hc := hcone _ hΓ (by rw [← dist_eq_norm]; exact hr2)
    set w := γ σ - a - σ • z with hw
    have hdec : γ σ - a = σ • z + w := by rw [hw]; abel
    have hinner : σ * ‖z‖ ^ 2 - ‖w‖ * ‖z‖ ≤ inner ℝ (γ σ - a) z := by
      rw [hdec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have := neg_le_of_abs_le (abs_real_inner_le_norm w z)
      linarith
    have hnorm : ‖γ σ - a‖ ≤ σ * ‖z‖ + ‖w‖ := by
      rw [hdec]
      calc ‖σ • z + w‖ ≤ ‖σ • z‖ + ‖w‖ := norm_add_le _ _
        _ = σ * ‖z‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    have habs := (le_abs_self _).trans hc
    have h1 : ‖z‖ / 2 * ‖γ σ - a‖ ≤ ‖z‖ / 2 * (σ * ‖z‖ + ‖w‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    have h2 : ‖z‖ * ‖w‖ ≤ ‖z‖ * (‖z‖ / 4 * σ) := mul_le_mul_of_nonneg_left hlo' (norm_nonneg _)
    have h3 : 0 < σ * ‖z‖ ^ 2 := by positivity
    nlinarith
  -- regular points below `t₁`
  have hreg : ∀ σ, 0 < σ → σ ≤ σ₀ →
      HasDerivAt γ (cross (B (γ σ)) (gradient (strengthSq B) (γ σ))) σ ∧
        γ σ ∈ U \ Γ ∧ s (γ σ) < t₁ := by
    intro σ hσ hσ'
    obtain ⟨⟨hin, -, -⟩, -⟩ := hρP (hdistσ σ hσ hσ')
    have hm := mem_inside_off_core (interior_subset hin) (hoff σ hσ hσ')
    exact ⟨hγd σ ⟨by linarith, hσ'.trans_lt hσ₀ε⟩, hm.1, hm.2.trans_lt ht₁'lt⟩
  have hGb : ∀ σ, 0 < σ → σ ≤ σ₀ → |fderiv ℝ (strengthSq B) (γ σ) (B (γ σ))| ≤ M := by
    intro σ hσ hσ'
    obtain ⟨⟨-, hd, -⟩, -⟩ := hρP (hdistσ σ hσ hσ')
    rw [Real.dist_eq] at hd
    have := abs_sub_abs_le_abs_sub (fderiv ℝ (strengthSq B) (γ σ) (B (γ σ)))
      (fderiv ℝ (strengthSq B) a (B a))
    rw [hM_def]
    linarith
  -- `R ∘ s ∘ γ` is `M`-Lipschitz on `(0, σ₀]`
  have hstep : ∀ σ₁ σ₂, 0 < σ₁ → σ₁ < σ₂ → σ₂ ≤ σ₀ →
      |R (s (γ σ₂)) - R (s (γ σ₁))| ≤ M * (σ₂ - σ₁) := by
    intro σ₁ σ₂ h₁ h₁₂ h₂
    obtain ⟨c, hc, hceq⟩ := exists_potential_slope h hR hpot h₁₂ fun σ hσ =>
      hreg σ (h₁.trans_le hσ.1) (hσ.2.trans h₂)
    rw [hceq, abs_mul, abs_of_pos (sub_pos.2 h₁₂), mul_comm]
    exact mul_le_mul_of_nonneg_right (hGb c (h₁.trans hc.1) (hc.2.le.trans h₂))
      (sub_pos.2 h₁₂).le
  have hlip : ∀ σ' ≤ σ₀, ∀ σ₁ σ₂, 0 < σ₁ → σ₁ ≤ σ' → 0 < σ₂ → σ₂ ≤ σ' →
      |R (s (γ σ₁)) - R (s (γ σ₂))| ≤ M * σ' := by
    intro σ' hσ' σ₁ σ₂ h₁ h₁' h₂ h₂'
    rcases lt_trichotomy σ₁ σ₂ with hlt | heq | hgt
    · rw [abs_sub_comm]
      exact (hstep σ₁ σ₂ h₁ hlt (h₂'.trans hσ')).trans
        (mul_le_mul_of_nonneg_left (by linarith) hM.le)
    · rw [heq, sub_self, abs_zero]; exact mul_nonneg hM.le (h₂.trans_le h₂').le
    · exact (hstep σ₂ σ₁ h₂ hgt (h₁'.trans hσ')).trans
        (mul_le_mul_of_nonneg_left (by linarith) hM.le)
  -- the threshold
  set σ' : ℝ := min σ₀ (δ / (2 * M)) with hσ'_def
  have hσ'0 : 0 < σ' := lt_min hσ₀ (by positivity)
  have hσ'σ₀ : σ' ≤ σ₀ := min_le_left _ _
  have hMσ' : M * σ' < δ := by
    have : σ' ≤ δ / (2 * M) := min_le_right _ _
    calc M * σ' ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left this hM.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  obtain ⟨-, hV', hs'⟩ := hreg σ' hσ'0 hσ'σ₀
  have ht'I : s (γ σ') ∈ I := h.label.image_eq ▸ mem_image_of_mem s hV'
  refine ⟨s (γ σ'), ht'I, hs', ?_⟩
  -- every small label is a label of the curve
  have hfill : ∀ u ∈ I, u ≤ s (γ σ') → ∃ σ, 0 < σ ∧ σ ≤ σ' ∧ s (γ σ) = u := by
    intro u hu hus
    have hNu : interior (inside U Γ s u) ∈ 𝓝 a :=
      isOpen_interior.mem_nhds ((h.enclosed u hu).2 ha)
    have hc : Tendsto γ (𝓝 0) (𝓝 a) := by rw [← hγ0]; exact hγc.tendsto
    obtain ⟨ρu, hρu, hρuN⟩ := Metric.eventually_nhds_iff.1 (hc.eventually hNu)
    set σ'' : ℝ := min σ' (ρu / 2) with hσ''_def
    have hσ''0 : 0 < σ'' := lt_min hσ'0 (half_pos hρu)
    have hσ''σ' : σ'' ≤ σ' := min_le_left _ _
    have hin'' := hρuN (show dist σ'' 0 < ρu by
      rw [Real.dist_eq, sub_zero, abs_of_pos hσ''0]
      exact (min_le_right _ _).trans_lt (half_lt_self hρu))
    have hsu := (mem_inside_off_core (interior_subset hin'')
      (hoff σ'' hσ''0 (hσ''σ'.trans hσ'σ₀))).2
    have hcont : ContinuousOn (fun σ => s (γ σ)) (Icc σ'' σ') := by
      intro σ hσ
      obtain ⟨hd, hV, -⟩ := hreg σ (hσ''0.trans_le hσ.1) (hσ.2.trans hσ'σ₀)
      have hsc : ContinuousAt s (γ σ) :=
        (h.label.smooth.continuousOn.continuousAt (h.label.isOpen.mem_nhds hV))
      exact (hsc.comp hd.continuousAt).continuousWithinAt
    obtain ⟨σ, hσ, hσu⟩ := intermediate_value_Icc hσ''σ' hcont ⟨hsu, hus⟩
    exact ⟨σ, hσ''0.trans_le hσ.1, hσ.2, hσu⟩
  intro u hu v hv hut hvt
  obtain ⟨σu, hσu, hσu', rfl⟩ := hfill u hu hut
  obtain ⟨σv, hσv, hσv', rfl⟩ := hfill v hv hvt
  exact (hlip σ' hσ'σ₀ σu σv hσu hσu' hσv hσv').trans_lt hMσ'

/-- **Straight arcs.** If `G = k(s) Z_F s` below `t₁` with `R' = k`, then `G = 0` at every
core point with a neighbourhood in `Γ` of straight points.

Proof: `Z_F = 0` on the arc (`drift_eq_zero_of_straight`). Integral curves of `Z_F` from
points near `x₀` stay near `x₀` for a fixed time `τ` (continuous dependence, `x₀` is a rest
point) and never meet the arc (backward uniqueness at rest points). Along them `R ∘ s` changes
by `τ G(c) ≈ τ G(x₀)` (mean value theorem), while both end labels are small, where `R` varies
by less (`potential_cauchy`). -/
theorem field_strength_eq_zero_of_potential_straight (h : IsAngularFilling U Γ B p s I)
    {t₁ : ℝ} (ht₁ : t₁ ∈ I) {R k : ℝ → ℝ} (hR : ∀ t ∈ I, t < t₁ → HasDerivAt R (k t) t)
    (hpot : ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
      k (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)))
    {x₀ : E3} (hx₀ : x₀ ∈ Γ)
    (hstraight : ∃ ε > 0, ∀ y ∈ Γ, dist y x₀ < ε → fieldCurvature B y = 0) :
    fderiv ℝ (strengthSq B) x₀ (B x₀) = 0 := by
  by_contra hg
  obtain ⟨εs, hεs, hstr⟩ := hstraight
  have hx₀U : x₀ ∈ U := h.axis.1 hx₀
  have hZ1 : ∀ x ∈ U, ContDiffAt ℝ 1 (fun y => cross (B y) (gradient (strengthSq B) y)) x :=
    fun x hx => contDiffAt_one_strength_drift h hx
  have hZ1neg : ∀ x ∈ U,
      ContDiffAt ℝ 1 (fun y => -cross (B y) (gradient (strengthSq B) y)) x :=
    fun x hx => (hZ1 x hx).neg
  obtain ⟨ε, hε, r, hr, ψ, hψ, hψc⟩ :=
    SmoothFlow.exists_local_flow h.equilibrium.isOpen hx₀U (hZ1 x₀ hx₀U)
  set τ : ℝ := ε / 2 with hτ_def
  have hτ : 0 < τ := half_pos hε
  have hτε : τ < ε := half_lt_self hε
  have hIcc : ∀ σ ∈ Icc 0 τ, σ ∈ Ioo (-ε) ε := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  -- `x₀` is a rest point
  have hZx₀ : cross (B x₀) (gradient (strengthSq B) x₀) = 0 :=
    drift_eq_zero_of_straight h hx₀ (hstr x₀ hx₀ (by rw [dist_self]; exact hεs))
  have hx₀flow := hψ x₀ (mem_ball_self hr)
  have hrest : ∀ σ ∈ Icc 0 τ, ψ (σ, x₀) = x₀ := by
    have heq := SmoothFlow.eqOn_Icc_of_ode hZ1 (f := fun σ => ψ (σ, x₀)) (g := fun _ => x₀)
      (a := 0) (b := τ)
      (fun σ hσ => ⟨((hx₀flow.2 σ (hIcc σ hσ)).2).hasDerivWithinAt, (hx₀flow.2 σ (hIcc σ hσ)).1⟩)
      (fun σ _ => ⟨by rw [hZx₀]; exact hasDerivWithinAt_const _ _ _, hx₀U⟩) hx₀flow.1
    exact fun σ hσ => heq hσ
  -- the Cauchy threshold
  set g₀ := fderiv ℝ (strengthSq B) x₀ (B x₀) with hg₀_def
  have hg₀ : 0 < |g₀| := abs_pos.2 hg
  obtain ⟨t', ht', ht't₁, hcau⟩ := potential_cauchy h ht₁ hR hpot (δ := τ * |g₀| / 2)
    (by positivity)
  -- a neighbourhood of `x₀`
  have hN1 : interior (inside U Γ s t') ∈ 𝓝 x₀ :=
    isOpen_interior.mem_nhds ((h.enclosed t' ht').2 hx₀)
  have hGc : ContinuousAt (fun y => fderiv ℝ (strengthSq B) y (B y)) x₀ :=
    (continuousOn_field_strength h).continuousAt (h.equilibrium.isOpen.mem_nhds hx₀U)
  have hN2 : ∀ᶠ y in 𝓝 x₀, dist (fderiv ℝ (strengthSq B) y (B y)) g₀ < |g₀| / 2 :=
    hGc.eventually (ball_mem_nhds _ (half_pos hg₀))
  obtain ⟨ρ₀, hρ₀, hρ₀N⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (inter_mem hN1 hN2) (ball_mem_nhds x₀ hεs))
  -- integral curves from points near `x₀` stay near `x₀`
  have htube : ∀ᶠ y in 𝓝 x₀, ∀ σ ∈ Icc 0 τ, ψ (σ, y) ∈ ball x₀ ρ₀ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ => ?_
    have hcont : ContinuousAt ψ (σ, x₀) :=
      hψc.continuousAt (prod_mem_nhds (Ioo_mem_nhds (hIcc σ hσ).1 (hIcc σ hσ).2)
        (ball_mem_nhds x₀ hr))
    have hcont' : ContinuousAt (fun q : E3 × ℝ => ψ (q.2, q.1)) (x₀, σ) :=
      hcont.comp (f := Prod.swap) continuous_swap.continuousAt
    refine hcont'.eventually (isOpen_ball.mem_nhds ?_)
    show ψ (σ, x₀) ∈ ball x₀ ρ₀
    rw [hrest σ hσ]
    exact mem_ball_self hρ₀
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (inter_mem htube (ball_mem_nhds x₀ hr))
  obtain ⟨y, hyb, hyΓ⟩ :=
    (dense_compl_core h).inter_open_nonempty (ball x₀ η) isOpen_ball ⟨x₀, mem_ball_self hη⟩
  obtain ⟨hytube, hyr⟩ := hηN hyb
  have hyflow := hψ y hyr
  have hnear : ∀ σ ∈ Icc 0 τ, ψ (σ, y) ∈ (interior (inside U Γ s t') ∩
      {y | dist (fderiv ℝ (strengthSq B) y (B y)) g₀ < |g₀| / 2}) ∩ ball x₀ εs :=
    fun σ hσ => hρ₀N (hytube σ hσ)
  -- they never meet the core
  have hoff : ∀ σ ∈ Icc 0 τ, ψ (σ, y) ∉ Γ := by
    intro σ hσ hz
    have hZz : cross (B (ψ (σ, y))) (gradient (strengthSq B) (ψ (σ, y))) = 0 :=
      drift_eq_zero_of_straight h hz (hstr _ hz (hnear σ hσ).2)
    have heq := SmoothFlow.eqOn_Icc_of_ode hZ1neg (f := fun u => ψ (σ - u, y))
      (g := fun _ => ψ (σ, y)) (a := 0) (b := σ)
      (fun u hu => by
        have hmem : σ - u ∈ Ioo (-ε) ε := ⟨by linarith [hu.2, hσ.1], by linarith [hu.1, hσ.2]⟩
        have hd := hyflow.2 (σ - u) hmem
        exact ⟨(hd.2.comp_const_sub σ u).hasDerivWithinAt, hd.1⟩)
      (fun u _ => ⟨by rw [hZz, neg_zero]; exact hasDerivWithinAt_const _ _ _, h.axis.1 hz⟩)
      (by simp only [sub_zero])
    have hend := heq (right_mem_Icc.2 hσ.1)
    simp only [sub_self] at hend
    rw [hyflow.1] at hend
    exact hyΓ (hend ▸ hz)
  have hreg : ∀ σ ∈ Icc 0 τ,
      HasDerivAt (fun σ => ψ (σ, y))
        (cross (B (ψ (σ, y))) (gradient (strengthSq B) (ψ (σ, y)))) σ ∧
      ψ (σ, y) ∈ U \ Γ ∧ s (ψ (σ, y)) < t₁ := by
    intro σ hσ
    have hm := mem_inside_off_core (interior_subset (hnear σ hσ).1.1) (hoff σ hσ)
    exact ⟨(hyflow.2 σ (hIcc σ hσ)).2, hm.1, hm.2.trans_lt ht't₁⟩
  have hlab : ∀ σ ∈ Icc 0 τ, s (ψ (σ, y)) ∈ I ∧ s (ψ (σ, y)) ≤ t' := by
    intro σ hσ
    have hm := mem_inside_off_core (interior_subset (hnear σ hσ).1.1) (hoff σ hσ)
    exact ⟨h.label.image_eq ▸ mem_image_of_mem s hm.1, hm.2⟩
  obtain ⟨c, hc, hceq⟩ := exists_potential_slope h hR hpot (γ := fun σ => ψ (σ, y)) hτ hreg
  have hcI : c ∈ Icc 0 τ := Ioo_subset_Icc_self hc
  have hGc' := (hnear c hcI).1.2
  simp only [mem_ofPred_eq, Real.dist_eq] at hGc'
  have hbig : |g₀| / 2 < |fderiv ℝ (strengthSq B) (ψ (c, y)) (B (ψ (c, y)))| := by
    have := abs_sub_abs_le_abs_sub g₀ (fderiv ℝ (strengthSq B) (ψ (c, y)) (B (ψ (c, y))))
    rw [abs_sub_comm] at this
    linarith
  have hτmem : τ ∈ Icc 0 τ := right_mem_Icc.2 hτ.le
  have h0mem : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ.le
  have hsmall := hcau _ (hlab τ hτmem).1 _ (hlab 0 h0mem).1 (hlab τ hτmem).2 (hlab 0 h0mem).2
  rw [hceq, sub_zero, abs_mul, abs_of_pos hτ] at hsmall
  have := mul_lt_mul_of_pos_left hbig hτ
  linarith

/-- **Potential form.** If `G = k(s) Z_F s` on the leaves below `t₁` and `k` has an
antiderivative there, then `G = 0` on the whole core. -/
theorem field_strength_eq_zero_of_potential (h : IsAngularFilling U Γ B p s I)
    {t₁ : ℝ} (ht₁ : t₁ ∈ I) {R k : ℝ → ℝ} (hR : ∀ t ∈ I, t < t₁ → HasDerivAt R (k t) t)
    (hpot : ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
      k (s x) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x))) :
    ∀ x ∈ Γ, fderiv ℝ (strengthSq B) x (B x) = 0 := by
  intro x hx
  by_cases hstr : ∃ ε > 0, ∀ y ∈ Γ, dist y x < ε → fieldCurvature B y = 0
  · exact field_strength_eq_zero_of_potential_straight h ht₁ hR hpot hx hstr
  simp only [not_exists, not_and, not_forall] at hstr
  by_contra hG
  have hcont : ContinuousAt (fun y => fderiv ℝ (strengthSq B) y (B y)) x :=
    (continuousOn_field_strength h).continuousAt (h.equilibrium.isOpen.mem_nhds (h.axis.1 hx))
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hG)
  obtain ⟨y, hy, hyx, hyc⟩ := hstr ε hε
  exact hεG hyx (field_strength_eq_zero_of_potential_curved h ht₁ k hpot hy hyc)

/-- **The potential of a regular action near the core.** Below `t₀` the pairing is nonzero
(`pairing_eventually_ne_zero`); there `a/A` is continuous, hence interval integrable, and with
`k = -a/A` and `R = ∫_{t₁}^· k` one has `R' = k` below `t₁` and `G = k(s) Z_F s` on the leaves
up to `t₁`. Also used in `CoreActionExtension`, where `dρ = (a/A) ds` off the core. -/
theorem action_potential (h : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (hK : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∃ t₀ ∈ I, (∀ t ∈ I, t < t₀ → A t ≠ 0) ∧ ∃ t₁ ∈ I, t₁ < t₀ ∧
      (∀ u ∈ I, ∀ v ∈ I, u < t₀ → v < t₀ →
        IntervalIntegrable (fun t => a t / A t) MeasureTheory.volume u v) ∧
      (∀ t ∈ I, t < t₁ →
        HasDerivAt (fun u => ∫ w in t₁..u, -(a w / A w)) (-(a t / A t)) t) ∧
      ∀ x ∈ U \ Γ, s x ≤ t₁ → fderiv ℝ (strengthSq B) x (B x) =
        -(a (s x) / A (s x)) * fderiv ℝ s x (cross (B x) (gradient (strengthSq B) x)) := by
  obtain ⟨t₀, ht₀, hA⟩ := pairing_eventually_ne_zero h hK
  obtain ⟨t₁, ht₁, ht₁₀⟩ := exists_lt_mem h ht₀
  have hDo : IsOpen (I ∩ Iio t₀) := h.label.interval_open.inter isOpen_Iio
  have hDc : (I ∩ Iio t₀).OrdConnected := h.label.interval_connected.inter ordConnected_Iio
  have hqc : ContinuousOn (fun t => a t / A t) (I ∩ Iio t₀) :=
    (hK.speed_smooth.continuousOn.mono inter_subset_left).div
      (hK.pairing_smooth.continuousOn.mono inter_subset_left) fun t ht => hA t ht.1 ht.2
  have hkc : ContinuousOn (fun t => -(a t / A t)) (I ∩ Iio t₀) := hqc.neg
  refine ⟨t₀, ht₀, hA, t₁, ht₁, ht₁₀, fun u hu v hv hu₀ hv₀ => ?_, fun t ht htt₁ => ?_,
    fun x hx hsx => ?_⟩
  · exact (hqc.mono (hDc.uIcc_subset ⟨hu, hu₀⟩ ⟨hv, hv₀⟩)).intervalIntegrable
  · have htD : t ∈ I ∩ Iio t₀ := ⟨ht, mem_Iio.2 (by linarith)⟩
    have hsub : uIcc t₁ t ⊆ I ∩ Iio t₀ := hDc.uIcc_subset ⟨ht₁, ht₁₀⟩ htD
    exact intervalIntegral.integral_hasDerivAt_right ((hkc.mono hsub).intervalIntegrable)
      (hkc.stronglyMeasurableAtFilter hDo t htD) (hkc.continuousAt (hDo.mem_nhds htD))
  · have hsI : s x ∈ I := h.label.image_eq ▸ mem_image_of_mem s hx
    have hAx : A (s x) ≠ 0 := hA _ hsI (by linarith)
    have hid := pairing_mul_add_speed_mul hK hx
    field_simp
    linear_combination hid

/-- `G = 0` on the core for every regular action on the punctured solid, by the potential identity
with `k = -a/A` (`action_potential`). -/
theorem field_strength_eq_zero_on_axis (h : IsAngularFilling U Γ B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (hK : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) :
    ∀ x ∈ Γ, fderiv ℝ (strengthSq B) x (B x) = 0 := by
  obtain ⟨-, -, -, t₁, ht₁, -, -, hR, hpot⟩ := action_potential h hK
  exact field_strength_eq_zero_of_potential h ht₁ (k := fun t => -(a t / A t)) hR hpot

end Axial

end QS
