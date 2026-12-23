module

public import QS.Defs.Filling
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.AxialStrengthCurve
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Fields tangent to small leaves are tangent to the core.

`cross_field_eq_zero_of_tangent_leaves`: a field `Z`, continuous on the solid and tangent to
arbitrarily small leaves (`Z s = 0` on those leaves), is parallel to `B` on the core.

The proof uses a maximum principle and needs no flow of `Z`. Suppose `Z(x₀)` has a nonzero
part `w` orthogonal to `B(x₀)`. Take `φ(y) = ⟨w, y - x₀⟩ - M |y - x₀|²` on a small closed ball
`D` where `⟨Z, ∇φ⟩ > 0`. By the tangent cone of the axis (`axis_tangent_cone`), `φ < -M r²/2`
on the part of `∂D` near the core; small leaves miss the rest of `∂D`
(`eventually_disjoint_inside`) and come close to `x₀` (`exists_leaf_near`), where
`φ > -M r²/2`. So `φ` restricted to a small tangent leaf inside `D` has an interior maximum
`y`. Lagrange multipliers at `y` give `∇φ ∥ ∇s`, hence `⟨Z, ∇φ⟩ = 0` there, a contradiction. -/

public section

namespace QS

namespace Axial

open Set Filter Topology

open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

/-- A field continuous on the solid and tangent to arbitrarily small leaves is parallel to `B`
on the core. -/
theorem cross_field_eq_zero_of_tangent_leaves (h : IsAngularFilling U Γ B p s I) {Z : E3 → E3}
    (hZ : ContinuousOn Z U)
    (htan : ∀ t₀ ∈ I, ∃ t ∈ I, t < t₀ ∧ ∀ x ∈ leaf (U \ Γ) s t, fderiv ℝ s x (Z x) = 0) :
    ∀ x ∈ Γ, cross (Z x) (B x) = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hU : U ∈ 𝓝 x₀ := h.equilibrium.isOpen.mem_nhds (h.axis.1 hx₀)
  set b := B x₀ with hb_def
  have hb : b ≠ 0 := h.equilibrium.nonzero x₀ (h.axis.1 hx₀)
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  set Z₀ := Z x₀ with hZ₀_def
  set lam := inner ℝ Z₀ b / ‖b‖ ^ 2 with hlam_def
  set w := Z₀ - lam • b with hw_def
  have hwb : inner ℝ b w = 0 := by
    rw [hw_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm, hlam_def, div_mul_cancel₀ _ hbn, sub_self]
  have hw : w ≠ 0 := by
    intro hw0
    apply hne
    rw [show Z₀ = lam • b from sub_eq_zero.1 hw0, cross_smul_left', cross_self_eq_zero,
      smul_zero]
  have hc₀ : inner ℝ Z₀ w = ‖w‖ ^ 2 := by
    have hZw : Z₀ = w + lam • b := by rw [hw_def]; abel
    conv_lhs => rw [hZw]
    rw [inner_add_left, real_inner_smul_left, hwb, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  set c₀ := inner ℝ Z₀ w with hc₀_def
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact pow_pos (norm_pos_iff.2 hw) 2
  set Zmax := ‖Z₀‖ + 1 with hZmax_def
  have hZmax : 0 < Zmax := by positivity
  -- a ball where `⟨Z, w⟩ > c₀/2` and `|Z| < Zmax`
  have hZc : ContinuousAt Z x₀ := hZ.continuousAt hU
  have hev : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ c₀ / 2 < inner ℝ (Z y) w ∧ ‖Z y‖ < Zmax := by
    refine Filter.Eventually.and (show ∀ᶠ y in 𝓝 x₀, y ∈ U from hU) (Eventually.and ?_ ?_)
    · exact (hZc.inner continuousAt_const).eventually (lt_mem_nhds (half_lt_self hc₀pos))
    · exact hZc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.eventually_nhds_iff.1 hev
  -- the tangent cone of the core at `x₀` in the direction `w`
  set ε := c₀ / (32 * Zmax) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨r₁, hr₁, hcone⟩ := axis_tangent_cone h.axis hx₀ hwb hε
  set r := min ρ₀ r₁ / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrρ : r < ρ₀ := by
    have := min_le_left ρ₀ r₁; rw [hr_def]; linarith
  have hrr₁ : r < r₁ := by
    have := min_le_right ρ₀ r₁; rw [hr_def]; linarith
  set M := c₀ / (8 * r * Zmax) with hM_def
  have hM : 0 < M := by positivity
  have hMr : M * r ^ 2 / 2 = 2 * (ε * r) := by
    rw [hM_def, hε_def]; field_simp; ring
  have hMZ : 2 * M * r * Zmax = c₀ / 4 := by
    rw [hM_def]; field_simp; ring
  -- the part of the sphere where `φ` could be large misses the core
  set Kc := Metric.sphere x₀ r ∩ {y | M * r ^ 2 / 2 ≤ inner ℝ w (y - x₀)} with hKc_def
  have hKc : IsCompact Kc :=
    (isCompact_sphere x₀ r).inter_right
      (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
  have hKcΓ : Disjoint Kc Γ := by
    rw [disjoint_left]
    rintro y ⟨hys, hyw⟩ hyΓ
    have hyr : ‖y - x₀‖ = r := mem_sphere_iff_norm.1 hys
    have hc := hcone y hyΓ (by rw [hyr]; exact hrr₁)
    rw [hyr, real_inner_comm] at hc
    have h1 : inner ℝ w (y - x₀) ≤ ε * r := (le_abs_self _).trans hc
    simp only [mem_ofPred_eq] at hyw
    nlinarith
  obtain ⟨t₂, ht₂, hdisj⟩ := eventually_disjoint_inside h hKc hKcΓ
  -- leaf points close to `x₀`
  set δ := min (r / 2) (M * r ^ 2 / (8 * (‖w‖ + 1))) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hr) (by positivity)
  have hδ1 : δ ≤ r / 2 := min_le_left _ _
  have hδ2 : δ ≤ M * r ^ 2 / (8 * (‖w‖ + 1)) := min_le_right _ _
  obtain ⟨t₃, ht₃, hnear⟩ := exists_leaf_near h hx₀ hδ
  have ht₄ : min t₂ t₃ ∈ I := by
    rcases min_choice t₂ t₃ with hm | hm <;> rw [hm]
    · exact ht₂
    · exact ht₃
  obtain ⟨t, ht, htt₄, htanS⟩ := htan _ ht₄
  obtain ⟨z, hzS, hzx⟩ := hnear t ht (htt₄.le.trans (min_le_right _ _))
  have hdisjt := hdisj t ht (htt₄.le.trans (min_le_left _ _))
  -- the test function and its maximum on the leaf inside the closed ball
  set φ : E3 → ℝ := fun y => inner ℝ w (y - x₀) - M * ‖y - x₀‖ ^ 2 with hφ_def
  have hφcd : ContDiff ℝ 1 φ :=
    (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  set Q := leaf (U \ Γ) s t ∩ Metric.closedBall x₀ r with hQ_def
  have hQ : IsCompact Q := (h.label.compact t ht).inter_right Metric.isClosed_closedBall
  have hzd : ‖z - x₀‖ < δ := by rwa [← dist_eq_norm]
  have hzQ : z ∈ Q := ⟨hzS, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
  obtain ⟨y, hyQ, hmax⟩ := hQ.exists_isMaxOn ⟨z, hzQ⟩ hφcd.continuous.continuousOn
  have hφz : -(M * r ^ 2 / 2) < φ z := by
    have h1 : -(‖w‖ * ‖z - x₀‖) ≤ inner ℝ w (z - x₀) := by
      have := abs_real_inner_le_norm w (z - x₀)
      linarith [neg_abs_le (inner ℝ w (z - x₀))]
    have h2 : (‖w‖ + 1) * δ ≤ M * r ^ 2 / 8 := by
      have hpos : 0 < 8 * (‖w‖ + 1) := by positivity
      have := (le_div_iff₀ hpos).1 hδ2
      linarith
    have h3 : ‖w‖ * ‖z - x₀‖ ≤ (‖w‖ + 1) * δ := by
      have : ‖w‖ * ‖z - x₀‖ ≤ (‖w‖ + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      exact this.trans (mul_le_mul_of_nonneg_left hzd.le (by positivity))
    have h4 : M * ‖z - x₀‖ ^ 2 ≤ M * r ^ 2 / 4 := by
      have hz2 : ‖z - x₀‖ ^ 2 ≤ (r / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hzd.le.trans hδ1) 2
      nlinarith
    have hMr2 : 0 < M * r ^ 2 := by positivity
    simp only [hφ_def]
    linarith
  have hyφ : φ z ≤ φ y := hmax hzQ
  have hyb : ‖y - x₀‖ ≤ r := by
    have := hyQ.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  -- the maximum is attained inside the ball
  have hy_int : ‖y - x₀‖ < r := by
    refine lt_of_le_of_ne hyb fun hyr => ?_
    have hyK : y ∉ Kc := fun hyK => disjoint_left.1 hdisjt hyK (leaf_subset_inside hyQ.1)
    have hyw : inner ℝ w (y - x₀) < M * r ^ 2 / 2 := by
      by_contra hcon
      exact hyK ⟨mem_sphere_iff_norm.2 hyr, not_lt.1 hcon⟩
    have : φ y < -(M * r ^ 2 / 2) := by
      simp only [hφ_def]; rw [hyr]; linarith
    linarith
  have hyV : y ∈ U \ Γ := hyQ.1.1
  have hys : s y = t := hyQ.1.2
  obtain ⟨-, hZw, hZn⟩ := hρ₀b (show dist y x₀ < ρ₀ by rw [dist_eq_norm]; linarith)
  -- local maximum on the level set
  have hloc : IsLocalMaxOn φ {x | s x = s y} y := by
    have hnhd : (U \ Γ) ∩ Metric.ball x₀ r ∈ 𝓝 y :=
      (h.label.isOpen.inter Metric.isOpen_ball).mem_nhds
        ⟨hyV, by rw [Metric.mem_ball, dist_eq_norm]; exact hy_int⟩
    apply Filter.mem_of_superset (inter_mem_nhdsWithin _ hnhd)
    rintro x ⟨hxs, hxV, hxb⟩
    exact hmax ⟨⟨hxV, hxs.trans hys⟩, Metric.ball_subset_closedBall hxb⟩
  -- Lagrange multipliers
  have hs_strict : HasStrictFDerivAt s (fderiv ℝ s y) y :=
    (h.label.smooth.contDiffAt (h.label.isOpen.mem_nhds hyV)).hasStrictFDerivAt_fderiv (by simp)
  have hφd := ((innerSL ℝ w).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).sub
    (((hasFDerivAt_id y).sub_const x₀).norm_sq.const_mul M)
  have hφs := hφcd.contDiffAt.hasStrictFDerivAt hφd one_ne_zero
  obtain ⟨a', b', hab, hcomb⟩ :=
    IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inr hloc) hs_strict hφs
  have happ := congrArg (fun L : E3 →L[ℝ] ℝ => L (Z y)) hcomb
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, zero_apply, smul_eq_mul, innerSL_apply_apply, id_eq] at happ
  rw [htanS y hyQ.1, mul_zero, zero_add] at happ
  -- the derivative of `φ` along `Z` is positive at `y`
  have hpos : 0 < inner ℝ w (Z y) - M * (2 * inner ℝ (y - x₀) (Z y)) := by
    have h1 : inner ℝ (y - x₀) (Z y) ≤ ‖y - x₀‖ * ‖Z y‖ := real_inner_le_norm _ _
    have h2 : ‖y - x₀‖ * ‖Z y‖ ≤ r * Zmax :=
      mul_le_mul hyb hZn.le (norm_nonneg _) hr.le
    rw [real_inner_comm] at hZw
    have h3 : M * (2 * inner ℝ (y - x₀) (Z y)) ≤ c₀ / 4 := by
      rw [← hMZ]
      calc M * (2 * inner ℝ (y - x₀) (Z y)) = (2 * M) * inner ℝ (y - x₀) (Z y) := by ring
        _ ≤ (2 * M) * (r * Zmax) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = 2 * M * r * Zmax := by ring
    linarith
  simp only [ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat] at happ
  have hb0 : b' = 0 := by
    rcases mul_eq_zero.1 happ with hb | hb
    · exact hb
    · exfalso; linarith
  rw [hb0, zero_smul, add_zero] at hcomb
  have ha0 : a' ≠ 0 := fun ha => hab (Prod.mk_eq_zero.2 ⟨ha, hb0⟩)
  have hds : fderiv ℝ s y = 0 := (smul_eq_zero.1 hcomb).resolve_left ha0
  apply h.label.regular y hyV
  simp [gradient, hds]

/-- Moving from `y` along a direction where the derivative is positive increases `g`. -/
theorem eventually_lt_add_smul {g : E3 → ℝ} {y u : E3} (hg : DifferentiableAt ℝ g y)
    (hpos : 0 < fderiv ℝ g y u) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g y < g (y + ε • u) := by
  have hline : HasDerivAt (fun r : ℝ => y + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
  have hφ : HasDerivAt (fun r : ℝ => g (y + r • u)) (fderiv ℝ g y u) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope.1 hφ
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), 0 < slope (fun r : ℝ => g (y + r • u)) 0 r :=
    hslope.eventually (lt_mem_nhds hpos)
  have hev' : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < slope (fun r : ℝ => g (y + r • u)) 0 r :=
    hev.filter_mono (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun r hr => ne_of_gt hr))
  filter_upwards [hev', self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  rw [slope_def_field, sub_zero] at hr
  simp only [zero_smul, add_zero] at hr
  have := (div_pos_iff_of_pos_right hr0).1 hr
  linarith

/-- Points `y + ε u` lie in a given neighbourhood of `y` for all small `ε > 0`. -/
theorem eventually_add_smul_mem {y u : E3} {O : Set E3} (hO : O ∈ 𝓝 y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), y + ε • u ∈ O := by
  have hc : Tendsto (fun r : ℝ => y + r • u) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun r : ℝ => y + r • u) := by fun_prop
    simpa using this.tendsto 0
  exact (hc.mono_left nhdsWithin_le_nhds).eventually hO

/-- **Two signs on small leaves.** If `Z` is continuous on the solid and `Z(x₀)` is not parallel
to `B(x₀)` at a core point, then every sufficiently small leaf has a point near `x₀` where `Z`
points strictly outward (`Z s > 0`). Applied to `-Z` it gives a point where `Z s < 0`.

Proof: maximize `φ(y) = ⟨w, y - x₀⟩ - M |y - x₀|²` over `inside t ∩ D` for a small closed ball
`D`. The maximum is not on `∂D` (tangent cone of the axis), not in the interior of `inside t`
(there `⟨Z, ∇φ⟩ > 0` lets `φ` increase along `Z`), so it lies on the leaf; there moving along
`Z - ε₀ ∇s` would enter `inside t` and increase `φ` unless `Z s > 0`. -/
theorem exists_leaf_fderiv_pos (h : IsAngularFilling U Γ B p s I) {Z : E3 → E3}
    (hZ : ContinuousOn Z U) {x₀ : E3} (hx₀ : x₀ ∈ Γ) (hne : cross (Z x₀) (B x₀) ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → ∃ y ∈ leaf (U \ Γ) s t, dist y x₀ < ρ ∧ 0 < fderiv ℝ s y (Z y) := by
  have hU : U ∈ 𝓝 x₀ := h.equilibrium.isOpen.mem_nhds (h.axis.1 hx₀)
  set b := B x₀ with hb_def
  have hb : b ≠ 0 := h.equilibrium.nonzero x₀ (h.axis.1 hx₀)
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  set Z₀ := Z x₀ with hZ₀_def
  set lam := inner ℝ Z₀ b / ‖b‖ ^ 2 with hlam_def
  set w := Z₀ - lam • b with hw_def
  have hwb : inner ℝ b w = 0 := by
    rw [hw_def, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm, hlam_def, div_mul_cancel₀ _ hbn, sub_self]
  have hw : w ≠ 0 := by
    intro hw0
    apply hne
    rw [show Z₀ = lam • b from sub_eq_zero.1 hw0, cross_smul_left', cross_self_eq_zero,
      smul_zero]
  have hc₀ : inner ℝ Z₀ w = ‖w‖ ^ 2 := by
    have hZw : Z₀ = w + lam • b := by rw [hw_def]; abel
    conv_lhs => rw [hZw]
    rw [inner_add_left, real_inner_smul_left, hwb, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  set c₀ := inner ℝ Z₀ w with hc₀_def
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact pow_pos (norm_pos_iff.2 hw) 2
  set Zmax := ‖Z₀‖ + 1 with hZmax_def
  have hZmax : 0 < Zmax := by positivity
  have hZc : ContinuousAt Z x₀ := hZ.continuousAt hU
  have hev : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ c₀ / 2 < inner ℝ (Z y) w ∧ ‖Z y‖ < Zmax := by
    refine Filter.Eventually.and (show ∀ᶠ y in 𝓝 x₀, y ∈ U from hU) (Eventually.and ?_ ?_)
    · exact (hZc.inner continuousAt_const).eventually (lt_mem_nhds (half_lt_self hc₀pos))
    · exact hZc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := c₀ / (32 * Zmax) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨r₁, hr₁, hcone⟩ := axis_tangent_cone h.axis hx₀ hwb hε
  set r := min (min ρ₀ r₁) ρ / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrρ₀ : r < ρ₀ := by
    have := min_le_left (min ρ₀ r₁) ρ; have := min_le_left ρ₀ r₁; rw [hr_def]; linarith
  have hrr₁ : r < r₁ := by
    have := min_le_left (min ρ₀ r₁) ρ; have := min_le_right ρ₀ r₁; rw [hr_def]; linarith
  have hrρ : r < ρ := by
    have := min_le_right (min ρ₀ r₁) ρ; rw [hr_def]; linarith
  set M := c₀ / (8 * r * Zmax) with hM_def
  have hM : 0 < M := by positivity
  have hMr : M * r ^ 2 / 2 = 2 * (ε * r) := by
    rw [hM_def, hε_def]; field_simp; ring
  have hMZ : 2 * M * r * Zmax = c₀ / 4 := by
    rw [hM_def]; field_simp; ring
  set Kc := Metric.sphere x₀ r ∩ {y | M * r ^ 2 / 2 ≤ inner ℝ w (y - x₀)} with hKc_def
  have hKc : IsCompact Kc :=
    (isCompact_sphere x₀ r).inter_right
      (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
  have hKcΓ : Disjoint Kc Γ := by
    rw [disjoint_left]
    rintro y ⟨hys, hyw⟩ hyΓ
    have hyr : ‖y - x₀‖ = r := mem_sphere_iff_norm.1 hys
    have hc := hcone y hyΓ (by rw [hyr]; exact hrr₁)
    rw [hyr, real_inner_comm] at hc
    have h1 : inner ℝ w (y - x₀) ≤ ε * r := (le_abs_self _).trans hc
    simp only [mem_ofPred_eq] at hyw
    nlinarith
  obtain ⟨t₂, ht₂, hdisj⟩ := eventually_disjoint_inside h hKc hKcΓ
  refine ⟨t₂, ht₂, fun t ht htt₂ => ?_⟩
  have hdisjt := hdisj t ht htt₂
  set φ : E3 → ℝ := fun y => inner ℝ w (y - x₀) - M * ‖y - x₀‖ ^ 2 with hφ_def
  have hφcd : ContDiff ℝ 1 φ :=
    (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  set R := inside U Γ s t ∩ Metric.closedBall x₀ r with hR_def
  have hRc : IsCompact R := (h.enclosed t ht).1.inter_right Metric.isClosed_closedBall
  have hx₀R : x₀ ∈ R := ⟨Or.inl hx₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y, hyR, hmax⟩ := hRc.exists_isMaxOn ⟨x₀, hx₀R⟩ hφcd.continuous.continuousOn
  have hφx₀ : φ x₀ = 0 := by simp [hφ_def]
  have hyφ : φ x₀ ≤ φ y := hmax hx₀R
  have hyb : ‖y - x₀‖ ≤ r := by
    have := hyR.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hy_int : ‖y - x₀‖ < r := by
    refine lt_of_le_of_ne hyb fun hyr => ?_
    have hyK : y ∉ Kc := fun hyK => disjoint_left.1 hdisjt hyK hyR.1
    have hyw : inner ℝ w (y - x₀) < M * r ^ 2 / 2 := by
      by_contra hcon
      exact hyK ⟨mem_sphere_iff_norm.2 hyr, not_lt.1 hcon⟩
    have : φ y < -(M * r ^ 2 / 2) := by
      simp only [hφ_def]; rw [hyr]; linarith
    have hMr2 : 0 < M * r ^ 2 := by positivity
    linarith
  obtain ⟨-, hZw, hZn⟩ := hρ₀b (show dist y x₀ < ρ₀ by rw [dist_eq_norm]; linarith)
  -- the derivative of `φ` along `Z` at `y`
  have hφd : HasFDerivAt φ ((innerSL ℝ w).comp (ContinuousLinearMap.id ℝ E3) -
      M • (2 • (innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ E3))) y :=
    ((innerSL ℝ w).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).sub
      (((hasFDerivAt_id y).sub_const x₀).norm_sq.const_mul M)
  have hφdiff : DifferentiableAt ℝ φ y := hφd.differentiableAt
  have hdφ : ∀ v, fderiv ℝ φ y v = inner ℝ w v - M * (2 * inner ℝ (y - x₀) v) := by
    intro v
    rw [hφd.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.id_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
  have hpos : 0 < fderiv ℝ φ y (Z y) := by
    rw [hdφ]
    have h1 : inner ℝ (y - x₀) (Z y) ≤ ‖y - x₀‖ * ‖Z y‖ := real_inner_le_norm _ _
    have h2 : ‖y - x₀‖ * ‖Z y‖ ≤ r * Zmax :=
      mul_le_mul hyb hZn.le (norm_nonneg _) hr.le
    rw [real_inner_comm] at hZw
    have h3 : M * (2 * inner ℝ (y - x₀) (Z y)) ≤ c₀ / 4 := by
      rw [← hMZ]
      calc M * (2 * inner ℝ (y - x₀) (Z y)) = (2 * M) * inner ℝ (y - x₀) (Z y) := by ring
        _ ≤ (2 * M) * (r * Zmax) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = 2 * M * r * Zmax := by ring
    linarith
  -- an open neighbourhood of `y` inside the ball
  have hball : Metric.ball x₀ r ∈ 𝓝 y :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_eq_norm]; exact hy_int)
  -- the maximum is not interior to `inside t`
  have hnint : y ∉ interior (inside U Γ s t) := by
    intro hyi
    have hO : interior (inside U Γ s t) ∩ Metric.ball x₀ r ∈ 𝓝 y :=
      Filter.inter_mem (isOpen_interior.mem_nhds hyi) hball
    obtain ⟨e, hlt, hmem⟩ :=
      ((eventually_lt_add_smul hφdiff hpos).and (eventually_add_smul_mem hO)).exists
    have := hmax ⟨interior_subset hmem.1, Metric.ball_subset_closedBall hmem.2⟩
    simp only [mem_ofPred_eq] at this
    linarith
  have hyleaf : y ∈ leaf (U \ Γ) s t :=
    frontier_inside_subset h ht ⟨subset_closure hyR.1, hnint⟩
  refine ⟨y, hyleaf, by rw [dist_eq_norm]; linarith, ?_⟩
  -- on the leaf, `Z` must point outward
  by_contra hle
  rw [not_lt] at hle
  have hyV : y ∈ U \ Γ := hyleaf.1
  have hsd : DifferentiableAt ℝ s y :=
    (h.label.smooth.contDiffAt (h.label.isOpen.mem_nhds hyV)).differentiableAt (by simp)
  set g := gradient s y with hg_def
  have hg : g ≠ 0 := h.label.regular y hyV
  have hgpos : 0 < fderiv ℝ s y g := by
    rw [fderiv_eq_inner_gradient, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hg) 2
  -- a small inward tilt keeps `φ` increasing
  have htilt : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < fderiv ℝ φ y (Z y - e • g) := by
    have hc : Continuous (fun e : ℝ => fderiv ℝ φ y (Z y - e • g)) := by fun_prop
    exact hc.continuousAt.eventually
      (lt_mem_nhds (show 0 < (fun e : ℝ => fderiv ℝ φ y (Z y - e • g)) 0 by simpa using hpos))
  obtain ⟨e₀, hφe, he₀⟩ := ((htilt.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioi 0)).exists
  have he₀' : 0 < e₀ := he₀
  set u := Z y - e₀ • g with hu_def
  have hsu : fderiv ℝ s y u < 0 := by
    rw [hu_def, map_sub, map_smul, smul_eq_mul]
    nlinarith
  have hsneg : 0 < fderiv ℝ (fun x => -s x) y u := by
    have e : fderiv ℝ (fun x => -s x) y = -fderiv ℝ s y := hsd.hasFDerivAt.neg.fderiv
    rw [e, neg_apply]; linarith
  have hO : (U \ Γ) ∩ Metric.ball x₀ r ∈ 𝓝 y :=
    Filter.inter_mem (h.label.isOpen.mem_nhds hyV) hball
  obtain ⟨e, ⟨hφlt, hslt⟩, hmem⟩ :=
    (((eventually_lt_add_smul hφdiff hφe).and
      (eventually_lt_add_smul hsd.neg hsneg)).and (eventually_add_smul_mem hO)).exists
  have hin : y + e • u ∈ R := by
    refine ⟨Or.inr ⟨hmem.1, ?_⟩, Metric.ball_subset_closedBall hmem.2⟩
    have : s (y + e • u) < s y := by simpa using hslt
    rw [hyleaf.2] at this
    exact this.le
  have := hmax hin
  simp only [mem_ofPred_eq] at this
  linarith

end Axial

end QS
