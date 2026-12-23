module

public import QS.Lib.InvariantFlow
public import QS.Defs.NestedEquilibrium
public import QS.Proofs.NestedRegion
public import QS.Proofs.JointBoozerFrame
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.AddCircle.Real

/-! # The flow of the field in the time of the magnetic one-form (step B1)

Write `F = |B|²` and `Y = B/F`, so that `B · Y = 1`. A trajectory of a field
tangent to the flux surfaces stays on the axis or on one compact flux
surface: the set of times at which it is on a given surface is open and
closed. So `Y` and `B` have complete analytic flows on the solid. The flow
of `Y` is denoted `φ (τ, x) = Φ_τ x` throughout. A point that returns under
either flow lies on a closed field line.
-/

@[expose] public section

namespace QS.OpenLine

open Set Filter Topology SmoothFlow
open scoped ContDiff

variable {U Γ : Set E3} {B W : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}

/-- The squared field strength `F = |B|²`. -/
noncomputable def F (B : E3 → E3) (x : E3) : ℝ := ‖B x‖ ^ 2

/-- The field `Y = B/|B|²`, normalized so that the magnetic one-form `B · dx`
takes the value one on it. -/
noncomputable def Y (B : E3 → E3) (x : E3) : E3 := (F B x)⁻¹ • B x

/-- `F > 0` where the field does not vanish. -/
theorem F_pos {x : E3} (h : B x ≠ 0) : 0 < F B x := pow_pos (norm_pos_iff.mpr h) _

/-- `Y` is the frame field with Boozer values `(1, 0)`, for any label. -/
theorem Y_eq_frame (B : E3 → E3) (s : E3 → ℝ) :
    Y B = JointBoozer.frameField B s 1 0 := by
  funext x
  simp [Y, F, JointBoozer.frameField]

/-- `F = |B|²` is analytic where the field is. -/
theorem F_analytic (hb : AnalyticOnNhd ℝ B U) : AnalyticOnNhd ℝ (F B) U :=
  fun x hx => (((hb x hx).contDiffAt (n := ω)).norm_sq ℝ).analyticAt

/-- `Y = B/|B|²` is analytic where the field is analytic and not zero. -/
theorem Y_analytic (hb : AnalyticOnNhd ℝ B U) (hn : ∀ x ∈ U, B x ≠ 0) :
    AnalyticOnNhd ℝ (Y B) U :=
  fun x hx => ((F_analytic hb _ hx).inv (F_pos (hn x hx)).ne').smul (hb x hx)

private theorem solution_leaf (h : IsNestedEquilibrium U Γ B p s)
    (hw : ∀ x ∈ U \ Γ, fderiv ℝ s x (W x) = 0)
    {γ : ℝ → E3} {T : ℝ} (hd : IsSolIcc W U T γ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hm : γ t ∈ U \ Γ) : ∀ r ∈ Icc 0 T, γ r ∈ leaf (U \ Γ) s (s (γ t)) := by
  let L := leaf (U \ Γ) s (s (γ t))
  have hc : IsClosed L := (h.label.compact _ ⟨_, hm, rfl⟩).isClosed
  have he (r) (hr : r ∈ Icc 0 T) : ∀ᶠ u in 𝓝[Icc 0 T] r, γ r ∈ L ↔ γ u ∈ L := by
    have hcont := (hd r hr).1.continuousWithinAt
    by_cases hL : γ r ∈ L
    · have hnear := hcont.preimage_mem_nhdsWithin ((Analytic.isOpen_regular h).mem_nhds hL.1)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp hnear
      let S := Metric.ball r ε ∩ Icc 0 T
      have hd' : ∀ z ∈ S, HasDerivWithinAt (s ∘ γ) ((fun _ => (0 : ℝ)) z) S z := by
        intro z hz
        have hreg := hb hz
        have hf := (h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hreg)).differentiableAt
          (by simp)
        rw [← hw _ hreg]
        exact hf.hasFDerivAt.comp_hasDerivWithinAt z ((hd z hz.2).1.mono inter_subset_right)
      filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds r hε)] with u hu
      have hcu := ((convex_ball r ε).inter (convex_Icc 0 T)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd' (C := 0) (by simp) ⟨Metric.mem_ball_self hε, hr⟩ ⟨hu.2, hu.1⟩
      have eq : s (γ u) = s (γ r) := by simpa [sub_eq_zero] using hcu
      exact iff_of_true hL ⟨hb ⟨hu.2, hu.1⟩, eq.trans hL.2⟩
    · filter_upwards [hcont.preimage_mem_nhdsWithin (hc.isOpen_compl.mem_nhds hL)] with u hu
      exact iff_of_false hL hu
  intro r hr
  exact (isPreconnected_Icc.induction₂ (fun a b => γ a ∈ L ↔ γ b ∈ L)
    he (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht hr).mp ⟨hm, rfl⟩

private theorem traps_fiber (h : IsNestedEquilibrium U Γ B p s)
    (hw : ∀ x ∈ U \ Γ, fderiv ℝ s x (W x) = 0) (t : ℝ) :
    Traps W U Γ ∧ Traps W U (leaf (U \ Γ) s t) := by
  constructor
  · intro γ T h0 hd r hr
    by_contra hn
    have h' := solution_leaf h hw hd hr ⟨(hd r hr).2, hn⟩ 0 ⟨le_rfl, hr.1.trans hr.2⟩
    exact h'.1.2 h0
  · intro γ T h0 hd r hr
    rw [← h0.2]
    exact solution_leaf h hw hd ⟨le_rfl, hr.1.trans hr.2⟩ h0.1 r hr

/-- Step B1. An analytic field on the solid that is tangent to the flux
surfaces off the axis has a complete analytic flow. -/
theorem exists_flow (h : IsNestedEquilibrium U Γ B p s)
    (ha : AnalyticOnNhd ℝ W U) (hw : ∀ x ∈ U \ Γ, fderiv ℝ s x (W x) = 0) :
    ∃ φ, AnalyticFlow W U φ := by
  refine exists_analyticFlow h.equilibrium.isOpen ha fun x hx => ?_
  have h₁ := traps_fiber h hw (s x)
  have h₂ := traps_fiber h (W := -W) (by intro y hy; simp [hw _ hy]) (s x)
  by_cases hm : x ∈ Γ
  · exact ⟨Γ, Analytic.isCompact_axis h.axis, h.axis.1, hm, h₁.1, h₂.1⟩
  · exact ⟨leaf (U \ Γ) s (s x), h.label.compact _ ⟨x, ⟨hx, hm⟩, rfl⟩,
      fun _ hy => hy.1.1, ⟨⟨hx, hm⟩, rfl⟩, h₁.2, h₂.2⟩

/-- The label is constant along the field. -/
theorem ds_B (h : IsNestedEquilibrium U Γ B p s) {x : E3} (hx : x ∈ U \ Γ) :
    fderiv ℝ s x (B x) = 0 := by
  rw [fderiv_eq_inner_gradient, real_inner_comm, h.label.tangent _ hx]

/-- The label is constant along `Y`. -/
theorem ds_Y (h : IsNestedEquilibrium U Γ B p s) {x : E3} (hx : x ∈ U \ Γ) :
    fderiv ℝ s x (Y B x) = 0 := by simp [Y, ds_B h hx]

/-- Step B1. The field `Y = B/|B|²` has a complete analytic flow on the solid. -/
theorem exists_Y_flow (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U) :
    ∃ φ, AnalyticFlow (Y B) U φ :=
  exists_flow h (Y_analytic hb h.nonzero) (fun _ => ds_Y h)

/-- A flow of a field tangent to the flux surfaces maps each surface to itself. -/
theorem flow_leaf (h : IsNestedEquilibrium U Γ B p s)
    (hw : ∀ x ∈ U \ Γ, fderiv ℝ s x (W x) = 0) (hf : AnalyticFlow W U φ)
    {t : ℝ} {x : E3} (hx : x ∈ leaf (U \ Γ) s t) (r : ℝ) :
    φ (r, x) ∈ leaf (U \ Γ) s t := by
  have h₁ := traps_fiber h hw t
  have hx' : φ (0, x) ∈ leaf (U \ Γ) s t := by rwa [hf.zero hx.1.1]
  rcases le_total 0 r with hr | hr
  · exact h₁.2 (γ := fun u => φ (u, x)) (T := r) hx'
      (fun u _ => ⟨(hf.deriv hx.1.1 u).hasDerivWithinAt, hf.mem hx.1.1 u⟩) r ⟨hr, le_rfl⟩
  · have h₂ := traps_fiber h (W := -W) (by intro y hy; simp [hw _ hy]) t
    have hv : IsSolIcc (-W) U (-r) (fun u => φ (-u, x)) := by
      intro u _
      refine ⟨HasDerivAt.hasDerivWithinAt ?_, hf.mem hx.1.1 (-u)⟩
      simpa [Function.comp_def] using (hf.deriv hx.1.1 (-u)).scomp u (hasDerivAt_neg u)
    simpa using h₂.2 (by simpa using hx' : φ (-0, x) ∈ leaf (U \ Γ) s t)
      hv (-r) ⟨neg_nonneg.mpr hr, le_rfl⟩

/-- The flow of `Y` maps each flux surface to itself. -/
theorem on_leaf (h : IsNestedEquilibrium U Γ B p s) (hf : AnalyticFlow (Y B) U φ)
    {t : ℝ} {x : E3} (hx : x ∈ leaf (U \ Γ) s t) (r : ℝ) :
    φ (r, x) ∈ leaf (U \ Γ) s t :=
  flow_leaf h (fun _ => ds_Y h) hf hx r

/-- The derivative of a flow splits into its time part and its space part:
`Dφ(t, x)(a, v) = a W(φ_t x) + Dφ_t(x) v`. -/
theorem flow_deriv (hf : AnalyticFlow W U φ) {x : E3} (hx : x ∈ U) (t a : ℝ) (v : E3) :
    fderiv ℝ φ (t, x) (a, v) =
      a • W (φ (t, x)) + fderiv ℝ (fun y => φ (t, y)) x v := by
  have hd := (hf.analytic hx t).differentiableAt.hasFDerivAt
  have h₁ := (hd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).unique
    (hf.deriv hx t)
  have h₂ := (hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))).fderiv
  have he : fderiv ℝ (fun y => φ (t, y)) x v = fderiv ℝ φ (t, x) (0, v) := by
    simpa [Function.comp_def] using congrArg (fun L => L v) h₂
  rw [he, ← h₁, ← map_smul, ← map_add]
  simp

/-- A flow carries its own field along: `Dφ_t(x) W(x) = W(φ_t x)`. -/
theorem flow_push (hf : AnalyticFlow W U φ) {x : E3} (hx : x ∈ U) (t : ℝ) :
    fderiv ℝ (fun y => φ (t, y)) x (W x) = W (φ (t, x)) := by
  have hd : DifferentiableAt ℝ (fun y => φ (t, y)) x :=
    (hf.analytic hx t).differentiableAt.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have h0 := hf.deriv hx 0
  rw [hf.zero hx] at h0
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h0 (hf.zero hx).symm
  have h' : (fun y => φ (t, y)) ∘ (fun r => φ (r, x)) = fun r => φ (r+t, x) := by
    funext r
    simp [add_comm r t, hf.add hx t r]
  rw [h'] at he
  simpa using he.unique ((hf.deriv hx (0+t)).comp_add_const 0 t)

/-- A return of the flow of `Y` is a return of the flow of `B`, after the
time `∫ dτ/F` along the trajectory. -/
theorem return_B (h : IsNestedEquilibrium U Γ B p s) (hf : AnalyticFlow (Y B) U φ)
    {ψ : ℝ × E3 → E3} (hg : AnalyticFlow B U ψ) {x : E3} (hx : x ∈ U)
    {T : ℝ} (hT : 0 < T) (hr : φ (T, x) = x) : ∃ t > 0, ψ (t, x) = x := by
  let f (t : ℝ) := (F B (φ (t, x)))⁻¹
  let σ (t : ℝ) := ∫ u in (0 : ℝ)..t, f u
  have hp (t) : 0 < f t := inv_pos.mpr (F_pos (h.nonzero _ (hf.mem hx t)))
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((F_analytic hg.field _ (hf.mem hx t)).continuousAt.comp
      (f := fun u => φ (u, x)) (hf.deriv hx t).continuousAt).inv₀ (F_pos (h.nonzero _ (hf.mem hx t))).ne'
  have hd (t) : HasDerivAt σ (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let g (t : ℝ) := ψ (-σ t, φ (t, x))
  have hz (t) : HasDerivAt g 0 t := by
    have H := (hg.analytic (hf.mem hx t) (-σ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hd t).neg.prodMk (hf.deriv hx t))
    rw [flow_deriv hg (hf.mem hx t), Y, map_smul, flow_push hg (hf.mem hx t)] at H
    simpa [f, neg_smul, Function.comp_def, g] using! H
  have he := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv)
    T 0
  have he' : ψ (-σ T, x) = x := by simpa [g, hr, hf.zero hx, σ, hg.zero hx] using he
  refine ⟨σ T, intervalIntegral.integral_pos hT hc.continuousOn (fun t _ => (hp t).le)
    ⟨0, left_mem_Icc.mpr hT.le, hp 0⟩, ?_⟩
  have h' := hg.add hx (σ T) (-σ T)
  rwa [add_neg_cancel, hg.zero hx, he', eq_comm] at h'

/-- A point that returns under the flow of `B` after a positive time lies on a closed field line. -/
theorem closed_of_return (h : IsNestedEquilibrium U Γ B p s) (hg : AnalyticFlow B U φ)
    {x : E3} (hx : x ∈ U) {T : ℝ} (hT : 0 < T) (hr : φ (T, x) = x) : OnClosedLine U B x := by
  let γ (t : ℝ) := φ (t, x)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hg.deriv hx t).continuousAt
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ≠ x :=
    (hg.deriv hx 0).eventually_ne (h.nonzero _ (hg.mem hx 0))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hl (t) (ht : 0 < t) (h' : γ t = x) : ε ≤ t := by
    by_contra! hlt
    exact hb ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using hlt, ht.ne'⟩ h'
  let K := Icc ε T ∩ γ ⁻¹' {x}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨L, ⟨hL, hret⟩, hmin⟩ := hk.exists_isMinOn
    ⟨T, ⟨hl T hT hr, le_rfl⟩, hr⟩ (continuousOn_id (α := ℝ))
  have hL0 := hε.trans_le hL.1
  have hi {u v : ℝ} (hu : u ∈ Ico 0 L) (hv : v ∈ Ico 0 L) (hlt : u < v)
      (heq : γ u = γ v) : False := by
    have hr' := hg.return_of_eq hx heq.symm
    have hle : L ≤ v-u := hmin (show v-u ∈ K from
      ⟨⟨hl _ (sub_pos.mpr hlt) hr', by linarith [hu.1, hv.2, hL.2]⟩, hr'⟩)
    linarith [hu.1, hv.2]
  refine ⟨range γ, ⟨0, hg.zero hx⟩, range_subset_iff.mpr (hg.mem hx), γ, L,
    ⟨hL0, ?_, ?_, ?_, ?_⟩, rfl, fun t => (hg.deriv hx t).deriv⟩
  · intro t
    change φ (t + L, x) = φ (t, x)
    rw [hg.add hx, show φ (L, x) = x from hret]
  · exact contDiff_iff_contDiffAt.mpr fun t =>
      ((hg.analytic hx t).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).contDiffAt
  · intro u hu v hv heq
    exact le_antisymm (le_of_not_gt fun hlt => hi hv hu hlt heq.symm)
      (le_of_not_gt fun hlt => hi hu hv hlt heq)
  · intro t
    exact (hg.deriv hx t).deriv.symm ▸ h.nonzero _ (hg.mem hx t)

/-- A point that returns under the flow of `Y` after a positive time lies on a closed field line. -/
theorem closed_of_Y_return (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) {x : E3} (hx : x ∈ U)
    {T : ℝ} (hT : 0 < T) (hr : φ (T, x) = x) : OnClosedLine U B x := by
  obtain ⟨ψ, hg⟩ := exists_flow h hb (fun _ => ds_B h)
  obtain ⟨t, ht, he⟩ := return_B h hf hg hx hT hr
  exact closed_of_return h hg hx ht he

end QS.OpenLine
