module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The identity theorem for accumulating levels (step A2)

Let `g` be analytic on a connected open set, and let `s` be a function
with nonzero derivative at a point `x`. If `g` vanishes on the levels of `s`
for a set of values accumulating at `s x`, then `g = 0`. On each line
through `x` transverse to the level, `s` is a local coordinate, so the
zeros of `g` accumulate at `x` and `g` vanishes on the line near `x`. These
lines cover all points near `x` outside the kernel of the derivative of `s`,
so `g = 0` near `x` by continuity.
-/

namespace QS.Analytic

open Filter Set Topology Metric

private theorem accPt_preimage {a : ℝ → ℝ} {T : Set ℝ}
    (ho : map a (𝓝 0) = 𝓝 (a 0)) (h : AccPt (a 0) (𝓟 T)) :
    ∃ᶠ r in 𝓝[≠] (0 : ℝ), a r ∈ T := by
  rw [accPt_iff_frequently_nhdsNE, frequently_iff] at h
  rw [frequently_iff]
  intro U hU
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  have ha : a '' W ∈ 𝓝 (a 0) := ho ▸ image_mem_map hW
  obtain ⟨_, ⟨hne, ⟨r, hr, rfl⟩⟩, ht⟩ := h (inter_mem_nhdsWithin _ ha)
  exact ⟨r, hsub ⟨hr, fun e => hne (congrArg a e)⟩, ht⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : E → ℝ} {D : E →L[ℝ] ℝ}
    {V : Set E} {g : E → F} {x : E} {T : Set ℝ}

/-- The one-dimensional identity theorem applies on any transverse segment. -/
private theorem segment_zero (hV : IsOpen V) (hx : x ∈ V)
    (hs : HasStrictFDerivAt s D x) (hg : AnalyticOnNhd ℝ g V)
    (hT : AccPt (s x) (𝓟 T)) (h0 : ∀ y ∈ V, s y ∈ T → g y = 0)
    {y : E} (hseg : segment ℝ x y ⊆ V) (ht : D (y - x) ≠ 0) : g y = 0 := by
  let c (r : ℝ) := x + r • (y - x)
  have hc : HasStrictDerivAt c (y - x) 0 := by
    simpa [c] using ((hasStrictDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have ha := hs.comp_hasStrictDerivAt_of_eq 0 hc (by simp [c])
  have hf := accPt_preimage (ha.map_nhds_eq ht) (by simpa [c] using hT : AccPt ((s ∘ c) 0) (𝓟 T))
  have hm : ∀ᶠ r in 𝓝[≠] (0 : ℝ), c r ∈ V :=
    (hc.hasDerivAt.continuousAt.eventually (hV.eventually_mem (by simpa [c] using hx : c 0 ∈ V))).filter_mono
      nhdsWithin_le_nhds
  have hz : ∃ᶠ r in 𝓝[≠] (0 : ℝ), (g ∘ c) r = 0 :=
    (hf.and_eventually hm).mono fun _ hr => h0 _ hr.2 hr.1
  have hgc : AnalyticOnNhd ℝ (g ∘ c) (Icc 0 1) := by
    rw [segment_eq_image'] at hseg
    intro r hr
    have hc' : AnalyticAt ℝ c r := (analyticAt_const (v := x)).add
      (analyticAt_id.smul (analyticAt_const (v := y - x)))
    exact (hg (c r) (hseg ⟨r, hr, rfl⟩)).comp hc'
  have he := hgc.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) hz (right_mem_Icc.mpr zero_le_one)
  simpa [c] using he

/-- Step A2. An analytic function that vanishes on accumulating levels of `s`
is zero on a connected open set containing a regular point of the limit
level. -/
public theorem zero_of_accumulating_levels (hV : IsOpen V) (hc : IsPreconnected V)
    (hx : x ∈ V) (hs : HasStrictFDerivAt s D x) (hr : D ≠ 0)
    (hg : AnalyticOnNhd ℝ g V) (hT : AccPt (s x) (𝓟 T))
    (h0 : ∀ y ∈ V, s y ∈ T → g y = 0) : EqOn g 0 V := by
  obtain ⟨ε, hε, hb⟩ := isOpen_iff.mp hV x hx
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hr
  have hv' : D v ≠ 0 := hv
  have hnear : ∀ᶠ a : ℝ in 𝓝[≠] 0, x + a • v ∈ ball x ε := by
    have hcont : Continuous (fun a : ℝ => x + a • v) := by fun_prop
    exact (hcont.continuousAt.eventually
      (isOpen_ball.eventually_mem (by simpa using hε : x + (0 : ℝ) • v ∈ ball x ε))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨a, ha, ha0⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hne : D (x + a • v - x) ≠ 0 := by
    rw [add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_ne_zero ha0 hv'
  have hcont : Continuous (fun y => D (y - x)) := by fun_prop
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hb ha) ?_
  filter_upwards [isOpen_ball.mem_nhds ha, hcont.continuousAt.eventually_ne hne] with y hy hdy
  exact segment_zero hV hx hs hg hT h0
    (((convex_ball x ε).segment_subset (mem_ball_self hε) hy).trans hb) hdy

end QS.Analytic
