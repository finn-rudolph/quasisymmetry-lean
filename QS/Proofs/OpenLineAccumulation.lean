module

public import QS.Proofs.OpenLineSpread
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-! # Surfaces accumulating at an interior label or at the axis (step B7)

An analytic function on the solid that vanishes on flux surfaces whose
labels accumulate vanishes identically. At an interior label this is step
A2. If the labels tend to zero, take a segment in the solid from a point
of the axis to a regular point. The label, extended by zero, is continuous
on it, so the segment meets infinitely many of the surfaces. The parameters
of these meetings accumulate in the compact segment, and the function
vanishes on the segment by the identity theorem in one variable.
-/

namespace QS.OpenLine

open Filter Set Topology Metric

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {T : Set ℝ} {g : E3 → ℝ}

private theorem zero_on_radial_segment (h : IsNestedEquilibrium U Γ B p s)
    (hg : AnalyticOnNhd ℝ g U) (hpos : ∀ t ∈ T, 0 < t) (hT : AccPt 0 (𝓟 T))
    (h0 : ∀ t ∈ T, ∀ x ∈ leaf (U \ Γ) s t, g x = 0)
    {x y : E3} (hx : x ∈ Γ) (hy : y ∈ U \ Γ) (hseg : segment ℝ x y ⊆ U) : g y = 0 := by
  let f (r : ℝ) := x + r • (y-x)
  let a := (Γᶜ.indicator s) ∘ f
  rw [segment_eq_image'] at hseg
  have hm : MapsTo f (Icc 0 1) U := fun r hr => hseg ⟨r, hr, rfl⟩
  have hc : ContinuousOn (Γᶜ.indicator s) U := fun z hz =>
    (Analytic.continuousAt_extend h hz).continuousWithinAt
  have ha : ContinuousOn a (Icc 0 1) := hc.comp
    (show Continuous f by unfold f; fun_prop).continuousOn hm
  have hI := intermediate_value_Icc zero_le_one ha
  have ha0 : a 0 = 0 := by simp [a, f, hx]
  have ha1 : a 1 = s y := by simp [a, f, hy.2]
  rw [ha0, ha1] at hI
  let Z := {r | r ∈ Icc (0 : ℝ) 1 ∧ f r ∈ U \ Γ ∧ s (f r) ∈ T}
  have hz : Z.Infinite := by
    intro hfin
    have hne : (0 : ℝ) ∉ a '' Z := by
      rintro ⟨r, ⟨-, hr, -⟩, he⟩
      simp only [a, Function.comp_apply, indicator_of_mem (mem_compl hr.2)] at he
      exact (h.label.pos _ hr).ne' he
    have ho := (hfin.image a).isClosed.isOpen_compl.mem_nhds hne
    rw [accPt_iff_frequently_nhdsNE] at hT
    have hv : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r < s y ∧ r ∉ a '' Z :=
      mem_nhdsWithin_of_mem_nhds (inter_mem (gt_mem_nhds (h.label.pos _ hy)) ho)
    obtain ⟨t, ht, hlt, hn⟩ := (hT.and_eventually hv).exists
    have hp := hpos _ ht
    have hn0 := hp.ne'
    obtain ⟨r, hr, he⟩ := hI (show t ∈ Icc 0 (s y) from ⟨hp.le, le_of_lt hlt⟩)
    have hreg : f r ∈ U \ Γ := by
      refine ⟨hm hr, fun hg => hn0 ?_⟩
      rw [← he]
      exact indicator_of_notMem (notMem_compl_iff.mpr hg) _
    apply hn
    refine ⟨r, ⟨hr, hreg, ?_⟩, he⟩
    rwa [show s (f r) = t from (indicator_of_mem (mem_compl hreg.2) s).symm.trans he]
  obtain ⟨r, hr, hp⟩ := hz.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ hz => hz.1)
  have han : AnalyticOnNhd ℝ (g ∘ f) (Icc (0 : ℝ) 1) := fun z hz =>
    (hg _ (hm hz)).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have he := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hr
    ((accPt_iff_frequently_nhdsNE.mp hp).mono (fun z hz => h0 _ hz.2.2 _ ⟨hz.2.1, rfl⟩))
    (right_mem_Icc.mpr zero_le_one)
  simpa [f] using he

/-- Step B7. An analytic function on the solid that vanishes on the flux
surfaces with labels in `T` vanishes on the solid, if `T` accumulates at an
attained label or at zero. -/
public theorem zero_of_accumulation (h : IsNestedEquilibrium U Γ B p s)
    (hg : AnalyticOnNhd ℝ g U) {t₀ : ℝ} (ht₀ : t₀ ∈ insert 0 (s '' (U \ Γ)))
    (hpos : ∀ t ∈ T, 0 < t) (hT : AccPt t₀ (𝓟 T))
    (h0 : ∀ t ∈ T, ∀ x ∈ leaf (U \ Γ) s t, g x = 0) : ∀ x ∈ U, g x = 0 := by
  suffices ∃ x ∈ U \ Γ, g =ᶠ[𝓝 x] 0 by
    obtain ⟨x, hx, he⟩ := this
    exact fun _ hy => hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (Analytic.connected_solid h.solid).isPreconnected hx.1 he hy
  rcases ht₀ with he | ht
  · subst t₀
    obtain ⟨x, hx⟩ : Γ.Nonempty := by
      obtain ⟨_, γ, _, _, hr, _⟩ := h.axis
      rw [← hr]
      exact range_nonempty γ
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp h.equilibrium.isOpen x (h.axis.1 hx)
    have hd : Dense Γᶜ := by
      obtain ⟨_, γ, _, hγ, rfl, _⟩ := h.axis
      apply Differentiable.dense_compl_range_of_finrank_lt_finrank
        (hγ.contDiff.differentiable (by simp))
      simp
    obtain ⟨y, hy, hy'⟩ := hd.exists_mem_open isOpen_ball (nonempty_ball.mpr hε : (ball x ε).Nonempty)
    have hreg : y ∈ U \ Γ := ⟨hb hy', hy⟩
    refine ⟨y, hreg, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy', (Analytic.isOpen_regular h).mem_nhds hreg] with z hz hz'
    exact zero_on_radial_segment h hg hpos hT h0 hx hz'
      (((convex_ball x ε).segment_subset (mem_ball_self hε) hz).trans hb)
  · obtain ⟨x, hx, heq⟩ := ht
    have hz := Analytic.eqOn_zero_of_accPt (Analytic.isOpen_regular h) (Analytic.isPreconnected_regular h)
      h.label.smooth h.label.regular (fun z hz => hg z hz.1) (show t₀ ∈ s '' (U \ Γ) from by
        exact ⟨x, hx, heq⟩) hT h0
    refine ⟨x, hx, ?_⟩
    filter_upwards [(Analytic.isOpen_regular h).mem_nhds hx] with z hzr using hz z hzr

end QS.OpenLine
