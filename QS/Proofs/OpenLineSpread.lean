module

public import QS.Proofs.OpenLineVariation
public import QS.Proofs.AnalyticRigidityReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Closed lines spread (step B4)

If one point has a persistent period, every point of the solid has one.
Follow a segment from the point. By step B3 a persistent period changes by
a bounded factor per unit length. Among the points of the segment that
have a persistent period within this bound, there is a last one by
compactness and step B2, and its own analytic branch reaches further
unless it is the endpoint. Hence, if all field lines in some open set are
closed, all field lines are closed. Conversely, if one field line is not
closed, every open set contains a point whose trajectory is injective.
-/

public section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow Metric
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}

/-- The local two-sided estimate in logarithmic coordinates. -/
private theorem extend_log {x : E3} {a C : ℝ} (hp : Persistent φ x (Real.exp a))
    (hb : ∀ᶠ y in 𝓝 x, ∀ T : E3 → ℝ, DifferentiableAt ℝ T y → 0 < T y →
      (∀ᶠ z in 𝓝 y, φ (T z,z) = z) → ‖fderiv ℝ (Real.log ∘ T) y‖ ≤ C) :
    ∀ᶠ y in 𝓝 x, ∃ b, Persistent φ y (Real.exp b) ∧ |b - a| ≤ C * ‖y - x‖ := by
  obtain ⟨T, ha, he, ht⟩ := hp.branch
  have hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (Real.log ∘ T) y ∧
      ‖fderiv ℝ (Real.log ∘ T) y‖ ≤ C := by
    filter_upwards [hb, ha.eventually_analyticAt, eventually_eventually_nhds.mpr ht] with y hy hty h
    have hpos := h.self_of_nhds.1
    exact ⟨(Real.differentiableAt_log hpos.ne').comp y hty.differentiableAt,
      hy T hty.differentiableAt hpos (h.mono fun _ hz => hz.returns)⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [ht, ball_mem_nhds x hε] with y hy hxy
  refine ⟨Real.log (T y), by rwa [Real.exp_log hy.1], ?_⟩
  have H := (convex_ball x ε).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hε' hz).1) (fun z hz => (hε' hz).2) (mem_ball_self hε) hxy
  simpa [he, Real.norm_eq_abs] using H

/-- A compactness argument for continuation on one segment. -/
private theorem continue_segment (hf : AnalyticFlow (Y B) U φ) (hn : ∀ x ∈ U, B x ≠ 0)
    {x y : E3} {a C : ℝ} (hC : 0 < C) (hp : Persistent φ x (Real.exp a))
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, x + r • (y - x) ∈ U)
    (he : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b, Persistent φ (x + r • (y - x)) (Real.exp b) →
      ∀ᶠ z in 𝓝 (x + r • (y - x)), ∃ d, Persistent φ z (Real.exp d) ∧
        |d - b| ≤ C * ‖z - (x + r • (y - x))‖) : ∃ t, Persistent φ y t := by
  let f (r : ℝ) := x + r • (y - x)
  let D := C * ‖y-x‖
  let R := {z : ℝ × E3 | Persistent φ z.2 z.1}
  let g (z : ℝ × ℝ) := (Real.exp z.2, f z.1)
  let K := ((Icc (0 : ℝ) 1 ×ˢ Icc (a - D) (a + D)) ∩ (g ⁻¹' closure R)) ∩
    {z : ℝ × ℝ | |z.2 - a| ≤ D * z.1}
  have hD : 0 ≤ D := mul_nonneg hC.le (norm_nonneg _)
  have hc : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := (Real.continuous_exp.comp continuous_snd).prodMk (hc.comp continuous_fst)
  have hk : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_closure.preimage hg)).inter_right
      (isClosed_le (continuous_snd.sub continuous_const).abs (continuous_const.mul continuous_fst))
  have mem (r b : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hpr : Persistent φ (f r) (Real.exp b))
      (hb : |b-a| ≤ D*r) : (r,b) ∈ K := by
    have hba := abs_le.mp (hb.trans (mul_le_of_le_one_right hD hr.2))
    exact ⟨⟨⟨hr, ⟨by linarith [hba.1], by linarith [hba.2]⟩⟩,
      subset_closure (show g (r,b) ∈ R from hpr)⟩, hb⟩
  have h0 := mem 0 a (left_mem_Icc.mpr zero_le_one) (by simpa [f] using hp) (by simp)
  obtain ⟨⟨r,b⟩, ⟨⟨⟨hr, -⟩, hcl⟩, hb⟩, hmax⟩ := hk.exists_isMaxOn ⟨_, h0⟩ continuous_fst.continuousOn
  have hpr : Persistent φ (f r) (Real.exp b) :=
    persistent_closed hf (hm r hr) (hn _ (hm r hr)) (Real.exp_pos b) hcl
  rcases hr.2.eq_or_lt with h | h
  · exact ⟨_, by simpa [f, show r = 1 from h] using hpr⟩
  have ha := hc.continuousAt.eventually (he r hr b hpr)
  obtain ⟨u, hru, hu, d, hpd, hd⟩ :=
    ((frequently_gt_nhds r).and_eventually ((gt_mem_nhds h).and ha)).exists
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hru.le, le_of_lt hu⟩
  have hdist : ‖f u - f r‖ = (u-r) * ‖y-x‖ := by
    simp only [f, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hru)]
  change |d-b| ≤ C * ‖f u - f r‖ at hd
  rw [hdist] at hd
  change |b-a| ≤ D*r at hb
  have hda : |d-a| ≤ D*u := by
    refine (abs_sub_le d b a).trans ?_
    unfold D at hb ⊢
    linarith
  exact (hru.not_ge (hmax (mem u d hu' hpd hda))).elim

/-- If one point has a persistent period, every point of the solid has
one. The solid is connected, and persistence passes along segments. -/
theorem persistent_everywhere (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) {x : E3} {t : ℝ} (hx : x ∈ U) (hp : Persistent φ x t) :
    ∀ y ∈ U, ∃ t, Persistent φ y t := by
  let S := {y | ∃ t, Persistent φ y t}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨t, ht⟩
    obtain ⟨T, -, -, he⟩ := ht.branch
    exact he.mono fun z hz => ⟨T z, hz⟩
  apply (Analytic.connected_solid h.solid).isPreconnected.subset_of_closure_inter_subset ho ⟨x, hx, t, hp⟩
  rintro y ⟨hcl, hy⟩
  obtain ⟨C, hC, hbound⟩ := log_period_bound h hb hf hy
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hf.isOpen.mem_nhds hy) (eventually_eventually_nhds.mpr hbound))
  obtain ⟨z, hz, r, hr⟩ := mem_closure_iff_nhds.mp hcl _ (ball_mem_nhds y hε)
  have hseg : segment ℝ z y ⊆ ball y ε :=
    (convex_ball y ε).segment_subset hz (mem_ball_self hε)
  rw [segment_eq_image'] at hseg
  exact continue_segment hf h.nonzero hC (x := z) (y := y) (a := Real.log r)
    (by rwa [Real.exp_log hr.1]) (fun a ha => (hε' (hseg ⟨a, ha, rfl⟩)).1)
    (fun a ha _ hpa => extend_log hpa (hε' (hseg ⟨a, ha, rfl⟩)).2)

/-- Step B4. If every point of a nonempty open set returns, every point of
the solid, also on the axis, has a persistent period. -/
theorem closed_spread (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) {O : Set E3} (ho : IsOpen O) (hoU : O ⊆ U) (hne : O.Nonempty)
    (hper : ∀ x ∈ O, ∃ t > 0, φ (t,x) = x) : ∀ y ∈ U, ∃ t, Persistent φ y t := by
  obtain ⟨x, hx, t, hp⟩ := persistent_start hf h.nonzero ho hoU hne hper
  exact persistent_everywhere h hb hf (hoU hx) hp

/-- If some field line is not closed, every nonempty open subset of the
solid contains a point whose trajectory never returns. -/
theorem exists_injective (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hn : ∃ x ∈ U, ¬ OnClosedLine U B x)
    {O : Set E3} (ho : IsOpen O) (hoU : O ⊆ U) (hne : O.Nonempty) :
    ∃ x ∈ O, Function.Injective (fun t => φ (t,x)) := by
  by_contra! hno
  obtain ⟨x, hx, hn⟩ := hn
  obtain ⟨t, ht⟩ := closed_spread h hb hf ho hoU hne
    (fun y hy => (hf.injective_or_return (hoU hy)).resolve_left (hno y hy)) x hx
  exact hn (closed_of_Y_return h hb hf hx ht.1 ht.returns)

end QS.OpenLine
