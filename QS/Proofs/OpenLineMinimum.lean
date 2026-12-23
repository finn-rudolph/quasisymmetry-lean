module

public import QS.Proofs.OpenLineTransport
public import QS.Proofs.OpenLineTrace

/-! # The lowest point with a given strength history (step B12)

Suppose the field is not quasisymmetric on a surface with dense lines. A
point `x` of it has a trace whose closure has interior (step B10). The
points inside this surface with the strength history of `x` form a compact
set, which avoids the axis. Take one with the smallest label. Its line is
not closed, so the lines of its surface are dense (step B6), and the field
is not quasisymmetric there (step B10). So local coordinates exist at this
point (step B9), and step B11 gives a point with the same history on a
lower surface, a contradiction. Hence the rank bound makes the field
quasisymmetric on every surface with dense lines.
-/

public section

namespace QS.OpenLine

open Set SmoothFlow

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t i j : ℝ}

/-- The trace property would persist at a lowest realization of the
same strength history. -/
private theorem minimum (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U \ Γ) (ht : TraceInterior B φ i j x) :
    ∃ y ∈ U \ Γ, TraceInterior B φ i j y ∧
      ∀ z ∈ U \ Γ, (∀ k, wave B φ k z = wave B φ k y) → s y ≤ s z := by
  let H (z : E3) (k : ℝ) := wave B φ k z
  let S := {z ∈ inside U Γ s (s x) | H z = H x}
  have hk := (h.label.enclosed (s x) ⟨x, hx, rfl⟩).1
  have hc : ContinuousOn H (inside U Γ s (s x)) := continuousOn_pi.mpr fun k =>
    (wave_analytic hb hf k).continuousOn.mono (inside_subset h _)
  have hs : IsCompact S := hk.of_isClosed_subset
    (hk.isClosed.isClosed_eq hc continuousOn_const) (fun _ hz => hz.1)
  have htrace {z} (hz : z ∈ S) : TraceInterior B φ i j z :=
    ht.of_waves hf hx.1 (inside_subset h _ hz.1) (congrFun hz.2)
  have hreg : S ⊆ U \ Γ := fun _ hz =>
    ⟨inside_subset h _ hz.1, (htrace hz).off_axis h hb hf⟩
  have hxs : x ∈ S := ⟨Or.inr ⟨hx, le_rfl⟩, rfl⟩
  obtain ⟨y, hy, hm⟩ := hs.exists_isMinOn ⟨x, hxs⟩ (h.label.smooth.continuousOn.mono hreg)
  refine ⟨y, hreg hy, htrace hy, fun z hz he => ?_⟩
  rcases le_total (s z) (s x) with hzx | hxz
  · exact hm (show z ∈ S from ⟨Or.inr ⟨hz, hzx⟩, (funext he).trans hy.2⟩)
  · exact (hm hxs).trans hxz

/-- Under the rank bound and with tangent current, no regular point has a
trace whose closure has interior. -/
theorem no_trace_interior (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s) (hr : RankBound B φ U)
    (hx : x ∈ U \ Γ) : ¬ TraceInterior B φ i j x := by
  intro ht
  obtain ⟨y, hy, htrace, hm⟩ := minimum h hb hf hx ht
  have hyl : y ∈ leaf (U \ Γ) s (s y) := ⟨hy, rfl⟩
  have hd := dense_of_injective h hf hj hyl (htrace.injective hb hf hy.1)
  obtain ⟨a, b, hi⟩ := good_of_not_qs h hb hf hj hyl hd (htrace.not_qs h hb hf hyl)
  obtain ⟨z, hz, hlt, he⟩ := descend h hb hf hr hy hi
  exact hlt.not_ge (hm _ hz he)

/-- Step B12. Under the rank bound the field is quasisymmetric on every
flux surface whose lines are dense. -/
theorem qs_of_dense (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s) (hr : RankBound B φ U)
    (hx : x ∈ leaf (U \ Γ) s t) (hd : DenseLines φ (leaf (U \ Γ) s t)) :
    IsQuasisymmetricOn (leaf (U \ Γ) s t) B s := by
  by_contra hn
  obtain ⟨i, j, ht⟩ := trace_of_not_qs h hb hf hj hx hd hn
  exact no_trace_interior h hb hf hj hr hx.1 ht

end QS.OpenLine
