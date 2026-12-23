module

public import QS.Proofs.OpenLineCriterion
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # The trace of a strength history (step B10)

Plot two observables against each other along one field line. For a point
`x` let the trace be the set of values of `(F ∘ Φ_i, F ∘ Φ_j)` on the line
through `x`. On a surface with dense lines on which the field is not
quasisymmetric, the closure of the trace has interior, for a suitable pair
`i, j` (step B9). This property depends only on the function
`τ ↦ F(Φ_τ x)`, the strength history of `x`. It excludes a point of the
axis, a closed line and a quasisymmetric surface: in each case the closure
of the trace lies in the image of a differentiable curve.
-/

@[expose] public section

namespace QS.OpenLine

open Set Filter Topology SmoothFlow Analytic JointBoozer
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x y : E3} {t i j : ℝ}

/-- The closure of the trace of `x`, the values of `(F ∘ Φ_i, F ∘ Φ_j)` along
the line through `x`, has nonempty interior. -/
def TraceInterior (B : E3 → E3) (φ : ℝ × E3 → E3) (i j : ℝ) (x : E3) : Prop :=
  (interior (closure (range fun r => pair B φ i j (φ (r,x))))).Nonempty

/-- The property depends only on the strength history of the point. -/
theorem TraceInterior.of_waves (ht : TraceInterior B φ i j x)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) (hy : y ∈ U)
    (he : ∀ k, wave B φ k y = wave B φ k x) : TraceInterior B φ i j y := by
  have heq : (fun r => pair B φ i j (φ (r,y))) = (fun r => pair B φ i j (φ (r,x))) := by
    funext r
    simp only [pair, wave_shift hf hy, wave_shift hf hx, he]
  unfold TraceInterior
  rw [heq]
  exact ht

/-- Step B10. On a surface with dense lines on which the field is not
quasisymmetric, every point has a trace whose closure has interior. -/
theorem trace_of_not_qs (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s)
    (hx : x ∈ leaf (U \ Γ) s t) (hd : DenseLines φ (leaf (U \ Γ) s t))
    (hn : ¬ IsQuasisymmetricOn (leaf (U \ Γ) s t) B s) :
    ∃ i j, TraceInterior B φ i j x := by
  obtain ⟨i, j, hi⟩ := good_of_not_qs h hb hf hj hx hd hn
  refine ⟨i, j, (pair_has_interior h hb hf hx hi).mono (interior_mono ?_)⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_closure_iff_nhds]
  intro A hA
  have hc := (pair_analytic hb hf i j _ hy.1.1).continuousAt
  obtain ⟨_, hz, r, rfl⟩ := mem_closure_iff_nhds.mp (hd x hx hy) _ (hc.preimage_mem_nhds hA)
  exact ⟨_, hz, r, rfl⟩

private theorem TraceInterior.avoids_curve (ht : TraceInterior B φ i j x)
    {g : ℝ → ℝ × ℝ} (hg : Differentiable ℝ g) {S : Set (ℝ × ℝ)}
    (hc : IsCompact S) (hs : ∀ r, pair B φ i j (φ (r,x)) ∈ S) (he : S ⊆ range g) : False := by
  have hn := interior_eq_empty_iff_dense_compl.mpr
    (hg.dense_compl_range_of_finrank_lt_finrank (by simp))
  have hm : (interior (range g)).Nonempty :=
    ht.mono (interior_mono ((closure_minimal (range_subset_iff.mpr hs) hc.isClosed).trans he))
  exact hm.ne_empty hn

/-- A point whose trace has interior in its closure is not on the axis. -/
theorem TraceInterior.off_axis (ht : TraceInterior B φ i j x)
    (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) : x ∉ Γ := by
  intro hx
  obtain ⟨hu, γ, L, hγ, he, -⟩ := h.axis
  have hd : Differentiable ℝ (pair B φ i j ∘ γ) := fun r =>
    (pair_analytic hb hf i j _ (hu (he ▸ mem_range_self r))).differentiableAt.comp r
      (hγ.contDiff.differentiable one_ne_zero r)
  apply ht.avoids_curve hd
    ((Analytic.isCompact_axis h.axis).image_of_continuousOn ((pair_analytic hb hf i j).continuousOn.mono hu))
    (fun r => mem_image_of_mem _ (flow_axis h hf hx r))
  rw [← he, range_comp]

/-- A point whose trace has interior in its closure does not return: its line is not closed. -/
theorem TraceInterior.injective (ht : TraceInterior B φ i j x)
    (hb : AnalyticOnNhd ℝ B U) (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ U) :
    Function.Injective (fun r => φ (r,x)) := by
  rcases hf.injective_or_return hx with hi | ⟨T, hT, hr⟩
  · exact hi
  let g (r : ℝ) := pair B φ i j (φ (r,x))
  have hd : Differentiable ℝ g := fun r =>
    (pair_analytic hb hf i j _ (hf.mem hx r)).differentiableAt.comp r
      (f := fun u => φ (u,x)) (hf.deriv hx r).differentiableAt
  have hp : Function.Periodic g T := by
    intro r
    simp only [g, hf.add hx, hr]
  exact (ht.avoids_curve hd (hp.compact_of_continuous hT.ne' hd.continuous)
    (fun r => mem_range_self r) Subset.rfl).elim

/-- In a joint chart the normalized flow translates by a fixed velocity. -/
private theorem joint_flow (h : IsNestedEquilibrium U Γ B p s) (hf : AnalyticFlow (Y B) U φ)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf (U \ Γ) s t) B s X) :
    ∃ v : ℝ × ℝ, ∀ u r, φ (r,X u) = X (r • v + u) := by
  obtain ⟨A, hA⟩ := chart_basis (frameHyp h) hX
  let v := A.symm (1,0)
  have hm (u) := (chart_mem hX u).1.1
  refine ⟨v, fun u r => hf.unique (hm u) (γ := fun r => X (r • v + u))
    (fun _ => hm _) ?_ (by simp) r⟩
  intro a
  have hv : HasDerivAt (fun r : ℝ => r • v + u) v a := by
    simpa using ((hasDerivAt_id' a).smul_const v).add_const u
  have hd := (chart_differentiable hX (a • v + u)).hasFDerivAt.comp_hasDerivAt a hv
  rw [hA, show A v = (1,0) from A.apply_symm_apply _] at hd
  rw [Y_eq_frame B s]
  exact hd

/-- A point whose trace has interior in its closure lies on a surface on
which the field is not quasisymmetric: on a quasisymmetric surface the
trace lies on a closed curve. -/
theorem TraceInterior.not_qs (ht : TraceInterior B φ i j x)
    (h : IsNestedEquilibrium U Γ B p s) (hb : AnalyticOnNhd ℝ B U)
    (hf : AnalyticFlow (Y B) U φ) (hx : x ∈ leaf (U \ Γ) s t) :
    ¬ IsQuasisymmetricOn (leaf (U \ Γ) s t) B s := by
  rintro ⟨X, M, N, b, hX, -, hsm, -, hprofile⟩
  obtain ⟨v, hv⟩ := joint_flow h hf hX
  let a (u : ℝ × ℝ) := (M : ℝ) * u.1 - (N : ℝ) * u.2
  let g (r : ℝ) := (b (a (i • v) + r) ^ 2, b (a (j • v) + r) ^ 2)
  have hg : Differentiable ℝ g := by
    have hd := hsm.differentiable (by simp)
    unfold g
    fun_prop
  have hc := (h.label.compact _ ⟨x, hx⟩).image_of_continuousOn
    ((pair_analytic hb hf i j).continuousOn.mono (fun _ hy => hy.1.1))
  apply ht.avoids_curve hg hc (fun r => mem_image_of_mem _ (on_leaf h hf hx r))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨u, rfl⟩ := hX.range_eq.symm ▸ hy
  refine ⟨a u, ?_⟩
  have ha (w u : ℝ × ℝ) : a (w + u) = a w + a u := by simp [a]; ring
  have hw (k : ℝ) : wave B φ k (X u) = b (a (k • v) + a u) ^ 2 := by
    rw [wave, F, hv, hprofile, ← ha]
  exact Prod.ext (hw i).symm (hw j).symm

end QS.OpenLine
