module

public import QS.Statements.AnalyticAxisymmetry
public import QS.Statements.Rigidity
import QS.Proofs.InnerFoliation
import QS.Proofs.ClosedCases
import QS.Proofs.AnalyticConstantStrength
import QS.Proofs.OpenLineReduction
import QS.Proofs.AnalyticIntervalReduction
import QS.Proofs.PropagateFlow
import QS.Proofs.JointBoozerFrame
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The axisymmetry theorem (steps C5.6 and C7)

Let the field be analytic and quasisymmetric on an open interval of flux
surfaces, with a smooth label. If some field line is not closed, the
theorem for a field with an open line gives rotational symmetry of the
whole filling. If all lines are closed, either the field is axisymmetric
directly (step C1.5), or some invariant is not constant, and there is a
quasisymmetric filling of a smaller solid torus (step C5.5). `QS.Rigidity`
on that solid gives rotations that preserve the field there. Their
derivative at angle zero is the identity `DB · R = e × B`, which is
analytic and continues to the connected solid. Only the statement of
`QS.Rigidity` is used here.
-/

public section

namespace QS

open Set Filter Topology Analytic
open scoped ContDiff

namespace Inner

variable {U Γ V G : Set E3} {B : E3 → E3} {s w : E3 → ℝ} {o e x : E3} {I : Set ℝ}

/-- If the rotations about a line preserve the field along the orbit of
`x`, then `DB(x) R(x) = e × B(x)` for the rotation field `R`. -/
theorem infinitesimal (he : ‖e‖ = 1) (hd : DifferentiableAt ℝ B x)
    (hs : ∀ v, B (rotatePoint o e v x) = rotateVector e v (B x)) :
    fderiv ℝ B x (rotationField o e x) = cross e (B x) := by
  have h := hasDerivAt_rotatePoint (o := o) he x 0
  rw [rotatePoint_zero] at h
  have hB : DifferentiableAt ℝ B (rotatePoint o e 0 x) := by rwa [rotatePoint_zero]
  have hl := hB.hasFDerivAt.comp_hasDerivAt 0 h
  have hr := hasDerivAt_rotatePoint (o := 0) he (B x) 0
  rw [rotatePoint_zero] at hr
  have H := hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall fun v => by
    simp only [Function.comp_apply,hs]
    simp [rotatePoint]))
  simpa only [rotatePoint_zero,rotationField,sub_zero] using H

/-- Step C5.6. A rotational symmetry of the field on a nonempty open subset
gives `DB · R = e × B` on the connected solid, by analyticity. -/
theorem extend_rotation (hc : IsPreconnected U) (ha : AnalyticOnNhd ℝ B U)
    (ho : IsOpen V) (hne : V.Nonempty) (hu : V ⊆ U) (he : ‖e‖ = 1)
    (hs : IsRotationSymmetry V G B w (w '' (V \ G)) o e) : IsAxisymmetric U B := by
  have hl : AnalyticOnNhd ℝ (fun x => fderiv ℝ B x (rotationField o e x)) U := by
    intro x hx
    have hd := ((ha x hx).contDiffAt (n := ω)).fderiv_right (m := ω) le_top
    have hr : ContDiffAt ℝ ω (rotationField o e) x :=
      JointBoozer.contDiffAt_cross contDiffAt_const (contDiffAt_id.sub contDiffAt_const)
    exact (hd.clm_apply hr).analyticAt
  have hr : AnalyticOnNhd ℝ (fun x => cross e (B x)) U := fun x hx =>
    (JointBoozer.contDiffAt_cross contDiffAt_const (ha x hx).contDiffAt).analyticAt
  obtain ⟨x,hx⟩ := hne
  refine ⟨o,e,he,fun _ hy => hl.eqOn_of_preconnected_of_eventuallyEq hr hc (hu hx) ?_ hy⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  exact infinitesimal he (ha _ (hu hy)).differentiableAt fun v => (hs v).2.1 y hy

end Inner

/-- Step C7. The axisymmetry theorem from smooth rigidity: applied to the given
filling if a line is not closed, and to the inner filling otherwise. -/
theorem AnalyticAxisymmetry_of (hR : Rigidity) : AnalyticAxisymmetry := by
  intro U Γ B p s I h ha hI hq
  have hc := connected_solid h.solid
  by_cases hall : ∀ x ∈ U, OnClosedLine U B x
  · rcases closed_cases h ha hI hq hall with hax | ⟨J,T,c,d,m,hm,hne⟩
    · exact hax
    obtain ⟨V,G,w,ho,hn,hu,hf⟩ := Inner.exists_filling d hm hne
    obtain ⟨o,e,r,he,hs,-⟩ := hR V G B p w hf
    exact Inner.extend_rotation hc.2 ha ho hn hu he.1 hs
  · push Not at hall
    obtain ⟨t,ht⟩ := hI.2.2.2
    obtain ⟨-,o,e,r,he,hs⟩ := AnalyticOpenLine_of hR U Γ B p s h ha hall
      ⟨t,mem_insert_of_mem _ (hI.1 ht),
        accPt_quasisymmetricLabels hI.1 (hI.2.1.mem_nhds ht) hq⟩
    exact Inner.extend_rotation hc.2 ha h.equilibrium.isOpen hc.nonempty Subset.rfl he.1 hs

end QS
