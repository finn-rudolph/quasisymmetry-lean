module

public import QS.Proofs.CoreZeroGraph
public import QS.Proofs.CoreZeroRecovery
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.CoreVariationSecond
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Criticality is invariant under the circle action. In the Frenet frame both the primitive and
inverse strength have zero L derivative on such an orbit. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

open CoreVariation

variable {b} {W : Set E3} {x : E3}

theorem in_region (hx : x ∈ b.off) (hp : x ∈ b.region) (w : ℝ) : b.Φ w x ∈ b.region := by
  have a := b.core.extended.regular
  have h : b.Φ w x ∈ b.off := a.action.mem hx w
  refine ⟨h.1, ?_⟩
  change 0 < angularPairing b.B b.K (b.Φ w x)
  rw [a.pairing _ h,a.label_invariant _ hx, ← a.pairing _ hx]
  exact hp.2

theorem drift_lift (hw : b.Ready W) (hx : x ∈ b.off) (hm : x ∈ W) (w : ℝ) :
    driftH b.B b.p (b.Φ w x) = driftH b.B b.p x := by
  let f := fun u => driftH b.B b.p (b.Φ u x)
  have a := b.core.extended.regular
  have d : ∀ u, HasDerivAt f 0 u := by
    intro u
    have h := in_region hx (hw.within hm) u
    have e := (hw.setting.ddriftH h).hasFDerivAt.comp_hasDerivAt u (a.action.velocity _ hx u)
    rw [hw.setting.driftH_killed h] at e
    exact e
  have e := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) w 0
  simpa only [f, a.action.zero _ hx] using e

theorem curvature_at_critical (hw : b.Ready W) (hx : x ∈ b.region)
    (h : driftH b.B b.p x = 0) :
    fieldCurvature b.B x = (strengthSq b.B x)⁻¹ • gradient (totalPressure b.B b.p) x := by
  change fderiv ℝ (totalPressure b.B b.p) x (b.B x) = 0 at h
  rw [fderiv_eq_inner_gradient] at h
  rw [Axial.fieldCurvature_eq_general (hw.setting.dB hx)
      (b.fill.equilibrium.nonzero _ hx.1), hw.setting.field_accel hx, real_inner_comm
        (gradient (totalPressure b.B b.p) x) (b.B x), h,mul_zero,zero_smul,sub_zero]

theorem critical_level (hw : b.Ready W) (hx : x ∈ b.region)
    (h : driftH b.B b.p x = 0) :
    fderiv ℝ b.Ψ x (binormal b.B x) = 0 := by
  have e := curvature_at_critical hw hx h
  rw [fderiv_eq_inner_gradient, b.core.extended.primitive.gradient_eq _ hx.1,
    binormal, fieldTangent, normal, e, cross_smul_left, cross_smul_right, cross_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    ← inner_cross_eq, cross_cross_eq_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (gradient (totalPressure b.B b.p) x) (b.K x),
    hw.setting.inner_c_generator hx,real_inner_comm (gradient (totalPressure b.B b.p) x) (b.B x),
    ← fderiv_eq_inner_gradient]
  change _ * (_ * (_ * (_ * (0 : ℝ) - _ * driftH b.B b.p x))) = 0
  rw [h]
  ring

theorem critical_strength (hw : b.Ready W) (hx : x ∈ b.live) (hm : x ∈ b.region)
    (h : driftH b.B b.p x = 0) :
    fderiv ℝ (invF b.B) x (binormal b.B x) = 0 := by
  have ds := critical_level hw hm h
  rw [fderiv_primitive_eq b.core.extended.regular hx.1] at ds
  have hds := (mul_eq_zero.mp ds).resolve_left hx.2
  have hn : b.A (b.s x) ≠ 0 := by
    rw [← b.core.extended.regular.pairing x hx.1]
    exact ne_of_gt (show 0 < angularPairing b.B b.K x from hm.2)
  have dp := PrimitiveRank.pressure_fderiv_eq b.fill b.core hx.1 hn (binormal b.B x)
  rw [hds,mul_zero] at dp
  have dh : fderiv ℝ (totalPressure b.B b.p) x (binormal b.B x) = 0 := by
    rw [fderiv_eq_inner_gradient, binormal, normal, curvature_at_critical hw hm h,
      cross_smul_right, cross_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (cross _ _), inner_cross_self_right,mul_zero,mul_zero]
  rw [hw.setting.fderiv_H hm, dp, zero_add] at dh
  have df : fderiv ℝ (strengthSq b.B) x (binormal b.B x) = 0 := by
    rw [fderiv_strengthSq_apply' (hw.setting.dB hm), dh, mul_zero]
  have hi := (hasDerivAt_inv (b.fill.equilibrium.strengthSq_pos hm.1).ne').hasFDerivAt
  have d := (hw.setting.B_at hm).norm_sq ℝ
  have e := (hi.comp x (show DifferentiableAt ℝ (strengthSq b.B) x from
    d.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (Inv.inv ∘ strengthSq b.B) x (binormal b.B x) = 0
  rw [e, ContinuousLinearMap.comp_apply, df, map_zero]

theorem Arc.critical_lift {D : Set ℝ} {c : ℝ → E3} {t v : ℝ}
    (h : b.Arc W t D c) (hw : b.Ready W) (hv : v ∈ D) (u : ℝ) :
    b.Φ u (c v) ∈ b.live ∧ driftH b.B b.p (b.Φ u (c v)) = 0 ∧
    fderiv ℝ b.Ψ (b.Φ u (c v)) (binormal b.B (b.Φ u (c v))) = 0 ∧
    fderiv ℝ (invF b.B) (b.Φ u (c v)) (binormal b.B (b.Φ u (c v))) = 0 := by
  have hc := h.punctured hw hv
  have m := (h.range v hv).1
  have ha := h.lift hw hv u
  have live : b.Φ u (c v) ∈ b.live := ⟨ha.1, show b.a (b.s _) ≠ 0 by rw [ha.2]; exact h.speed v hv⟩
  have ne := in_region hc (hw.within m) u
  have dr := (drift_lift hw hc m u).trans (h.critical v hv)
  exact ⟨live, dr, critical_level hw ne dr, critical_strength hw live ne dr⟩

end

end QS.CoreZero.Background
