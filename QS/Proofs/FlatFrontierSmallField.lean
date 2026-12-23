module

public import QS.Proofs.FlatFrontierSmallDerivative
public import QS.Proofs.FlatFrontierFrame
import QS.Proofs.FlatFrontierOrbit
import QS.Proofs.FlatFrontierEstimatesStar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-! First-order comparisons of the two vector fields, both by evaluation and by transport. Pairing
with the source derivative is quadratic. -/

@[expose] public section

namespace QS.FlatCollar

open Set Filter Topology FlatFrontierLevel
open scoped ContDiff

noncomputable def defect (d : FlatCollar) (G : E3 → E3) (x : E3) :=
  fderiv ℝ G x (d.frame.star x) - d.B (G x)

noncomputable def deltaStrength (d : FlatCollar) (G : E3 → E3) (x : E3) :=
  strengthSq d.B (G x) - ‖d.frame.star x‖ ^ 2

noncomputable def sourceError (d : FlatCollar) (G : E3 → E3) (x : E3) :=
  -(fderiv ℝ d.source (G x) (d.defect G x)) / d.frame.b x

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
include hv hG

theorem IsLevelMap.star_smooth {x} (hx : x ∈ d.slab ε) :
    ContDiffAt ℝ ∞ d.frame.star x :=
  hv.regular.smooth_star.contDiffAt (hv.regular.isOpen.mem_nhds (hv.regular_slab hG.le_width hx))

theorem IsLevelMap.B_smooth {x} (hx : x ∈ d.slab ε) :
    ContDiffAt ℝ ∞ (fun z => d.B (G z)) x :=
  (hv.frontier.band.equilibrium.field_smooth.contDiffAt
    (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx))).comp x (hG.smoothAt hx)

theorem IsLevelMap.delta_smooth {x} (hx : x ∈ d.slab ε) : ContDiffAt ℝ ∞ (d.deltaStrength G) x :=
  ((hG.B_smooth hv hx).norm_sq ℝ).sub ((hG.star_smooth hv hx).norm_sq ℝ)

theorem IsLevelMap.defect_smooth {x} (hx : x ∈ d.slab ε) : ContDiffAt ℝ ∞ (d.defect G) x :=
  (((hG.smoothAt hx).fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
    (hG.star_smooth hv hx)).sub (hG.B_smooth hv hx)

theorem IsLevelMap.field_small : d.Small 1 (fun x => d.B (G x) - d.frame.star x) := by
  have hs := (hG.shift_small hv hv.frontier.band.equilibrium.field_smooth).add
    ((d.star_bound_of_valid hv).small hv)
  refine hs.congr hG.width fun x hx => ?_
  rw [hv.frame_star (hv.regular_slab hG.le_width hx),Pi.sub_apply,sub_add_sub_cancel]

theorem IsLevelMap.defect_small : d.Small 1 (d.defect G) := by
  have hΔ : d.VectorBound 1 (fun x => G x - x) := hG.near
  have hs := hΔ.direction hv hG.width hG.le_width
    (fun x hx => (hG.smoothAt hx).sub contDiffAt_id)
    (v := d.frame.star) (fun x hx => (hG.star_smooth hv hx).continuousAt)
  refine (hs.sub (hG.field_small hv)).congr hG.width fun x hx => ?_
  rw [fderiv_fun_sub ((hG.smoothAt hx).differentiableAt (by simp)) differentiableAt_fun_id,
    fderiv_fun_id,sub_apply,ContinuousLinearMap.id_apply,sub_sub_sub_cancel_right]
  rfl

theorem IsLevelMap.delta_bound : d.ScalarBound 1 (d.deltaStrength G) := by
  refine physical_bound hv hG.width hG.le_width (fun x hx => hG.delta_smooth hv hx) ?_
  refine (hG.field_small hv).scale hv hG.width hG.le_width
    (c := fun x => ‖d.B (G x)‖ + ‖d.frame.star x‖)
    (fun x hx => (hG.B_smooth hv hx).continuousAt.norm.add
      (hG.star_smooth hv hx).continuousAt.norm) ?_
  intro x hx
  unfold deltaStrength strengthSq
  rw [sq_sub_sq,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

theorem IsLevelMap.err_smooth {x} (hx : x ∈ d.slab ε) :
    ContDiffAt ℝ ∞ (d.sourceError G) x := by
  have h := hv.source_smooth.contDiffAt (hv.frontier.band.label.isOpen.mem_nhds (hG.maps _ hx))
  have hr := hv.regular_slab hG.le_width hx
  exact ((((h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp x (hG.smoothAt hx)).clm_apply
    (hG.defect_smooth hv hx)).neg).div
      (hv.regular.smooth_b.contDiffAt (hv.regular.isOpen.mem_nhds hr)) (hv.regular.b_pos hr).ne'

theorem IsLevelMap.source_error (hs : d.ScalarBound 1 d.source) :
    d.ScalarBound 2 (d.sourceError G) := by
  have hb := hv.frontier.band
  have h1 : d.Small 1 (fun x => fderiv ℝ d.source (G x)) := by
    have h := hG.shift_small hv (hv.source_smooth.fderiv_of_isOpen hb.label.isOpen
      (by simp : ∞ + 1 ≤ ∞))
    refine (h.add (hs.small_deriv hv hG.width (fun x hx =>
      hv.source_smooth.contDiffAt (hb.label.isOpen.mem_nhds (slab_sub hv hG.le_width hx))))).congr
        hG.width fun x _ => ?_
    rw [sub_add_cancel]
  have h2 : d.Small 2 (fun x => fderiv ℝ d.source (G x) (d.defect G x)) :=
    h1.bilinear hv (hG.defect_small hv) fun _ => ContinuousLinearMap.le_opNorm _ _
  refine physical_bound hv hG.width hG.le_width (fun x hx => hG.err_smooth hv hx) ?_
  refine h2.scale hv hG.width hG.le_width (c := fun x => (d.frame.b x)⁻¹) ?_ ?_
  · intro x hx
    have hr := hv.regular_slab hG.le_width hx
    exact (hv.regular.smooth_b.continuousOn.continuousAt (hv.regular.isOpen.mem_nhds hr)).inv₀
      (hv.regular.b_pos hr).ne'
  · intro x _
    rw [sourceError,div_eq_inv_mul,norm_mul,norm_neg]

end QS.FlatCollar
