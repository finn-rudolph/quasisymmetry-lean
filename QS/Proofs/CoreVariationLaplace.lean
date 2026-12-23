module

public import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.PropagateFlat
import QS.Proofs.ZeroMomentTraceCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! The pressure row.

Taking the divergence of `DV = -MV - ∇u` with `div V = div B = 0` gives
`Δu + 2 tr(M ∇V) = 0` (`laplacian_varu`), with `Δu = div ∇u` and `M = DB`.
`trace3` is the trace in the standard basis; `divergence_fderiv_apply` is the product rule
`div (DX Y) = d(div X)(Y) + tr(DX DY)`. -/

public section

namespace QS.CoreVariation

open scoped ContDiff Topology
open Filter Set

/-- The trace of a linear map of `E3` in the standard basis. -/
@[expose] noncomputable def trace3 (M : E3 →L[ℝ] E3) : ℝ :=
  M (EuclideanSpace.single 0 1) 0 + M (EuclideanSpace.single 1 1) 1 +
    M (EuclideanSpace.single 2 1) 2

theorem trace3_comp_comm (M N : E3 →L[ℝ] E3) : trace3 (M.comp N) = trace3 (N.comp M) := by
  simp only [trace3, ContinuousLinearMap.comp_apply]
  rw [E3.endo_apply_eq M (N (EuclideanSpace.single 0 1)) 0,
    E3.endo_apply_eq M (N (EuclideanSpace.single 1 1)) 1,
    E3.endo_apply_eq M (N (EuclideanSpace.single 2 1)) 2,
    E3.endo_apply_eq N (M (EuclideanSpace.single 0 1)) 0,
    E3.endo_apply_eq N (M (EuclideanSpace.single 1 1)) 1,
    E3.endo_apply_eq N (M (EuclideanSpace.single 2 1)) 2]
  ring

theorem divergence_neg' {X : E3 → E3} {x : E3} :
    divergence (fun y => -X y) x = -divergence X x := by
  simp only [divergence_eq_sum3, partialDeriv, fderiv_fun_neg, neg_apply, PiLp.neg_apply]
  ring

/-- `div (DX Y) = d(div X)(Y) + tr(DX DY)` for `X` smooth at `x`. -/
theorem divergence_fderiv_apply {X Y : E3 → E3} {x : E3} (hX : ContDiffAt ℝ ∞ X x)
    (hY : DifferentiableAt ℝ Y x) :
    divergence (fun y => fderiv ℝ X y (Y y)) x =
      fderiv ℝ (divergence X) x (Y x) + trace3 ((fderiv ℝ X x).comp (fderiv ℝ Y x)) := by
  have hDX : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsym : ∀ w, fderiv ℝ (fderiv ℝ X) x w (Y x) = fderiv ℝ (fderiv ℝ X) x (Y x) w := fun w =>
    hX.isSymmSndFDerivAt (by simp) w (Y x)
  rw [(ZeroMoment.hasFDerivAt_divergence hDX).fderiv, divergence_eq_sum3]
  simp only [partialDeriv, fderiv_clm_apply hDX hY, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, PiLp.add_apply, hsym, ZeroMoment.traceCLM_apply, trace3]
  ring

namespace Setting

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} (hS : Setting W B K p) {x : E3}
include hS

theorem varV_smooth (o e : E3) : ContDiffOn ℝ ∞ (varV B o e) W := by
  have e1 : varV B o e = fun y => fderiv ℝ B y (rotationField o e y) - crossLeftCLM e (B y) := by
    funext y; rw [varV_eq, crossLeftCLM_apply]
  rw [e1]
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ B) W := hS.field_smooth.fderiv_of_isOpen hS.isOpen (by simp)
  exact (hD.clm_apply (contDiff_rot o e).contDiffOn).sub
    ((crossLeftCLM e).contDiff.comp_contDiffOn hS.field_smooth)

theorem varV_at (o e : E3) (hx : x ∈ W) : ContDiffAt ℝ ∞ (varV B o e) x :=
  (hS.varV_smooth o e).contDiffAt (hS.isOpen.mem_nhds hx)

theorem fderiv_divergence_zero (hx : x ∈ W) : fderiv ℝ (divergence B) x = 0 := by
  have hev : divergence B =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hS.solenoidal y hy
  rw [hev.fderiv_eq, fderiv_const_apply]

theorem fderiv_divergence_varV_zero (o e : E3) (hx : x ∈ W) :
    fderiv ℝ (divergence (varV B o e)) x = 0 := by
  have hev : divergence (varV B o e) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hS.divergence_varV o e hy
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- The gradient of `u` is differentiable. -/
theorem dgradient_varu (o e : E3) (hx : x ∈ W) :
    DifferentiableAt ℝ (gradient (varu B K p o e)) x := by
  have hev : gradient (varu B K p o e) =ᶠ[𝓝 x]
      fun y => -fderiv ℝ (gradient (totalPressure B p)) y (rotationField o e y) +
        crossLeftCLM e (gradient (totalPressure B p) y) :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => by
      dsimp only
      rw [hS.gradient_varu o e hy, crossLeftCLM_apply]
  have hDc : DifferentiableAt ℝ (fderiv ℝ (gradient (totalPressure B p))) x :=
    ((hS.c_smooth.contDiffAt (hS.isOpen.mem_nhds hx)).fderiv_right (m := 1)
      (by simp)).differentiableAt (by simp)
  have h : DifferentiableAt ℝ (fun y => -fderiv ℝ (gradient (totalPressure B p)) y
      (rotationField o e y) + crossLeftCLM e (gradient (totalPressure B p) y)) x :=
    (hDc.clm_apply (differentiableAt_rot o e x)).neg.add
      ((crossLeftCLM e).differentiableAt.comp x (hS.dc hx))
  exact h.congr_of_eventuallyEq hev

/-- `Δu + 2 tr(M ∇V) = 0` with `Δu = div ∇u`. -/
theorem laplacian_varu (o e : E3) (hx : x ∈ W) :
    divergence (gradient (varu B K p o e)) x +
      2 * trace3 ((fderiv ℝ B x).comp (fderiv ℝ (varV B o e) x)) = 0 := by
  have hev : (fun y => fderiv ℝ (varV B o e) y (B y)) =ᶠ[𝓝 x]
      fun y => -(fderiv ℝ B y (varV B o e y) + gradient (varu B K p o e) y) :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => by
      dsimp only
      rw [hS.fderiv_varV_field o e hy]; abel
  have h := divergence_congr hev
  have hMV : DifferentiableAt ℝ (fun y => fderiv ℝ B y (varV B o e y)) x :=
    (hS.dDB hx).clm_apply (hS.dvarV o e hx)
  rw [divergence_fderiv_apply (hS.varV_at o e hx) (hS.dB hx), divergence_neg',
    divergence_add hMV (hS.dgradient_varu o e hx),
    divergence_fderiv_apply (hS.B_at hx) (hS.dvarV o e hx),
    hS.fderiv_divergence_varV_zero o e hx, hS.fderiv_divergence_zero hx,
    trace3_comp_comm (fderiv ℝ (varV B o e) x)] at h
  simp only [zero_apply, zero_add] at h
  linarith

end Setting

end QS.CoreVariation
