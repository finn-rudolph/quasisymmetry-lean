module

public import QS.Proofs.FlatFrontierPhaseGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The two derivatives at fixed chart coordinates commute before division by the meridional
metric factor. -/

public section

namespace QS.FrontierStrip

open Set Filter Topology FlatCollar
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {y : Plane}

theorem mixed (h : ContDiffAt ℝ ∞ f y) :
    chartX (dm f) y = dm (chartX f) y := by
  have he : dm f =ᶠ[𝓝 y] fun z => fderiv ℝ f z (0,1) := by
    filter_upwards [(contDiffAt_infty.mp h 1).eventually (by simp)] with z hz
    exact dm_eq (hz.differentiableAt (by simp))
  have hg : chartX f =ᶠ[𝓝 y] fun z => fderiv ℝ f z (1,0) := by
    filter_upwards [(contDiffAt_infty.mp h 1).eventually (by simp)] with z hz
    exact chartX_eq (hz.differentiableAt (by simp))
  have hd (v : Plane) := (ContinuousLinearMap.apply ℝ F v).comp_hasFDerivAt
    (((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt)
  rw [chartX_eq ((hd (0,1)).differentiableAt.congr_of_eventuallyEq he),
    dm_eq ((hd (1,0)).differentiableAt.congr_of_eventuallyEq hg),
    (he.fderiv_eq (𝕜 := ℝ)),(hg.fderiv_eq (𝕜 := ℝ))]
  have H (v w : Plane) : fderiv ℝ (fun z => fderiv ℝ f z v) y w =
      fderiv ℝ (fderiv ℝ f) y w v := by
    let A := ContinuousLinearMap.apply ℝ F v
    change fderiv ℝ (A ∘ fderiv ℝ f) y w = _
    rw [(hd v).fderiv]
    rfl
  rw [H,H]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem smooth_level (h : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun x => f (x,y.2)) y.1 :=
  h.comp y.1 (contDiffAt_id.prodMk contDiffAt_const)

theorem smooth_meridian (h : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun t => f (y.1,t)) y.2 :=
  h.comp y.2 (contDiffAt_const.prodMk contDiffAt_id)

theorem SmoothPeriod.at_level {L ε x : ℝ} (h : SmoothPeriod ε L f) (hx : x ∈ Icc 0 ε) :
    Function.Periodic (fun m => f (x,m)) L := by
  intro m
  simpa using h.step (x,m) hx

theorem SmoothPeriod.along {L ε x : ℝ} (h : SmoothPeriod ε L f) (hx : x ∈ Icc 0 ε) :
    Differentiable ℝ (fun m => f (x,m)) :=
  fun m => (smooth_meridian (h.smooth (x,m) hx)).differentiableAt (by simp)

end QS.FrontierStrip
