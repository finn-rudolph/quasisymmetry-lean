module

public import QS.Proofs.FlatFrontierFixedAxis
import QS.Proofs.ZeroJoinMeridianCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! The scaling of the arclength derivative. Mixed partial derivatives
commute in the product chart, so X(scaleT) = -scaleT ℓ k. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

theorem commute_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {y : Plane} (hf : ContDiffAt ℝ ∞ f y) :
    chartX (dm f) y = dm (chartX f) y := by
  have ht := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hx : chartX f =ᶠ[𝓝 y] fun z => fderiv ℝ f z (1,0) := by
    filter_upwards [(contDiffAt_infty.mp hf 1).eventually (by simp)] with z hz
    exact chartX_eq (hz.differentiableAt (by simp))
  have hm : dm f =ᶠ[𝓝 y] fun z => fderiv ℝ f z (0,1) := by
    filter_upwards [(contDiffAt_infty.mp hf 1).eventually (by simp)] with z hz
    exact dm_eq (hz.differentiableAt (by simp))
  have h₁ := ((ContinuousLinearMap.apply ℝ E ((1,0) : Plane)).comp_hasFDerivAt ht).congr_of_eventuallyEq hx
  have h₂ := ((ContinuousLinearMap.apply ℝ E ((0,1) : Plane)).comp_hasFDerivAt ht).congr_of_eventuallyEq hm
  rw [chartX_eq h₂.differentiableAt,dm_eq h₁.differentiableAt,h₂.fderiv,h₁.fderiv]
  exact hf.isSymmSndFDerivAt (by simp) _ _

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem scale_constant (u v : ℝ) : d.scaleT (0,u) = d.scaleT (0,v) := by
  let f (z) := d.scaleT (0,z)
  have hc : Differentiable ℝ f := fun z =>
    (((scale_period hv hv.width le_rfl).smooth (0,z) ⟨le_rfl,hv.width.le⟩).comp
      z (f := fun z => ((0:ℝ),z)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  refine is_const_of_deriv_eq_zero hc ?_ u v
  intro t
  have hf : (fun z => f z * f z) = fun _ => 1 := by
    funext z
    rw [← sq,← sq_abs,show |f z| = 1 from scale_abs hv z,one_pow]
  have h := (hc t).hasDerivAt.mul (hc t).hasDerivAt
  change HasDerivAt (fun z => f z * f z) _ t at h
  rw [hf] at h
  have hn : f t ≠ 0 := hv.scaleT_ne (y := (0,t)) (center_box hv)
  have he := h.unique (hasDerivAt_const _ _)
  apply (mul_eq_zero.mp (show f t * deriv f t = 0 from by linarith)).resolve_left hn

theorem X_base (m : ℝ) : chartX d.base (0,m) = d.frame.X (center d m) :=
  (hv.radial_deriv (m := m) (φ := 0) (center_box hv)).deriv

theorem scaleX (m : ℝ) :
    chartX d.scaleT (0,m) =
      -(d.scaleT (0,m) * (d.frame.ℓ (center d m) * d.frame.k (center d m))) := by
  let z := center d m
  let a := d.scaleT (0,m)
  let f := d.frame
  have hx := center_reg hv m
  have hb : ContDiffAt ℝ ∞ d.base (0,m) := hv.base_smooth (center_box hv)
  have hs : HasDerivAt (fun r => d.scaleT (r,m)) (chartX d.scaleT (0,m)) 0 :=
    ((((scale_period hv hv.width le_rfl).smooth (0,m) ⟨le_rfl,hv.width.le⟩).comp 0
      (f := fun r => (r,m)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp)).hasDerivAt
  have ht := (hv.regular.diff hv.regular.smooth_T hx).hasFDerivAt.comp_hasDerivAt 0
    (hv.radial_deriv (m := m) (φ := 0) (center_box hv))
  have hm : HasDerivAt (fun r => dm d.base (r,m))
      (a • fderiv ℝ f.T z (f.X z) + chartX d.scaleT (0,m) • f.T z) 0 := by
    refine (hs.smul ht).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (neg_neg_of_pos hv.width) hv.width] with r hr
    exact hv.meridian_tangent hr
  have hd := (hv.regular.diff hv.regular.smooth_X hx).hasFDerivAt.comp_hasDerivAt m
    (center_diff hv m)
  have he : chartX (dm d.base) (0,m) = _ := hm.deriv
  rw [commute_chart hb] at he
  have hh : dm (chartX d.base) (0,m) = a • fderiv ℝ f.X z (f.T z) := by
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall (X_base hv))).deriv.trans ?_
    rw [map_smul]
  rw [hh] at he
  have hbr : fderiv ℝ f.T z (f.X z) - fderiv ℝ f.X z (f.T z) =
      (f.ℓ z * f.k z) • f.T z := hv.regular.bracket_XT hx
  have hn : f.T z ≠ 0 := norm_ne_zero_iff.mp ((hv.regular.norm_T hx).trans_ne one_ne_zero)
  apply smul_left_injective ℝ hn
  change _ = -(a * (f.ℓ z * f.k z)) • f.T z
  rw [neg_smul,mul_smul,← hbr,smul_sub,neg_sub]
  exact eq_sub_of_add_eq' he.symm

end QS.FlatFixed
