module

public import QS.Proofs.FlatFrontierFrame
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.ZeroJoinFixedChart
import QS.Proofs.ZeroJoinMeridianPitch
import QS.Proofs.ZeroJoinMeridianEquiv
import QS.Proofs.PropagateFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The meridional velocity has no azimuthal component. The unit azimuthal
field E is constant on the initial meridian, then constant along each flux ray. -/

@[expose] public section

namespace QS.FlatCollar

open Set Filter Topology
open scoped ContDiff

noncomputable def scaleT (d : FlatCollar) (y : ℝ × ℝ) :=
  inner ℝ (deriv (fun z => d.χ (y.1,z,0)) y.2) (d.frame.T (d.base y))

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem Valid.azimuth_const :
    ∃ a : E3, ∀ r ∈ Icc (-d.ε) d.ε, ∀ m : ℝ, d.frame.E (d.χ (r,m,0)) = a := by
  obtain ⟨a,ha,hae,hm⟩ := hv.meridian
  have hc : ‖cross d.e a‖ = 1 := by
    have hh := norm_cross_sq_eq d.e a
    rw [real_inner_comm a d.e,hae,hv.frontier.unit,ha] at hh
    nlinarith [norm_nonneg (cross d.e a)]
  refine ⟨cross d.e a,fun r hr m => ?_⟩
  let f (z : ℝ) := d.frame.E (d.χ (z,m,0))
  have hd (z) (hz : z ∈ Icc (-d.ε) d.ε) : HasFDerivAt f (0 : ℝ →L[ℝ] E3) z := by
    have hx := hv.regular_chart (y := (z,m,0)) ⟨hz,trivial⟩
    have h := (hv.regular.diff hv.regular.smooth_E hx).hasFDerivAt.comp_hasDerivAt z
      (hv.radial_deriv (m := m) (φ := 0) hz)
    rw [hv.regular.dE_X hx] at h
    exact hasFDerivAt_iff_hasDerivAt.mpr h
  have he : f r = f 0 := by
    refine (convex_Icc _ _).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) ?_
      hr ⟨neg_nonpos.mpr hv.width.le,hv.width.le⟩
    intro z hz
    exact (hd z hz).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc (neg_lt_self hv.width) z hz)
  obtain ⟨s,t,hs,hm'⟩ := (hm m).2
  have hR : d.frame.R (d.χ (0,m,0)) = s • cross d.e a := by
    change cross d.e (d.χ (0,m,0) - d.o) = _
    rw [hm',show d.o + s • a + t • d.e - d.o = s • a + t • d.e by abel,
      cross_add_right',cross_smul_right',cross_smul_right',cross_self_eq_zero,smul_zero,add_zero]
  change f r = _
  rw [he]
  simp only [f,Meridian.E,Meridian.ρ,hR,norm_smul,Real.norm_eq_abs,abs_of_pos hs,hc,mul_one]
  exact inv_smul_smul₀ hs.ne' _

theorem Valid.meridian_tangent {r m : ℝ} (hr : r ∈ Icc (-d.ε) d.ε) :
    deriv (fun z => d.χ (r,z,0)) m = d.scaleT (r,m) • d.frame.T (d.base (r,m)) := by
  let w := deriv (fun z => d.χ (r,z,0)) m
  let x := d.χ (r,m,0)
  have hx : x ∈ d.regularSet := hv.regular_chart ⟨hr,trivial⟩
  have hm : HasDerivAt (fun z => d.χ (r,z,0)) w m :=
    (hv.meridian_deriv hr).differentiableAt.hasDerivAt
  have hE : inner ℝ w (d.frame.E x) = 0 := by
    obtain ⟨a,ha⟩ := hv.azimuth_const
    have he := (hv.regular.diff hv.regular.smooth_E hx).hasFDerivAt.comp_hasDerivAt m hm
    have h0 : fderiv ℝ d.frame.E x w = 0 := he.unique
      ((hasDerivAt_const _ a).congr_of_eventuallyEq (Eventually.of_forall (ha r hr)))
    rw [← Meridian.Fixed.Chart.dE hv.regular hx w,h0,inner_zero_left]
  have hN : inner ℝ w (d.frame.N x) = 0 := by
    have hp := (hv.regular.diff hv.regular.smooth hx).hasFDerivAt.comp_hasDerivAt m hm
    have h0 : fderiv ℝ d.frame.ψ x w = 0 := hp.unique
      ((hasDerivAt_const _ r).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hv.chart (r,z,0) ⟨hr,trivial⟩).2.2.2.1))
    rw [real_inner_comm,Meridian.N,real_inner_smul_left,← fderiv_eq_inner_gradient,h0,mul_zero]
  have h := hv.regular.expand hx w
  rw [hE,hN,zero_smul,zero_smul,add_zero,add_zero] at h
  exact h

theorem Valid.scaleT_ne {y : ℝ × ℝ} (hy : y.1 ∈ Icc (-d.ε) d.ε) : d.scaleT y ≠ 0 := by
  intro h
  have hd := (hv.meridian_deriv (m := y.2) (φ := 0) hy).deriv.symm.trans
    (hv.meridian_tangent hy)
  rw [show d.scaleT (y.1,y.2) = 0 from h,zero_smul] at hd
  have hi := (hv.chart (y.1,y.2,0) ⟨hy,trivial⟩).2.1.1
  have he : ((0,1,0) : ℝ × ℝ × ℝ) = 0 := hi (hd.trans (map_zero _).symm)
  simp at he

theorem Valid.tangent {r m φ : ℝ} (hr : r ∈ Icc (-d.ε) d.ε) :
    HasDerivAt (fun z => d.χ (r,z,φ)) (d.scaleT (r,m) • d.frame.T (d.χ (r,m,φ))) m := by
  have hx := hv.regular_chart (y := (r,m,0)) ⟨hr,trivial⟩
  have hd := (hasFDerivAt_rotatePoint d.o d.e φ _).comp_hasDerivAt m
    (hv.meridian_deriv (m := m) (φ := 0) hr).differentiableAt.hasDerivAt
  rw [hv.meridian_tangent hr,map_smul,rotateCLM_apply] at hd
  have hT : d.frame.T (d.χ (r,m,φ)) = rotateVector d.e φ (d.frame.T (d.base (r,m))) := by
    rw [hv.rotation r hr m φ]
    exact hv.regular.equiv_T hx φ
  rw [hT]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z => hv.rotation r hr z φ)

end QS.FlatCollar
