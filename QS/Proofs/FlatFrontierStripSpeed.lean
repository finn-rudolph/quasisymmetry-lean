module

public import QS.Proofs.FlatFrontierStripDeriv
import QS.Proofs.ZeroJoinMeridianCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

/-! Differentiate the signed meridian speed on every level, including
the ends. This is the strip version of FlatFixed.scaleX. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FrontierOrbit
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε)
include s

theorem mem {y : Plane} (hy : y.1 ∈ Icc 0 ε) : d.base y ∈ d.regularSet :=
  base_mem s.valid (box_of s.valid s.le hy)

theorem speed_X {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    chartX d.scaleT y = -(d.scaleT y * (d.frame.ℓ (d.base y) * d.frame.k (d.base y))) := by
  obtain ⟨r,m⟩ := y
  let z := d.base (r,m)
  let a := d.scaleT (r,m)
  let f := d.frame
  have hx := s.mem (y := (r,m)) hy
  have hbox := box_of s.valid s.le hy
  have hb : ContDiffAt ℝ ∞ d.base (r,m) := s.valid.base_smooth hbox
  have hs := xder ((scale_period s.valid s.width s.le).smooth (r,m) hy)
  have ht := (s.valid.regular.diff s.valid.regular.smooth_T hx).hasFDerivAt.comp_hasDerivAt r
    (s.valid.radial_deriv (m := m) (φ := 0) hbox)
  have hm := xder (((base_period s.valid s.le).lift.partialM s.width).smooth (r,m) hy)
  have he : chartX (dm d.base) (r,m) =
      a • fderiv ℝ f.T z (f.X z) + chartX d.scaleT (r,m) • f.T z := by
    refine UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc s.width r hy)
      hm.hasDerivWithinAt ((hs.smul ht).hasDerivWithinAt.congr ?_ ?_)
    · exact fun _ hh => s.valid.meridian_tangent (box_of s.valid s.le hh)
    · exact s.valid.meridian_tangent hbox
  have hd := (s.valid.regular.diff s.valid.regular.smooth_X hx).hasFDerivAt.comp_hasDerivAt m
    (s.valid.tangent (m := m) (φ := 0) hbox)
  rw [mixed hb] at he
  have hh : dm (chartX d.base) (r,m) = a • fderiv ℝ f.X z (f.T z) := by
    have hh' : (fun t => chartX d.base (r,t)) =ᶠ[𝓝 m] fun t => f.X (d.base (r,t)) :=
      Eventually.of_forall fun t => (s.valid.radial_deriv (m := t) (φ := 0) hbox).deriv
    refine (hd.congr_of_eventuallyEq hh').deriv.trans ?_
    rw [map_smul]
    rfl
  rw [hh] at he
  have hbr : fderiv ℝ f.T z (f.X z) - fderiv ℝ f.X z (f.T z) =
      (f.ℓ z * f.k z) • f.T z := s.valid.regular.bracket_XT hx
  have hn : f.T z ≠ 0 := norm_ne_zero_iff.mp ((s.valid.regular.norm_T hx).trans_ne one_ne_zero)
  apply smul_left_injective ℝ hn
  change _ = -(a * (f.ℓ z * f.k z)) • f.T z
  rw [neg_smul,mul_smul,← hbr,smul_sub,neg_sub]
  exact eq_sub_of_add_eq' he.symm

theorem speed_prod : s.speed * s.speedInv = 1 := by
  refine s.ext fun y hy => ?_
  exact mul_inv_cancel₀ (scale_ne s.valid s.le hy)

theorem speed_read {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    s.ev y hy (s.X s.speed) =
      -(FlatFixed.scale d y * ((d.frame.ℓ (d.base y) : ℂ) * d.frame.k (d.base y))) := by
  rw [speed,s.read_X]
  have hs := (xder ((scale_period s.valid s.width s.le).smooth y hy)).ofReal_comp
  rw [s.speed_X hy] at hs
  simpa only [FlatFixed.scale,chartX,Complex.ofReal_neg,Complex.ofReal_mul] using hs.deriv

theorem comm {κ : s.C} (hk : s.X s.speed = -(s.speed * κ)) (a : s.C) :
    s.X (s.T a) = s.T (s.X a) + κ * s.T a := by
  have ha (b : s.C) : s.speed * s.T b = s.M b := by
    change s.speed * (s.speedInv * _) = _
    rw [← mul_assoc,s.speed_prod,one_mul]
  have he := congrArg s.X (ha a)
  rw [s.Xmul,hk,s.commute,← ha] at he
  have he' : s.speed * s.X (s.T a) = s.speed * (s.T (s.X a) + κ * s.T a) := by
    linear_combination he
  apply_fun (s.speedInv * ·) at he'
  rwa [← mul_assoc,← mul_assoc,mul_comm s.speedInv,s.speed_prod,one_mul,one_mul] at he'

end QS.FrontierRows.Strip
