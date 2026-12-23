module

public import QS.Proofs.FlatFrontierFixedShape
public import QS.Proofs.FlatFrontierMixed
import QS.Proofs.ZeroJoinMeridianCoefficients
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The pressure pivot and simplicity of zeros of the d coefficient
of the first transported observation, by `IsodynamicJoinGeometry`. Throughout, S = Ld itself can
be used in the inverse bound. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology Meridian FlatCollar FrontierStrip FlatFixed
open scoped ContDiff

noncomputable section

def beta (d : FlatCollar) (x : E3) := d.frame.k x - d.frame.η x * d.frame.z x

def onAxis (d : FlatCollar) (t : ℝ) :=
  let x := center d t
  8 * (d.frame.ℓ x * (1+d.frame.η x) * (d.frame.ρ x ^ 2)⁻¹) *
    (1+d.frame.η x) * beta d x / d.frame.ρ x

end

variable {d : FlatCollar} (hv : d.Valid) (s : Shell d)

theorem eta_pos (x : E3) : 0 < 1+d.frame.η x := by
  have he : 0 ≤ d.frame.η x := by
    rw [Meridian.η,Meridian.pitch,← mul_div_assoc,← sq]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

include hv

theorem onAxis_diff (t : ℝ) : DifferentiableAt ℝ (onAxis d) t := by
  have hr := hv.regular
  have hy : DifferentiableAt ℝ (fun m => d.frame.ρ (center d m)) t :=
    (along0 hv hr.smooth_rho t).differentiableAt
  have he : DifferentiableAt ℝ (fun m => 1+d.frame.η (center d m)) t :=
    (along0 hv hr.smooth_eta t).differentiableAt.const_add _
  have hb : DifferentiableAt ℝ (fun m => beta d (center d m)) t :=
    (along0 hv (hr.smooth_k.sub (hr.smooth_eta.mul hr.smooth_z)) t).differentiableAt
  have hn := (radius_pos hv t).ne'
  exact (((differentiableAt_const _).mul
    (((along0 hv hr.smooth_ell t).differentiableAt.mul he).mul
      ((hy.pow 2).inv (pow_ne_zero _ hn)))).mul he |>.mul hb).div hy hn

include s

theorem beta_ne (t : ℝ) : beta d (center d t) ≠ 0 := by
  have h := s.curvature hv t
  have he : beta d (center d t) * d.frame.b (center d t) = s.P * radius d t := by
    change (d.frame.k (center d t) -
      d.frame.η (center d t) * (radialN d t / radius d t)) * _ = _
    rw [sub_mul,h,mul_div_assoc,add_sub_cancel_right]
  exact left_ne_zero_of_mul (he ▸ (mul_ne_zero s.pressure_ne (radius_pos hv t).ne') :
    beta d (center d t) * d.frame.b (center d t) ≠ 0)

theorem onAxis_ne (t : ℝ) : onAxis d t ≠ 0 := by
  have hr := hv.regular
  have hx := center_reg hv t
  have h₁ := hr.ell_pos hx
  have h₂ := hr.rho_pos hx
  have h₃ := beta_ne hv s t
  have h₄ := eta_pos (d := d) (center d t)
  unfold onAxis
  dsimp only
  positivity

theorem simple_coord {u : Plane → ℝ} (hu : ∀ t, u (0,t) = onAxis d t * radialT d t)
    (t : ℝ) (hz : u (0,t) = 0) : dm u (0,t) ≠ 0 := by
  have ht := (mul_eq_zero.mp ((hu t).symm.trans hz)).resolve_left (onAxis_ne hv s t)
  have he := s.simple t ht
  change deriv (fun z => u (0,z)) t ≠ 0
  rw [funext hu,deriv_fun_mul (onAxis_diff hv t) (differentiableAt_of_deriv_ne_zero he),ht,
    mul_zero,zero_add]
  exact mul_ne_zero (onAxis_ne hv s t) he

end QS.FrontierOrbit
