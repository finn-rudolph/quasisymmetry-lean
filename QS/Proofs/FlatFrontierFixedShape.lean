module

public import QS.Proofs.FlatFrontierFixedShell
import QS.Proofs.ZeroJoinMeridianCoefficients
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Recover the normal force identity without differentiating the
equilibrium. Along the join differentiate b Nρ = K − P ρ²/2 and the
constant squared strength. A simple turn cannot contain an open interval,
so continuity removes the factor Tρ. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem radialN_deriv (m : ℝ) :
    HasDerivAt (radialN d) (-(d.scaleT (0,m) * d.frame.k (center d m) * radialT d m)) m := by
  have hr := hv.regular
  have hx := center_reg hv m
  have hd := (hr.diff hr.smooth_T hx).hasFDerivAt.comp_hasDerivAt m (center_diff hv m)
  have he := ((hasDerivAt_const m d.frame.e).inner ℝ hd).neg
  have hf : radialN d = fun z => -inner ℝ d.frame.e (d.frame.T (center d z)) :=
    funext fun z => along_ρ_N hv (center_reg hv z)
  rw [hf]
  refine he.congr_deriv ?_
  rw [map_smul,hr.dT_T hx,inner_zero_left,add_zero,real_inner_smul_right,
    real_inner_smul_right,radialT,along_ρ_T hv hx,mul_assoc]

theorem center_cont {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.regularSet) :
    Continuous (fun t => f (center d t)) :=
  continuous_iff_continuousAt.mpr fun t => (along0 hv hf t).continuousAt

namespace Shell

variable (s : Shell d)

include s

omit hv in
theorem off_turn {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, radialT d t ≠ 0 → f t = g t) (m : ℝ) : f m = g m := by
  by_contra hn
  have hz : radialT d =ᶠ[𝓝 m] fun _ => 0 := by
    filter_upwards [(hf.sub hg).continuousAt.eventually_ne (sub_ne_zero.mpr hn)] with t ht
    exact Classical.byContradiction fun h => ht (sub_eq_zero.mpr (he t h))
  exact s.simple _ hz.self_of_nhds (hz.deriv_eq.trans (deriv_const _ _))

theorem g_eq (m : ℝ) :
    d.frame.g (center d m) = d.frame.η (center d m) * d.frame.t (center d m) := by
  have hr := hv.regular
  have hd := along0 hv (hr.smooth_star.norm_sq ℝ) m
  have he := hd.unique ((hasDerivAt_const m s.F).congr_of_eventuallyEq
    (Eventually.of_forall s.strength))
  have hz := (mul_eq_zero.mp he).resolve_left (hv.scaleT_ne (y := (0,m)) (center_box hv))
  have hh : d.Hcoef (center d m) = 0 := by
    rw [Hcoef,show fderiv ℝ (fun z => ‖d.frame.star z‖ ^ 2) (center d m)
      (d.frame.T (center d m)) = 0 from hz,mul_zero,zero_div]
  rw [H_formula hv (center_reg hv m)] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (radius_pos hv m).ne')

theorem b_deriv (m : ℝ) :
    HasDerivAt (fun m => d.frame.b (center d m))
      (d.scaleT (0,m) * (d.frame.η (center d m) * radialT d m / radius d m *
        d.frame.b (center d m))) m := by
  refine (along0 hv hv.regular.smooth_b m).congr_deriv ?_
  have h := s.g_eq hv m
  rw [g, t, div_eq_iff (hv.regular.b_pos (center_reg hv m)).ne',← mul_div_assoc] at h
  exact congrArg (d.scaleT (0,m) * ·) h

theorem curvature (m : ℝ) :
    d.frame.k (center d m) * d.frame.b (center d m) =
      s.P * radius d m + d.frame.η (center d m) * radialN d m / radius d m *
        d.frame.b (center d m) := by
  have hr := hv.regular
  have hc : Continuous (radius d) := center_cont hv hr.smooth_rho
  have hn : Continuous (radialN d) :=
    continuous_iff_continuousAt.mpr fun t => (radialN_deriv hv t).continuousAt
  refine s.off_turn ((center_cont hv hr.smooth_k).mul (center_cont hv hr.smooth_b))
    ((continuous_const.mul hc).add
      ((((center_cont hv hr.smooth_eta).mul hn).div hc (fun _ => (radius_pos hv _).ne')).mul
        (center_cont hv hr.smooth_b))) ?_ m
  intro t ht
  have h₁ := (radialN_deriv hv t).mul (s.b_deriv hv t)
  have h₂ := (((square_deriv hv t).const_mul s.P).div_const 2).const_sub s.K
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall s.normal))
  apply mul_left_cancel₀ (mul_ne_zero (hv.scaleT_ne (y := (0,t)) (center_box hv)) ht)
  simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply]
  linear_combination -he

theorem ell_k (m : ℝ) :
    d.frame.ℓ (center d m) * d.frame.k (center d m) =
      s.P * squareR d m / (squareR d m*s.F - s.A^2) +
      s.A^2 * (s.K - s.P*squareR d m/2) / (squareR d m*s.F - s.A^2)^2 := by
  have hb := (hv.regular.b_pos (center_reg hv m)).ne'
  have hρ := (radius_pos hv m).ne'
  have he : d.frame.ℓ (center d m) = (d.frame.b (center d m) * radius d m)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hv.regular.ell_mul_b_rho (center_reg hv m))
  have hk := s.curvature hv m
  rw [s.den hv m, ← s.normal m,he,squareR]
  rw [η,pitch,Meridian.L,s.pairing m] at hk
  unfold radius at *
  field_simp at hk ⊢
  linear_combination hk

end Shell
end QS.FlatFixed
