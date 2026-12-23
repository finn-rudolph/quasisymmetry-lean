module

public import QS.Proofs.FlatFrontierFixedPrimitive
public import QS.Proofs.FlatFrontierFixedShape
public import QS.Proofs.FlatFrontierFixedRate
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The derivative of the phase signal is a quadratic polynomial in x Φ − A² times a nowhere
vanishing factor. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped ContDiff

theorem signal_algebra (v z z' K P A A' F' : ℝ) {x b F : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hF : 0 < F) (hD : 0 < x*F-A^2) :
    let D := x*F-A^2
    let U := K-P*x/2
    let x' := 2*x*U/D
    let L := (x*F'-2*A*A')/(2*D)+A^2*U/D^2
    let M := P*x/D+A^2*U/D^2
    ((v*((A'*x-A*x')/x^2)+z')*b - (v*(A/x)+z)*(L*b))/b^2 -
      M * (v * (A/b/x) + z/b) =
      ((z'-(P+F'/2)*z/F)*D^2 +
        (v*F+A*z)*((A'-F'*A/(2*F))*D + A*(A^2*P-2*K*F)/F)) / (b*D^2) := by
  dsimp only
  field_simp
  ring

namespace Shell

variable {d : FlatCollar} (s : Shell d) (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

noncomputable section

def zetaX (k : ℤ × ℤ) (p : Plane) (F₁ : ℝ) :=
  F₁ * skew d k p d.t₀ + s.F * (deriv (skew d k p) d.t₀ * (d.w d.t₀)⁻¹)

def poly (k : ℤ × ℤ) (p : Plane) (F₁ D : ℝ) :=
  (s.zetaX k p F₁ - (s.P+F₁/2)*s.zeta k p/s.F)*D^2 +
    s.top k p * ((deriv d.A 0-F₁*s.A/(2*s.F))*D + s.A*(s.A^2*s.P-2*s.K*s.F)/s.F)

def rate (k : ℤ × ℤ) (p : Plane) (F₁ x : ℝ) :=
  d.scaleT (0,0) * (s.poly k p F₁ (x*s.F-s.A^2) /
    (Real.sqrt ((x*s.F-s.A^2)/x) * (x*s.F-s.A^2)^2))

end

include hv

theorem b_sqrt (m : ℝ) :
    Real.sqrt ((squareR d m*s.F-s.A^2)/squareR d m) = d.frame.b (center d m) := by
  rw [s.den_b hv,mul_div_cancel_right₀ _ (s.x_pos m).ne',
    Real.sqrt_sq (hv.regular.b_pos (center_reg hv m)).le]

include hG hk

theorem z_rate {F₁} (hr : StrengthRate d F₁) (p : Plane) (m) :
    HasDerivAt (fun z => ‖d.frame.star (ray d m z)‖^2 * skew d k p (d.s (G (ray d m z))))
      (s.zetaX k p F₁) 0 := by
  have ht := label_jet hv hG m
  have hs := ((skew_smooth hv hk p ((ht.1.symm) ▸ hv.frontier.mem :
    d.s (G (d.base (0,m))) ∈ d.I)).differentiableAt (by simp)).hasDerivAt.comp 0 ht.2
  refine ((hr m).mul hs).congr_deriv ?_
  change F₁ * skew d k p (d.s (G (d.base (0,m)))) + ‖d.frame.star (center d m)‖^2 *
    (deriv (skew d k p) (d.s (G (d.base (0,m)))) * _) = _
  rw [ht.1,s.strength]
  rfl

theorem target_deriv {F₁} (hr : StrengthRate d F₁) (p : Plane) (m) :
    let x := squareR d m
    let b := d.frame.b (center d m)
    let x' := 2*x*(s.K-s.P*x/2)/(x*s.F-s.A^2)
    deriv (target d G k p m) 0 =
      ((p.2 * ((deriv d.A 0*x - s.A*x')/x^2) + s.zetaX k p F₁)*b -
        (p.2 * (s.A/x)+s.zeta k p)*(s.logB F₁ x*b))/b^2 := by
  have h := ((((pairing_rate hv m).div (s.x_rate hv m) (s.x_pos m).ne').const_mul p.2).add
    (s.z_rate hv hG hk hr p m)).div (s.b_rate hv hr m) (hv.regular.b_pos (center_reg hv m)).ne'
  have he : target d G k p m = fun z =>
      (p.2 * (d.frame.A (ray d m z) / d.frame.ρ (ray d m z)^2) +
      ‖d.frame.star (ray d m z)‖^2 * skew d k p (d.s (G (ray d m z))))/d.bRef (z,m) := by
    funext z
    unfold target omega pitch Meridian.L bRef ray
    simp only [div_eq_mul_inv]
    ring
  refine (h.congr_of_eventuallyEq (EventuallyEq.of_eq he)).deriv.trans ?_
  change ((p.2*((deriv d.A 0*squareR d m-d.frame.A (center d m)*_)/_) +
    s.zetaX k p F₁)*_ - (p.2*(d.frame.A (center d m)/squareR d m) +
    ‖d.frame.star (center d m)‖^2 * skew d k p (d.s (G (d.base (0,m))))) * _) / _ = _
  rw [s.strength,s.pairing,(label_jet hv hG m).1]
  rfl

include hθ

theorem signal_rate {F₁} (hr : StrengthRate d F₁) (p : Plane) (m) :
    HasDerivAt (signal θ γ p) (s.rate k p F₁ (squareR d m)) m := by
  refine (signal_deriv hv hG hk hθ m p (slope_jet hv hG hk hθ m p).2).congr_deriv ?_
  rw [s.target_deriv hv hG hk hr p m,s.ell_k hv m,s.slopeT_eq hv hG hk hθ,
    scale_constant hv m 0,rate,s.b_sqrt hv]
  exact congrArg (d.scaleT (0,0) * ·) (signal_algebra p.2 (s.zeta k p) (s.zetaX k p F₁)
    s.K s.P s.A (deriv d.A 0) F₁ (s.x_pos m) (hv.regular.b_pos (center_reg hv m))
    s.strength_pos (s.den_pos (s.mem m)))

end Shell
end QS.FlatFixed
