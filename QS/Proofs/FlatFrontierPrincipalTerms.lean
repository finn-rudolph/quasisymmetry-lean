module

public import QS.Proofs.FlatFrontierInputMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Verify both leading multipliers of the constraint. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

theorem read_Q : s.ev y hy s.Q = -(1+(d.frame.η (d.base y):ℂ))/2 := by
  rw [Q,s.atom_read,qY]
  push_cast
  rfl

theorem read_f : s.ev y hy s.g.f = -(d.frame.ℓ (d.base y):ℂ)*(1+d.frame.η (d.base y)) := by
  change s.ev y hy (s.g.c * (1+(s.geo 0).η)) = _
  rw [map_mul,s.read_c,map_add,map_one,s.read_eta]

theorem read_halfF : s.ev y hy s.halfF =
    -(d.frame.ℓ (d.base y):ℂ)*(1+d.frame.η (d.base y))/2 := by
  rw [halfF,map_mul,s.read_const,s.read_f,div_eq_inv_mul]

theorem principal_E : s.ev y hy s.principalE = slopeQ d y := by
  have hn := Complex.ofReal_ne_zero.mpr (s.valid.regular.ell_pos (s.mem hy)).ne'
  apply mul_left_cancel₀ (neg_ne_zero.mpr hn)
  have he : s.g.c*s.g.ci = 1 := s.p.inv
  rw [principalE,← s.read_c hy,← map_mul,← mul_assoc,he,one_mul,s.read_c,s.read_Q,slopeQ]
  push_cast
  field_simp

private theorem leading_identity (l ρ η w T a : ℂ) (hl : l ≠ 0) (hr : ρ ≠ 0)
    (he : η = ρ^2*w^2) :
    let f := -l*(1+η)
    let p := -(T-a*w)
    (-(-f*w))*a*p - f/2*p^2 - f*(-(ρ^2)⁻¹)*(-(1+η)/2)*a^2 =
      (1+η)/(2*l)*(l^2*((ρ^2)⁻¹*a^2+T^2)) := by
  subst η
  dsimp only
  field_simp
  ring

theorem principal_G (θ γ : Plane → ℝ) (p : Param) :
    let a := (p.2.2:ℂ)
    let b := pole d θ γ (p,y)
    let e := s.ev y hy
    (-(e s.principalX))*a*b - (e s.halfF)*b^2 - e (s.g.f*s.g.B*s.Q)*a^2 =
      (slopeQ d y:ℂ)*slopeG d θ γ p.2 y := by
  have hl := Complex.ofReal_ne_zero.mpr (s.valid.regular.ell_pos (s.mem hy)).ne'
  have hr := Complex.ofReal_ne_zero.mpr (s.valid.regular.rho_pos (s.mem hy)).ne'
  have he : (d.frame.η (d.base y):ℂ) =
      (d.frame.ρ (d.base y):ℂ)^2*(d.frame.pitch (d.base y):ℂ)^2 := by
    rw [Meridian.η,Meridian.pitch]
    push_cast
    field_simp
  dsimp only
  rw [principalX,map_mul,map_mul,map_mul,map_neg,s.read_ω,s.read_halfF,s.read_f,s.read_B,s.read_Q]
  simp only [pole,slopeC,slopeG,slopeQ,FlatCollar.omega,FrontierOrbit.B]
  push_cast
  exact leading_identity _ _ _ _ _ _ hl hr he

end QS.FrontierRows.Strip
