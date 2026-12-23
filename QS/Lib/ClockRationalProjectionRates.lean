module

public import QS.Lib.ClockRationalProjectionShape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The quotient rule for the normalized connection and the Riccati
cancellation. None of the amplitudes needs to be nonzero. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection.End

open Curve

noncomputable section

variable (e : End)

def speed := Complex.I * e.P.n
def J := jets e.P.n e.speed e.form

theorem d2 : euler e.j 2 = 0 := by rw [← map_ofNat C₀ 2,eu_const]

theorem du :
    euler e.j e.u = -2*e.u + 2*(e.y*e.p-e.v) := by
  unfold u p v
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,d2,
    eu_const,e.dy,smul_eq_mul,nsmul_eq_mul,Derivation.map_one_eq_zero]
  ring

theorem dv :
    euler e.j e.v = -(2*C₀ e.S*(-e.y)) - 2*(C₀ e.g-C₀ e.t)*e.y^2 -
      6*C₀ e.S*C₀ e.H*e.y^3 - 4*C₀ e.t*C₀ e.H^2*e.y^4 := by
  unfold v
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    eu_const,e.dy,smul_eq_mul,nsmul_eq_mul,d2]
  ring

theorem riccati :
    -(euler e.j e.v*e.u-e.v*euler e.j e.u)+e.v^2-e.u^2 + e.y^4*C₀ e.P.n^4 =
    2*e.y*e.z := by
  rw [du,dv,n4]
  unfold z p v u
  ring

theorem x_eq (hu : e.u ≠ 0) : e.J.x = C₀ e.j*C₀ e.P.n*e.v/e.u := by
  have hn := e.cn
  have hy := e.ny
  change C₀ e.P.n * e.form.A / e.form.K = _
  unfold form
  dsimp only
  field_simp

theorem p_eq (hu : e.u ≠ 0) :
    e.J.p = C₀ e.j*C₀ e.P.n*e.y*e.p/e.u := by
  have hn := e.cn
  have hy := e.ny
  change flow (Complex.I*e.P.n) e.form.K / (2*e.form.K) + e.J.x = _
  rw [x_eq _ hu,eu_flow e.nj]
  simp only [form,div_eq_mul_inv,Derivation.leibniz_inv,Derivation.leibniz,
    Derivation.leibniz_pow,du,dy,eu_const,smul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

theorem Y_eq (hu : e.u ≠ 0) : e.J.Y = e.z/(C₀ e.P.n*e.y*e.u) := by
  have hn := e.cn
  have hy := e.ny
  change (flow (Complex.I*e.P.n) e.J.x - e.J.x^2 -
    C₀ e.P.n^2*(1-e.form.K⁻¹^2))*e.form.K/(2*C₀ e.P.n) = _
  rw [x_eq _ hu,eu_flow e.nj]
  simp only [form,div_eq_mul_inv,Derivation.leibniz_inv,Derivation.leibniz,eu_const,
    smul_eq_mul,mul_zero,add_zero]
  field_simp
  ring_nf
  simp only [e.j2]
  linear_combination e.riccati

theorem a_eq :
    e.J.a = C₀ e.j*(C₀ (A₁ e.D e.S e.g) - C₀ (A₁ e.D e.S e.t)*C₀ e.H*e.y^2) /
      (e.y*C₀ e.P.n) := by
  have hn := e.cn
  have hy := e.ny
  change flow (Complex.I*e.P.n) e.form.b / C₀ e.P.n = _
  rw [eu_flow e.nj]
  simp only [form,div_eq_mul_inv,Derivation.leibniz_inv,Derivation.leibniz,map_add,
    Derivation.leibniz_pow,dy,eu_const,smul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

theorem c_eq :
    e.J.c₂ = C₀ e.j*(C₀ (A₂ e.D e.g) - C₀ (A₂ e.D e.t)*C₀ e.H^2*e.y^4) /
      (e.y^2*C₀ e.P.n) := by
  have hn := e.cn
  have hy := e.ny
  change flow (Complex.I*e.P.n) e.form.d / (2*C₀ e.P.n) = _
  rw [eu_flow e.nj]
  simp only [form,div_eq_mul_inv,Derivation.leibniz_inv,Derivation.leibniz,map_add,
    Derivation.leibniz_pow,dy,eu_const,smul_eq_mul,nsmul_eq_mul]
  field_simp
  ring

end
end QS.ClockCurve.Rational.Projection.End
