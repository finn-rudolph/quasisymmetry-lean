module

public import QS.Proofs.ZeroJoinHighSystem
import Mathlib.Tactic.Ring

/-! The three commutations on y,d,u, in scaled form. Keeping tails as
separate expressions makes it possible to take a further derivative without
assuming a bound on the unweighted transverse derivatives of s or H. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R] {a : Scale R} {g : Data R}
  {p : Frame a g} {z : State R}

namespace Scale

theorem h_cancel (a : Scale R) {x y : R} (h : a.h*x = a.h*y) : x = y := by
  simpa only [← mul_assoc,mul_comm a.l a.h,a.hl,one_mul] using congrArg (a.l*·) h

end Scale

namespace Frame

variable (p z)

def eTail :=
  p.X g.β*z.d + g.β*z.l g a.h + p.X g.γ*z.u + a.h*(p.X g.α*z.y) +
    g.α*(g.jd*z.d + g.ju*z.u + a.h*(g.jy*z.y)) -
    p.T g.jd*z.d - p.T g.ju*z.u - g.ju*z.q g a.h - a.h*(p.T g.jy*z.y) -
    g.jy*p.D z.y - g.κ*p.D z.y

def vTail := g.f*(g.py*z.y) + p.D (z.l g a.h) + g.κ*z.e

def sTail :=
  p.X g.B*z.y + g.B*(g.jy*z.y) + a.h*(p.X g.pd*z.d) + a.h*(g.pd*z.l g a.h) +
    a.h*(p.X g.pu*z.u) + a.h*(a.h*(p.X g.py*z.y)) + g.py*p.V z.y - g.κ*p.D z.u

def sMain := g.I*z.H + g.C p.T*z.d + g.V₁*z.u + g.pu*z.s

def wMain := g.I*z.r + g.A*(g.C p.T*g.f*z.u + g.V₁*g.c*g.B*z.d +
    (g.V₁-g.m)*z.s) + g.pu*z.w

end Frame

namespace Rows

variable (r : Rows p z)
include r

private theorem Dj :
    p.D (z.j g a.h) = g.jd*z.e + g.ju*(g.B*z.y) +
      a.h*(p.T g.δ*z.H + p.T g.jd*z.d + p.T g.ju*z.u + g.ju*z.q g a.h +
        a.h*(p.T g.jy*z.y) + g.jy*p.D z.y) := by
  unfold State.j
  simp only [map_add,p.D_h,p.D_mul,r.DH,r.Dd,r.Du]
  ring

theorem De_raw :
    g.c*p.D z.e = g.β*g.f*z.u + g.γ*(z.s + g.c*g.B*z.d) +
      a.h*(g.α*g.c*z.e+(-g.m-g.ju*g.B)*z.y) +
      a.h*(a.h*(g.c*g.H*z.H + p.eTail z)) := by
  have he := p.bracket z.y
  conv_lhs at he =>
    rw [r.Dy,map_add,map_add,p.V_mul,p.V_mul,p.V_h,p.V_mul,r.Vd,r.Vu,r.Vy]
  conv_rhs at he =>
    rw [r.Vy,map_add,p.D_mul,p.D_h,r.Dj]
  rw [← p.id.defect]
  unfold Frame.eTail
  have hj : p.T g.c = -g.jd := eq_neg_of_add_eq_zero_left p.id.jd
  rw [hj] at he
  unfold State.j at he
  apply sub_eq_zero.mp
  convert (sub_eq_zero.mpr he.symm) using 1
  ring

theorem De :
    p.D z.e = g.J*z.u + g.γ*g.B*z.d + g.A*g.H*z.s +
      a.h*(g.α*z.e + g.M*z.y) +
      a.h*(a.h*(g.H*z.H + g.ci*p.eTail z)) := by
  have C (x : R) : g.ci*(g.c*x) = x := by rw [← mul_assoc,mul_comm g.ci,p.id.inv,one_mul]
  rw [← C (p.D z.e),r.De_raw]
  unfold Data.J Data.M Data.γ
  calc _ = g.ci*g.β*g.f*z.u + (g.ci*g.c)*(g.A*g.H*g.c*g.B*z.d+g.A*g.H*z.s) +
        a.h*((g.ci*g.c)*(g.α*z.e) + g.ci*(-g.m-g.ju*g.B)*z.y) +
        a.h*(a.h*((g.ci*g.c)*(g.H*z.H)+g.ci*p.eTail z)) := by ring
    _ = _ := by rw [mul_comm g.ci g.c,p.id.inv]; ring

theorem Ve :
    p.V z.e = g.f*g.B*z.y + a.h*(g.U₁*z.d+g.U₂ p.T*z.u) +
      a.h*(a.h*p.vTail z) := by
  have he := p.bracket z.d
  rw [r.Dd,r.Vd,map_add,p.D_mul,p.D_h,p.D_h,r.Du] at he
  rw [he]
  unfold Data.U₁ Data.U₂ Frame.vTail State.q
  ring

theorem Ps : p.P z.s = p.sMain z + a.h*p.sTail z := by
  have he := p.bracket z.u
  conv_lhs at he =>
    rw [r.Du,map_add,p.V_mul,p.V_h]
    unfold State.q
    rw [map_add,map_add,p.V_mul,p.V_mul,p.V_h,p.V_mul,r.Vd,r.Vu]
  conv_rhs at he =>
    rw [r.Vu,map_add,p.D_mul,r.Dd]
  apply a.h_cancel
  rw [← p.D_eq]
  unfold Frame.sMain Frame.sTail Data.I Data.C Data.V₁
  rw [r.Vy,State.j] at he ⊢
  apply sub_eq_zero.mp
  convert (sub_eq_zero.mpr he.symm) using 1
  ring

end Rows
end QS.Meridian.High
