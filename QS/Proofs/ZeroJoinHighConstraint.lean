module

public import QS.Proofs.ZeroJoinHighClosure
import Mathlib.Tactic.Ring

/-! The constraint from commuting on e. The leading and subleading terms give the first constraint.
The remaining terms are explicitly in h² times the scaled span.
The transport of that span has already been checked. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R] {a : Scale R} {g : Data R}
  {p : Frame a g} {z : State R}

namespace Frame

variable (p z)

def leftTail :=
  p.X g.J*z.u + p.X (g.γ*g.B)*z.d + (g.γ*g.B)*z.l g a.h + p.X (g.A*g.H)*z.s +
  a.h*(p.X g.α*z.e) + g.α*(g.U₁*z.d+g.U₂ p.T*z.u + a.h*p.vTail z) +
  a.h*(p.X g.M*z.y) + g.M*z.j g a.h + a.h*(a.h*(p.X g.H*z.H)) + p.V (g.ci*p.eTail z)

def rightTail :=
  p.T g.U₁*z.d + p.T (g.U₂ p.T)*z.u + g.U₂ p.T*z.q g a.h + p.D (p.vTail z)

def rem := p.leftTail z - p.rightTail z - g.κ*p.D z.e

end Frame

namespace Rows

variable (r : Rows p z)
include r

theorem VDe :
    p.V (p.D z.e) = g.J*z.s + g.H*z.w + g.J*(g.c*g.B*z.d) + g.γ*g.B*(g.f*z.u) +
      a.h*(g.α*(g.f*g.B*z.y)+g.M*(g.c*z.e)) + a.h*(a.h*p.leftTail z) := by
  rw [r.De,map_add,map_add,map_add,map_add,p.V_mul,p.V_mul,p.V_mul,p.V_h,
    map_add,p.V_mul,p.V_mul,p.V_h,p.V_h,map_add,p.V_mul,r.Vu,r.Vd,r.Ve,r.Vy,r.w]
  unfold Frame.leftTail
  ring

theorem DVe :
    p.D (p.V z.e) = g.f*g.B*(g.β*z.d+g.γ*z.u) +
      a.h*(p.T (g.f*g.B)*z.y+g.f*g.B*(g.α*z.y)+g.U₁*z.e+g.U₂ p.T*(g.B*z.y)) +
      a.h*(a.h*p.rightTail z) := by
  rw [r.Ve,map_add,map_add,p.D_mul,p.D_h,map_add,p.D_mul,p.D_mul,p.D_h,p.D_h,r.Dy,r.Dd,r.Du]
  unfold Frame.rightTail
  ring

theorem constraint :
    g.J*z.s + g.H*z.w + a.h*(g.CY p.T*z.y+g.CE*z.e + a.h*p.rem z) = 0 := by
  have h := p.bracket z.e
  rw [r.VDe,r.DVe] at h
  have hj : g.J*(g.c*g.B*z.d) = g.f*g.B*(g.β*z.d) := by
    unfold Data.J
    calc _ = g.c*g.ci*(g.f*g.B*(g.β*z.d)) := by ring
      _ = _ := by rw [p.id.inv,one_mul]
  rw [hj] at h
  unfold Frame.rem Data.CY Data.CE
  convert sub_eq_zero.mpr h using 1
  ring

theorem bRem : a.B z.all (p.rem z) := by
  have h₁ := ((z.bu a).mul (p.xc p.b.J)).add ((z.bd a).mul (p.xc (a.C.mul_mem p.b.γ p.b.B)))
  have h₂ := ((h₁.add (r.tl.b.mul (a.C.mul_mem p.b.γ p.b.B))).add
    ((z.bs a).mul (p.xc (a.C.mul_mem p.b.A p.b.H)))).add (((z.be a).mul (p.xc p.b.α)).mul a.hc)
  have h₃ := (((z.bd a).mul p.b.U₁).add ((z.bu a).mul (p.b.U₂ p.toTransport))).add (r.bVT.mul a.hc)
  have hj : a.B z.all (z.j g a.h) := ((((z.bH a).mul p.b.δ).add ((z.bd a).mul p.b.jd)).add
    ((z.bu a).mul p.b.ju)).add (((z.by₀ a).mul p.b.jy).mul a.hc)
  have h₄ : a.B z.all (p.leftTail z) :=
    ((((h₂.add (h₃.mul p.b.α)).add (((z.by₀ a).mul (p.xc p.b.M)).mul a.hc)).add
      (hj.mul p.b.M)).add ((((z.bH a).mul (p.xc p.b.H)).mul a.hc).mul a.hc)).add
      (r.bET.mul p.b.ci).v
  have h₅ : a.B z.all (p.rightTail z) :=
    ((((z.bd a).mul (p.tc p.b.U₁)).add ((z.bu a).mul (p.tc (p.b.U₂ p.toTransport)))).add
      (r.tq.b.mul (p.b.U₂ p.toTransport))).add r.bDVT
  exact (h₄.sub h₅).sub (r.bDe.mul p.b.κ)

theorem obs : a.Low z.all (g.J*z.s+g.H*z.w) := by
  rw [eq_neg_of_add_eq_zero_left r.constraint,← mul_neg]
  exact ((((z.by₀ a).mul (p.b.CY p.toTransport)).add ((z.be a).mul p.b.CE)).add
    (r.bRem.mul a.hc)).neg.low

theorem first :
    a.Low z.all (p.T g.J*z.s+g.J*p.sMain z + (p.T g.H*z.w+g.H*p.wMain z) +
      (g.CY p.T*(g.β*z.d+g.γ*z.u)+g.CE*(g.J*z.u + g.γ*g.B*z.d + g.A*g.H*z.s))) := by
  have h := congrArg p.P r.constraint
  rw [map_zero,map_add,map_add,p.prod,p.prod,p.prod a.h,p.th,zero_mul,zero_add,
    ← p.D_eq,map_add,map_add,p.D_mul,p.D_mul,p.D_h] at h
  have h₁ : a.Low z.all (p.P z.s - p.sMain z) := by
    rw [r.Ps,add_sub_cancel_left]; exact r.bST.b.low
  have h₂ : a.Low z.all (p.D z.y - (g.β*z.d+g.γ*z.u)) := by
    rw [r.Dy,add_sub_cancel_left]; exact ((z.by₀ a).mul p.b.α).low
  have h₃ : a.Low z.all (p.D z.e - (g.J*z.u + g.γ*g.B*z.d + g.A*g.H*z.s)) := by
    rw [r.De,add_assoc (g.J*z.u + g.γ*g.B*z.d + g.A*g.H*z.s),add_sub_cancel_left]
    exact ((((z.be a).mul p.b.α).add ((z.by₀ a).mul p.b.M)).low).add
      (((((z.bH a).mul p.b.H).add (r.bET.b.mul p.b.ci)).mul a.hc).low)
  have h₄ := ((h₁.mul p.b.J).add (r.bPw.2.mul p.b.H)).add
    (((((z.by₀ a).mul (p.tc (p.b.CY p.toTransport))).low.add (h₂.mul (p.b.CY p.toTransport))).add
      (((z.be a).mul (p.tc p.b.CE)).low.add (h₃.mul p.b.CE))).add (r.stable r.bRem).low)
  have h₀ : a.Low z.all 0 := by unfold Scale.Low; rw [mul_zero]; exact .zero
  convert h₀.sub h₄ using 1
  rw [← h,p.D_eq (p.rem z)]
  ring

end Rows
end QS.Meridian.High
