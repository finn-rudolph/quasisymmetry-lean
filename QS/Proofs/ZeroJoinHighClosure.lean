module

public import QS.Proofs.ZeroJoinHighBounds
import Mathlib.Tactic.Ring

/-! Closing the two differentiated defect variables. The identity pu = A bar
is used without cancellation of A, so this includes the whole zero set. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R] {a : Scale R} {g : Data R}
  {p : Frame a g} {z : State R}

namespace Frame

theorem transverse (p : Frame a g) (x : R) :
    p.P (p.V x) = p.V (p.P x) - a.h*(a.h*(g.κ*p.P x)) - g.m*x := by
  have h := p.bracket x
  rw [p.D_eq,p.V_h,p.D_eq] at h
  apply a.h_cancel
  rw [mul_sub,mul_sub,h]
  ring

def wTail (p : Frame a g) (z : State R) :=
  g.A*p.V (p.sTail z) + a.h*(g.A*(p.X g.I*z.H + p.X (g.C p.T)*z.d +
    p.X g.V₁*z.u + p.X g.pu*z.s + g.C p.T*z.l g a.h - g.κ*p.P z.s) -
    g.m*z.H - g.bar*z.r)

end Frame

namespace Rows

variable (r : Rows p z)
include r

theorem PH : p.P z.H = 0 := a.h_cancel (by rw [← p.D_eq,r.DH,mul_zero])

theorem Pr : p.P z.r = -g.A*g.m*z.H := by
  rw [r.r,p.prod,r.ta,p.transverse,r.PH,map_zero]
  ring

theorem Pw :
    p.P z.w = p.wMain z + a.h*p.wTail z := by
  have e : p.P z.w = a.h*(a.h*(-g.m*z.H)) +
      g.A*(p.V (p.P z.s) - a.h*(a.h*(g.κ*p.P z.s)) - g.m*z.s) := by
    rw [r.w,map_add,p.prod,p.prod a.h,p.prod g.A,p.th,r.ta,p.transverse,p.transverse,
      r.PH,map_zero]
    ring
  conv at e =>
    rhs
    arg 2
    arg 2
    lhs
    lhs
    rw [r.Ps,map_add,p.V_h]
    unfold Frame.sMain
    rw [map_add,map_add,map_add,p.V_mul,p.V_mul,p.V_mul,p.V_mul,r.Vd,r.Vu]
  rw [e,Frame.wMain,Frame.wTail,r.w,r.r,p.id.bar]
  ring

theorem bPw : a.B z.all (p.P z.w) ∧ a.Low z.all (p.P z.w - p.wMain z) := by
  have hc := p.b.C p.toTransport
  have h₁ := (((((z.bH a).mul (p.xc p.b.I)).add ((z.bd a).mul (p.xc hc))).add
    ((z.bu a).mul (p.xc p.b.V₁))).add ((z.bs a).mul (p.xc p.b.pu))).add (r.tl.b.mul hc)
  have h₂ : a.B z.all (p.wTail z) := r.bST.v.add
    (((((h₁.sub (r.bPs.mul p.b.κ)).mul p.b.A).sub ((z.bH a).mul p.b.m)).sub
      ((z.br a).mul p.b.bar)).mul a.hc)
  have h₃ : a.B z.all (p.wMain z) :=
    (((z.br a).mul p.b.I).add (((((z.bu a).mul (a.C.mul_mem hc p.b.f)).add
      ((z.bd a).mul (a.C.mul_mem (a.C.mul_mem p.b.V₁ p.b.c) p.b.B))).add
      ((z.bs a).mul (a.C.sub_mem p.b.V₁ p.b.m))).mul p.b.A)).add ((z.bw a).mul p.b.pu)
  rw [r.Pw,add_sub_cancel_left]
  exact ⟨h₃.add h₂.low.b,h₂.low⟩

theorem bPr : a.B z.all (p.P z.r) := by
  rw [r.Pr]
  exact (z.bH a).mul (a.C.mul_mem (a.C.neg_mem p.b.A) p.b.m)

theorem stable : p.toTransport.Stable z.all := by
  apply p.stable
  intro x hx
  simp only [State.all,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r.tDy.b
  · change a.B _ (p.D _)
    rw [r.Dd]
    exact z.be a
  · exact r.tDu.b
  · exact r.bDe
  · exact r.bPs.low.b
  · exact r.bPw.1.low.b
  · rw [r.PH,mul_zero]; exact .zero
  · exact r.bPr.low.b

theorem bDVT : a.B z.all (p.D (p.vTail z)) := r.stable r.bVT

end Rows
end QS.Meridian.High
