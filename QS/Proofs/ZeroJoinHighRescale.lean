module

public import QS.Proofs.ZeroJoinHighReduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Change of variables from the modes of the first-order system to the eight scaled variables. -/

@[expose] public section

namespace QS.Meridian.High

variable {R : Type} [CommRing R] {a : Scale R} {g : Data R}

structure Initial (p : Frame a g) (Y D U H : R) : Prop where
  Py : p.P Y = g.β*D + g.γ*U + g.α*Y
  Pu : p.P U = g.B*(a.l^2*Y) + (g.pd*D + g.pu*U + g.py*Y)
  Xy : p.X Y = g.c*p.P D + (g.δ*H + g.jd*D + g.ju*U + g.jy*Y)
  Xd : p.X D = g.f*(a.l^2*U) + (g.ld*D + g.lu*U + g.ly*Y)
  PH : p.P H = 0
  ta : p.T g.A = 0

namespace Initial

variable (p : Frame a g) (Y D U H : R)

def rescale : State R :=
  let s := p.V (a.h*U) - g.c*g.B*(a.h*D)
  { y := Y
    d := a.h*D
    u := a.h*U
    e := p.D (a.h*D)
    s := s
    w := a.h*(a.h*p.V (a.h*H)) + g.A*p.V s
    H := a.h*H
    r := g.A*p.V (a.h*H) }

variable {p Y D U H} (h : Initial p Y D U H)
include h

theorem rows : Rows p (rescale p Y D U H) := by
  have he : a.h^2*a.l^2 = 1 := by rw [← mul_pow,a.hl,one_pow]
  constructor
  · simp only [rescale,p.D_eq,h.Py]
    ring
  · rfl
  · simp only [rescale,p.D_h,p.D_eq,h.Pu,State.q]
    linear_combination g.B*Y*he
  · simp only [rescale,p.V_h,p.V_eq,h.Xd,State.l]
    linear_combination a.h*g.f*U*he
  · simp only [rescale,p.V_eq,h.Xy,p.D_h,p.D_eq,State.j]
    ring
  · simp only [rescale,sub_add_cancel]
  · simp only [rescale,p.D_h,p.D_eq,h.PH,mul_zero]
  · rfl
  · rfl
  · exact h.ta

theorem zero (hf : g.Detect a p.T) : Y = 0 ∧ D = 0 ∧ U = 0 := by
  obtain ⟨hy,hd,hu⟩ := h.rows.vanish hf
  exact ⟨hy,a.h_cancel (by rw [mul_zero]; exact hd),a.h_cancel (by rw [mul_zero]; exact hu)⟩

end Initial
end QS.Meridian.High
