module

public import QS.Lib.IndependentClockDimensionVerticalRank
public import QS.Lib.IndependentClockDimensionShellSystem
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Linearize the homogeneous system in a square-zero normal ideal.
The chart uses the radial rate as scale. -/

@[expose] public section

namespace QS.IndependentClock.Vertical

open Shell Pole.Formula

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {b s x u v m : R}

structure Thin (x u v : R) : Prop where
  xx : x^2 = 0
  uu : u^2 = 0
  vv : v^2 = 0
  xu : x*u = 0
  xv : x*v = 0
  uv : u*v = 0

namespace Thin

variable (w : Thin x u v)
include w

theorem linear (h₂ : IsUnit (2:R)) (hm : 2*m = 4-x-4*u)
    (hx : D x = x^2+m*x) (hu : D u = u-b*v+m*u) (hv : D v = v+b*u+m*v)
    (hb : D b = s+m*b)
    (hs : 2*D s = (-12*b-7*s)*x+(-20*b-12*s)*u+4*b^2*v)
    (hr : s^2+4+(-4-4*b^2-b*s)*x+(-1+b^2-b*s)*u+(11*b+7*s+b^3)*v = 0) :
    Linear D b s x u v := by
  have h₁ : m*x = 2*x := by
    apply h₂.mul_left_cancel
    linear_combination x*hm-w.xx-4*w.xu
  have h₃ : m*u = 2*u := by
    apply h₂.mul_left_cancel
    linear_combination u*hm-w.xu-4*w.uu
  have h₄ : m*v = 2*v := by
    apply h₂.mul_left_cancel
    linear_combination v*hm-w.xv-4*w.uv
  refine ⟨by rw [hx,h₁,w.xx,zero_add],by rw [hu,h₃];ring,by rw [hv,h₄];ring,hs,?_,?_,?_,?_,?_,?_,hr⟩
  · rw [hb];linear_combination b*h₁
  · rw [hb];linear_combination b*h₃
  · rw [hb];linear_combination b*h₄
  · apply h₂.mul_right_eq_zero.mp
    linear_combination x*hs+(-12*b-7*s)*w.xx+(-20*b-12*s)*w.xu+4*b^2*w.xv
  · apply h₂.mul_right_eq_zero.mp
    linear_combination u*hs+(-12*b-7*s)*w.xu+(-20*b-12*s)*w.uu+4*b^2*w.uv
  apply h₂.mul_right_eq_zero.mp
  linear_combination v*hs+(-12*b-7*s)*w.xv+(-20*b-12*s)*w.uv+4*b^2*w.vv

end Thin

theorem linearize {y : ℕ → R} (h : System D y m) (hy : y 40 = 1)
    (hn : Numeric R) (w : Thin (y 4) (y 5) (y 12)) :
    Linear D (y 41) (y 42) (y 4) (y 5) (y 12) := by
  have hc : IsUnit (2:R) := by simpa using hn 2 (by decide)
  have hm : 2*m = 4-y 4-4*y 5 := by
    have ha := h.da
    rw [hy,Derivation.map_one_eq_zero] at ha
    norm_num [radial,add,mul,value,Pole.Formula.x,p,a,hy] at ha
    linear_combination -ha-w.xu
  refine w.linear hc hm h.dx (by simpa only [hy,one_mul] using h.dp)
    (by simpa only [hy,one_mul] using h.dt) h.db ?_ ?_
  · have hs := h.ds
    norm_num [angular,add,mul,value,Pole.Formula.x,p,a,b,t,s,hy,w.xx] at hs
    linear_combination hs+2*y 42*hm-9*y 41*w.xu-13*w.xv
  have hu : IsUnit (8:R) := by simpa using hn 8 (by decide)
  apply hu.mul_right_eq_zero.mp
  have hr := h.row
  norm_num [quartic,cubic,quadratic,mixed,base,add,mul,value,Pole.Formula.x,p,a,b,t,s,
    hy,w.xx,w.uu,w.vv] at hr
  linear_combination hr+(156*y 12*y 41+80+20*y 41^2)*w.xu+
    (-12*y 41+24*y 42)*w.xv+(208*y 41+128*y 42)*w.uv

end QS.IndependentClock.Vertical
