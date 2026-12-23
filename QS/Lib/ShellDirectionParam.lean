module

public import QS.Lib.ShellDirectionLift
public import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial curves on the principal cones. Their coordinate rings
are domains, so H can be cancelled there. The charts need not cover
every point of a cone. Each meets the section in all the required points. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open Pole.Formula Polynomial

variable {R : Type*} [CommRing R]

def vertical (j t : R) := tuple 0 0 0 1 t (2*j)

def angle (t : R) :=
  tuple 0 (1-2*t^2) (1+2*t^2-4*t) 0 (4*t) (-8*t*(1-2*t^2))

def iso (j t : R) :=
  let x := 1+4*t
  let u := t*x
  let a := -t
  tuple x u (-j*u) a (j*(a+2*u)) (-j*(2*a^2+4*u^2))

def onV (f : Poly) := ∀ j : ℂ, j^2+1 = 0 →
  MvPolynomial.aeval (vertical (C j) X) f = 0
def onA (f : Poly) := MvPolynomial.aeval (angle (X : ℂ[X])) f = 0
def onI (f : Poly) := ∀ j : ℂ, j^2+1 = 0 →
  MvPolynomial.aeval (iso (C j) X) f = 0

structure Vanishes (f : Poly) : Prop where
  V : onV f
  A : onA f
  I : onI f

theorem sign_C {j : ℂ} (hj : j^2+1 = 0) : (C j)^2+1 = (0 : ℂ[X]) := by
  simpa only [map_add,map_pow,map_one,map_zero] using congrArg (C : ℂ →+* ℂ[X]) hj

theorem conic (t : R) :
    (4*t+2*(1+2*t^2-4*t))^2 = 2*((1-2*t^2)^2+(1+2*t^2-4*t)^2) := by ring

theorem relation (t : R) : (1+4*t+4*(t*(1+4*t)))*(-t)+(1+4*t)*(t*(1+4*t)) = 0 := by ring

/- The quartic is in the cone ideals even before the curves are parametrized. -/
theorem quartic_V (j t : R) (hj : j^2+1 = 0) :
    value (slots 0 0 0 1 t (2*j)) quartic = 0 := by
  norm_num [quartic,cubic,quadratic,mixed,base,add,mul,value,x,p,a,b,s,Pole.Formula.t,slots]
  linear_combination 32*hj

theorem quartic_A (u v b' : R) (h : (b'+2*v)^2 = 2*(u^2+v^2)) :
    value (slots 0 u v 0 b' (-2*u*b')) quartic = 0 := by
  norm_num [quartic,cubic,quadratic,mixed,base,add,mul,value,x,p,a,b,s,t,slots]
  linear_combination 8*(b'*v+4*u^2)*h

-- Expansion of all four blocks and division by the two displayed equations.
set_option maxHeartbeats 800000 in
theorem quartic_I (j x' u a' : R) (hj : j^2+1 = 0)
    (h : (x'+4*u)*a'+x'*u = 0) :
    value (slots x' u (-j*u) a' (j*(a'+2*u)) (-j*(2*a'^2+4*u^2))) quartic = 0 := by
  norm_num [quartic,cubic,quadratic,mixed,base,add,mul,value,x,p,a,b,s,t,slots]
  linear_combination
    (32*a'^4 + 56*a'^3*u - 16*a'^3*x' + 96*a'^2*u^2 - 176*a'^2*u*x' -
      14*a'^2*x'^2 + 656*a'*u^3 - 96*a'*u^2*x' - 30*a'*u*x'^2 +
      j^2*(-8*a'^3*u - 16*a'^2*u^2 + 16*a'*u^3 + 32*u^4) -
      64*u^4 + 160*u^3*x' - 46*u^2*x'^2)*hj -
    (16*a'^2+24*a'*u-34*a'*x'+120*u^2-78*u*x'+45*x'^2)*h

end
end QS.IndependentClock.Shell.Direction
