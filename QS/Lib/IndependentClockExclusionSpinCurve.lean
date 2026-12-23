module

public import QS.Lib.IndependentClockExclusionSpinFixed
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A differential reduction for the slow case. Eliminate z by the curl
equation and v by its derivative. The two plane curves below come
from differentiating twice more. We do not divide by the coefficient
of v, so the computation covers singular trajectories too. -/

@[expose] public section

namespace QS.ClockExclusion.Spin

noncomputable section

variable {K : Type*}

def a [CommRing K] (x h : K) := 104*x*h+33*x^2-4
def b [CommRing K] (x h : K) := 1456*h^2*x+1517*h*x^2+188*h+395*x^3+16*x

def p [CommRing K] (x h : K) :=
    1421828096*x^3*h^5 + (1212214016*x^4-174613504*x^2)*h^4 +
    (245871392*x^5+259983360*x^3+10776064*x)*h^3 +
    (-12083812*x^6+373190480*x^4-35199424*x^2+715520)*h^2 +
    (1446500*x^7+133659888*x^5-27283904*x^3+1924864*x)*h +
    (1714025*x^8+15020650*x^6-4810728*x^4+601952*x^2-23168)

def q [CommRing K] (x h : K) :=
    -702383079424*x^4*h^7 + (-175609268224*x^5+62461448192*x^3)*h^6 +
    (364990322112*x^6-56657236480*x^4+8749538304*x^2)*h^5 +
    (168452532768*x^7-95599745280*x^5-40441729536*x^3-385994752*x)*h^4 +
    (-3878285580*x^8-67717682344*x^6-60638593184*x^4+8813990016*x^2+124673536)*h^3 +
    (-10918633320*x^9-37908284440*x^7-24578134368*x^5+7856736384*x^3-304369152*x)*h^2 +
    (-1267150175*x^10-11472524545*x^8-2766478580*x^6+2022092624*x^4-184910528*x^2+4837376)*h +
    (-9040625*x^11-1257138775*x^9+88664120*x^7+136378560*x^5-21229312*x^3+965888*x)

variable [Field K] [CharZero K]

structure Flow (D : Derivation ℤ K K) (x v h z : K) : Prop where
  tilt : D x = x^2-1+2*z
  spin : D z = (h-2*v+2*x)*z
  rate : D h = v*x/2+2*v*h+x*h/2-2*h^2+3*z/2+1/4
  momentum : D v = 4*v^2-5*v*x/2-6*v*h-21*x^2/8-13*x*h/4+8*h^2+1/4
  curl : 13*h*x+5*x^2+10*z-1 = 0

omit [CharZero K] in
theorem numeral (D : Derivation ℤ K K) (n : ℕ) [Nat.AtLeastTwo n] :
    D (ofNat(n) : K) = 0 := D.map_natCast n

namespace Flow

variable {D : Derivation ℤ K K} {x v h z : K} (f : Flow D x v h z)
include f

theorem replace : z = (1-13*h*x-5*x^2)/10 := by linear_combination f.curl/10

theorem initial : 10*a x h*v = b x h := by
  have he := congrArg D f.curl
  simp only [map_add,map_sub,map_zero,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    nsmul_eq_mul,Derivation.map_one_eq_zero,numeral,f.tilt,f.spin,f.rate] at he
  rw [f.replace] at he
  unfold a b
  linear_combination 20*he

-- The quadratic in v is cleared against the linear curl derivative in one identity.
set_option maxHeartbeats 900000 in
theorem first : p x h = 0 := by
  have he := congrArg D f.initial
  simp only [a,b,map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    nsmul_eq_mul,numeral,f.tilt,f.rate,f.momentum,f.replace] at he
  let C := 20*(312*h*x+92*x^2-8)
  let B := -16848*h^2*x-12294*h*x^2-968*h-4727*x^3/2-106*x
  have ht := f.initial
  unfold a b at ht
  unfold p
  linear_combination (norm := (unfold C B a b; ring))
    20*(a x h)^2*he - (C*(10*a x h*v+b x h)/5+2*a x h*B)*ht

theorem h_change : (a x h • D) h = b x h*(x+4*h)/20 +
    a x h*(x*h/2-2*h^2+3*((1-13*h*x-5*x^2)/10)/2+1/4) := by
  change a x h * D h = _
  rw [f.rate,f.replace]
  linear_combination (x+4*h)/20*f.initial

theorem x_change : (a x h • D) x = a x h*(x^2-1+2*((1-13*h*x-5*x^2)/10)) := by
  change a x h * D x = _
  rw [f.tilt,f.replace]

-- Expand the derivative of the degree-five equation, still without dividing by a.
set_option maxHeartbeats 1200000 in
theorem second : q x h = 0 := by
  have he := congrArg (⇑(a x h • D)) f.first
  simp only [p,map_add,map_neg,map_sub,map_zero,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,numeral,f.x_change,f.h_change] at he
  unfold a b at he
  unfold q
  linear_combination 5/4*he

end Flow
end
end QS.ClockExclusion.Spin
