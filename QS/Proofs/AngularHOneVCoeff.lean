module

public import QS.Proofs.AngularHOneVBand
public import QS.Proofs.AngularHOneLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two surviving coefficients of each lower row on the tilt curve.
The doubled radial error is zero there. We use the angular coordinate
before signing in the homogeneous polynomials. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Normal

open Projective AngularHOne

noncomputable section

variable {A : Type} [CommRing A]

def spinCoeff (x p t a b v l I P : A) :=
  v*(24*I+12*P+58*l) + l*(648*x^2+822*x*a-618*x*p-24*a^2-252*a*p-
    24*b^2-84*b*t+312*p^2-264*t^2) - I*(120*x^2+192*x*a)

def magCoeff (x p t a b s v l I P : A) :=
  v*(l*(12*b-760*t)+672*I*t+96*P*t) +
  2*l*(b*(-546*x^2-426*x*a+1130*x*p-36*a^2+1116*a*p+168*p^2-1068*t^2-12*b^2)
      + s*(-216*x-12*a+672*p)
      + t*(102*x^2-672*x*a+2844*x*p-636*a^2+4140*a*p-2724*p^2-1116*t^2-384*b^2))
    + 6*I*(b*(-8*x^2-16*x*a-40*x*p-64*a*p-32*p^2+32*t^2)
      + s*(-8*x-48*p)
      + t*(-104*x^2-112*x*a-120*x*p+48*a^2-224*a*p+128*p^2+16*b^2))

variable [Algebra ℂ A] (p : QS.AngularHOne.Frame A) (D : Derivation ℂ A A)
  (J I B P : A) (r : Profile)

def accel := 2*(D p.a+p.L*p.a)-principalA p.x 1 p.a
def sca := -J*spinCoeff p.x 1 (-J*p.t) p.a (J*p.b) (accel p D) p.l I P
def sla := -J*cRem p.x 1 (-J*p.t) p.a (J*p.b) I B
def mca := magCoeff p.x 1 (-J*p.t) p.a (J*p.b) (J*p.s) (accel p D) p.l I P
def mla := mRem p.x 1 (-J*p.t) p.a (J*p.b) (p.H D) (J*p.N) I B

structure Matches : Prop where
  sq : J^2 = -1
  Z : algebraMap ℂ A r.Z = J
  h : algebraMap ℂ A r.I = J*I
  k : algebraMap ℂ A r.K = I^2-J*B

variable {p D J I B P r}

theorem Matches.make {d j i b : ℂ} (hj : (algebraMap ℂ A j)^2 = -1) :
    Matches (algebraMap ℂ A j) (algebraMap ℂ A i) (algebraMap ℂ A b)
      ⟨d,j,j*i,i^2-j*b⟩ :=
  ⟨hj,rfl,map_mul _ _ _,by rw [map_sub,map_pow,map_mul]⟩

theorem redAccel (h : p.Core D) : p.reduce (accel p D) = 0 := by
  simp only [accel,principalA,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,h.q,p.red_L]
  linear_combination -p.red_a

theorem redSquare (p : QS.AngularHOne.Frame A) (s : J^2 = -1) : p.reduce J^2 = -1 := by
  rw [← map_pow,s,map_neg,map_one]

theorem redCube (p : QS.AngularHOne.Frame A) (s : J^2 = -1) : p.reduce J^3 = -p.reduce J := by
  rw [pow_succ,redSquare p s]; ring

theorem radialLaw (e : Matches J I B r)
    (v : p.Compare (p.radial D r) (4*J*p.l*(p.b-3*p.t)) (-4*p.x*(I^2-J*p.t*B))) :
    p.proj (p.radial D r) = p.proj (p.qErr r) := by
  apply v.q
  · simp only [AngularHOne.Frame.qC,e.Z,map_mul,map_sub,p.red_t,mul_one]
  simp only [AngularHOne.Frame.qL,e.k,map_mul,map_sub,p.red_t,mul_one]

theorem spinLaw (h : p.Core D) (e : Matches J I B r)
    (v : p.Compare (p.angular D r) (sca p D J I P) (sla p J I B)) :
    p.proj (p.angular D r) = p.proj (p.spinErr r) := by
  apply v.s
  · simp only [sca,spinCoeff,AngularHOne.Frame.sC,e.Z,e.h,map_neg,map_add,map_sub,map_mul,
      map_pow,map_one,map_ofNat,redAccel h,p.red_b,p.red_t]
    ring_nf
    simp only [redCube p e.sq,redSquare p e.sq]
    linear_combination -58*p.reduce J*p.reduce p.l*p.red_a
  simp only [sla,cRem,AngularHOne.Frame.sL,e.k,map_neg,map_add,map_sub,map_mul,map_pow,
    map_one,map_ofNat,p.red_b,p.red_t]
  ring_nf
  simp only [redCube p e.sq,redSquare p e.sq]
  ring

theorem magLaw (h : p.Core D) (e : Matches J I B r)
    {w : A} (v : p.Compare (-w) (mca p D J I P) (mla p D J I B)) :
    p.proj (w+p.extra r) = 0 := by
  apply v.m
  · simp only [mca,magCoeff,AngularHOne.Frame.mC,e.Z,e.h,map_neg,map_add,map_sub,map_mul,
      map_pow,map_one,map_ofNat,redAccel h,p.red_b,p.red_t,p.red_s]
    ring_nf
    simp only [redCube p e.sq]
    linear_combination p.reduce J*(p.reduce p.l*(784+12*p.reduce p.a)-672*p.reduce I)*p.red_a
  simp only [mla,mRem,AngularHOne.Frame.mL,e.k,map_neg,map_add,map_sub,map_mul,map_pow,
    map_one,map_ofNat,p.red_b,p.red_t,h.red_H,p.red_N]
  ring_nf
  simp only [redSquare p e.sq]
  ring

end
end QS.RankTransverse.V.Fast.Angle.Normal
