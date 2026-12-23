module

public import QS.Lib.ClockCurveExclusionSlowLast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Scalar polynomials for the slow orbit. L is the common
denominator and q the square of the other coordinate. T is
the numerator of aY/n and E,G the normalized invariants. -/

@[expose] public section

namespace QS.ClockCurve.Low

noncomputable section

variable {F : Type*} [Field F]

def X (v t : F) := t-v
def P (v t : F) := (t-2*v)/3
def L (m v t : F) := t*(t-v)-v*m
def q (m t : F) := t*(1-t)+m
def A (m v : F) := m^2*v*(v-1)
def f (m v t : F) := t-v+(1-2*v)*m
def r : F := -2/3
def T (m v t : F) :=
  -(m^2*v-2*m*t^2*v+m*t^2+4*m*t*v^2-5*m*t*v+2*m*v^2+2*t^3-4*t^2*v+2*t*v^2)/6

def Tp (m v t : F) :=
  -(-4*m*t*v+2*m*t+4*m*v^2-5*m*v+6*t^2-8*t*v+2*v^2)/6

def E (m v t : F) := -(-m+2*t^2-4*t*v+2*v)/6

def G (m v t : F) :=
  (m^2-8*m*t*v+4*m*t+16*m*v^2-12*m*v+4*t^2-8*t*v+4*v^2)/36

def Gp (m v t : F) := (-8*m*v+4*m+8*t-8*v)/36
def Gpp (m v t : F) := q m t*(8/36) + (1-2*t)*Gp m v t/2

def C (m v t : F) :=
  r*((q m t/3+P v t*(1-2*t)/2)*L m v t-P v t*q m t*(2*t-v))

def U (m v t : F) := r*(Tp m v t*L m v t-T m v t*(2*t-v))

def N (m v t : F) :=
  (-2*m^2+12*m*t*v-9*m*t-16*m*v^2+18*m*v+4*t^3-12*t^2*v-6*t^2+18*t*v-4*v^2)/54

def J (m v t : F) :=
  (-2*m^3*v+m^3+24*m^2*t*v^2-24*m^2*t*v+6*m^2*t-64*m^2*v^3+84*m^2*v^2-26*m^2*v-
    24*m*t^2*v+12*m*t^2+72*m*t*v^2-48*m*t*v-48*m*v^3+36*m*v^2+
    8*t^3-24*t^2*v+24*t*v^2-8*v^3)/27

def W (v d : F) := (91*d+252*v-620)/28
def b (v d : F) := -(70*W v d+160*d-932)/196
def pp (v d : F) := 5-d-2*b v d

variable [CharZero F] (m v t : F)

theorem T_eq :
    T m v t = (r*(q m t + X v t*(1-2*t)/2)-f m v t)*L m v t/2 +
      A m v - X v t*q m t*r*(2*t-v)/2 := by
  unfold T r q X f L A
  ring

theorem E_eq : E m v t * L m v t = P v t*X v t*q m t + T m v t := by
  unfold E L P X q T
  ring

theorem G_eq : G m v t*L m v t^2 = P v t^2*q m t*A m v + T m v t^2 := by
  unfold G L P q A T
  ring

theorem N_eq : N m v t * L m v t^2 = T m v t*C m v t - P v t*q m t*U m v t := by
  unfold N C U r Tp T L P q
  ring

theorem J_eq : J m v t * L m v t =
    8*(A m v-T m v t)*G m v t + 4*A m v*N m v t := by
  unfold J L A T G N
  ring

end

end QS.ClockCurve.Low
