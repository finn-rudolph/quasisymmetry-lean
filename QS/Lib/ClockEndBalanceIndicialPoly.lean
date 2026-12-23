module

public import Mathlib.Basic.Complex.Basic

/-! Indicial equations in the two axial variations and the two
polarized amplitudes. L is the logarithmic index of the first
off-grid term, with the clock oriented positively. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.Indicial

noncomputable section

def qval (r s g l a b x : ℂ) :=
  a*(l+3*s)*(4*g+1) + 2*g*b*(2*l^2+4*l*r+5*l*s+12*r*s-3) + (r-s-1)*x

def cval (r s g l a b x v : ℂ) :=
  a*(16*l*g+7*l+18*r+74*s*g+5*s) +
  b*(16*l^2*g-l^2+32*l*r*g+66*l*s*g-l*s+9*r^2+150*r*s*g-13*r*s-42*g+4) +
  (r-4*s-5)*x+2*v

def elim (r g l a b x : ℂ) :=
  2*(4*g+1)*a+4*g*(2*l+4*r-1)*b-x

def mval (r g l a b x v : ℂ) :=
  6*a*(-232*l*g^2-64*l*g-108*r*g-852*g^2-76*g+2) +
  12*b*g*(-124*l^2*g+3*l^2-232*l*r*g+12*l*r-408*l*g-l-54*r^2-864*r*g+134*r+202*g-58) +
  3*x*(-16*r^2*g-4*r^2-12*r*g+18*r+190*g-22) - 96*g*v

structure System (r s : ℚ) (g : ℂ) (l : ℚ) (a b x v : ℂ) : Prop where
  q : qval r s g l a b x = 0
  c : cval r s g l a b x v = 0

end

end QS.ClockCurve.Curve.Rates.Indicial
