module

public import QS.Proofs.AlgFastBranchTests
public import QS.Proofs.AlgFastBranchAcceleration
import Mathlib.Tactic.Ring

/-! Give the two leading forms in terms of the normalized polar
coordinate functions. The formulas are polynomial over any commutative
ring, so we can also evaluate them on first jets. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open LaurentSeries Symbols Symbols.Form

noncomputable section

namespace Tests

variable {R : Type} [CommRing R]

def radial (k x l h v : R) :=
  k*(2*l-6*x) - 4*x*(1+l) - 16*l + 8*l^2 + 8*h*(1+v^2)

def angular (k l p v m t e z : R) :=
  -24*(1+v^2)*e +
  k*(48*v*(1+l)+12*m-6*t) +
  v*(-192*l + 144*(l^2+p)) + m*(-48*l+24*p) + t*(-48-24*l) +
  z*(k*l-8*l+4*(l^2+p))

def profile (a : ℕ → R) := 12*a 35 + a 3*(12*a 27+6*a 37)

theorem q_value (z : ℕ → R) :
    Form.value z Q = z 0^2*(2*z 6-6*z 4*z 5) - 4*z 4*z 5*(z 5^2+z 6) -
      16*z 5^2*z 6+8*z 6^2+8*(z 5*z 7+z 12*z 14) := by
  simp only [Q,Form.value,Form.sq,Form.scale]
  push_cast
  ring

theorem c_value (z : ℕ → R) :
    Form.value z C =
    24*(z 12*z 8-z 5*z 15) +
    z 0^2*(48*z 12*(z 5^2+z 6)+12*z 5*z 13-6*z 14) +
    z 12*(-192*z 5^2*z 6 + 144*(z 6^2+z 5*z 7)) +
    z 13*(-48*z 5*z 6+24*z 7) + z 14*(-48*z 5^2-24*z 6) +
    profile z*(z 0^2*z 6-8*z 5^2*z 6+4*(z 6^2+z 5*z 7)) := by
  simp only [C,Form.value,Form.sq,Form.scale,profile]
  push_cast
  ring

end Tests

namespace Polar

variable (w : Polar)

def input (d : ℕ → ℂ) := Tilt.initial d w.k w.n w.X w.p w.T

def coef := w.Y*(1+w.v^2)

theorem coefficient (hp : w.p ≠ 0) : w.c^2*w.k^2 = w.coef := by
  unfold coef Y
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff w.hg).mpr
  unfold v
  linear_combination w.k^2*w.c^2*w.norm + w.k^2*(w.c*w.p+1)*w.cp hp

theorem q_scaled (hp : w.p ≠ 0) (d : ℕ → ℂ) :
    w.c^4 * Form.value (w.input d) Tests.Q = Tests.radial w.coef w.x w.L w.H w.v := by
  let a := w.input d
  have h : w.c^4 * (a 5*a 7+a 12*a 14) = w.H*(1+w.v^2) := by
    have he : w.c^4 * (a 5*a 7+a 12*a 14) =
        (w.c*w.p)*(w.c^3*derivative ℂ (derivative ℂ w.p)) +
        w.v*(w.c^3*derivative ℂ (derivative ℂ w.T)) := by
      simp only [a,input,Tilt.initial,Tilt.input,v]
      ring
    rw [he,w.cp hp,w.p2 hp,w.t2 hp,P,U]
    ring
  have he : w.c^4 * Form.value a Tests.Q =
      (w.c^2*w.k^2)*(2*(w.c^2*derivative ℂ w.p)-6*w.x*(w.c*w.p)) -
        4*w.x*(w.c*w.p)*((w.c*w.p)^2+w.c^2*derivative ℂ w.p) -
        16*(w.c*w.p)^2*(w.c^2*derivative ℂ w.p) + 8*(w.c^2*derivative ℂ w.p)^2 +
        8*(w.c^4*(a 5*a 7+a 12*a 14)) := by
    rw [Tests.q_value]
    simp only [a,input,Tilt.initial,Tilt.input,x]
    ring
  rw [he,w.coefficient hp,w.cp hp,w.p1 hp,h]
  unfold Tests.radial
  ring

def crossTerm := w.f + 3*w.e*w.B + 3*w.a*w.S + 3*w.a^2*w.B - w.B^3

theorem c_scaled (hp : w.p ≠ 0) (d : ℕ → ℂ) :
    w.c^5 * Form.value (w.input d) Tests.C = Tests.angular w.coef w.L w.P w.v w.M w.U
      w.crossTerm (w.c*Tests.profile (w.input d)) := by
  let a := w.input d
  have he : w.c^5 * Form.value a Tests.C =
      24*(w.c^5*(a 12*a 8-a 5*a 15)) +
      (w.c^2*w.k^2)*(48*w.v*((w.c*w.p)^2+(w.c^2*a 6))+12*(w.c*w.p)*(w.c^2*a 13)-6*(w.c^3*a 14)) +
      w.v*(-192*(w.c*w.p)^2*(w.c^2*a 6)+144*((w.c^2*a 6)^2+(w.c*w.p)*(w.c^3*a 7))) +
      (w.c^2*a 13)*(-48*(w.c*w.p)*(w.c^2*a 6)+24*(w.c^3*a 7)) +
      (w.c^3*a 14)*(-48*(w.c*w.p)^2-24*(w.c^2*a 6)) +
      w.c*Tests.profile a*((w.c^2*w.k^2)*(w.c^2*a 6)-8*(w.c*w.p)^2*(w.c^2*a 6)+
        4*((w.c^2*a 6)^2+(w.c*w.p)*(w.c^3*a 7))) := by
    rw [Tests.c_value]
    simp only [a,input,Tilt.initial,Tilt.input,v]
    ring
  rw [he,w.coefficient hp,w.cp hp,show w.c^2*a 6 = w.L from w.p1 hp,
    show w.c^2*a 13 = w.M from w.t1 hp,show w.c^3*a 7 = w.P from w.p2 hp,
    show w.c^3*a 14 = w.U from w.t2 hp,
    show w.c^5*(a 12*a 8-a 5*a 15) = -(1+w.v^2)*w.crossTerm from w.pivot hp]
  change _ = Tests.angular _ _ _ _ _ _ _ (w.c*Tests.profile a)
  unfold Tests.angular
  ring

end Polar

end

end QS.ParticularAlg.Fast.Branch
