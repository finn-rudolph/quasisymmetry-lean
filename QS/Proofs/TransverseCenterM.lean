module

public import QS.Proofs.TransverseCenterWeight
public import QS.Proofs.AlgFastBranchMSpecial
import Mathlib.Tactic.Ring

/-! The three highest homogeneous parts of the corrected M row.
A term with
a factor of K must be kept all the way down to degree two. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open Projective

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

/-- The second index counts factors of 1/K. -/
inductive Mark (z : Jet F) : ℕ → ℕ → F → Prop
  | tilt : Mark z 1 0 z.X
  | p : Mark z 1 0 z.p
  | t : Mark z 1 0 z.T
  | alpha : Mark z 1 0 (Projective.radial z)
  | beta : Mark z 1 0 (angular z)
  | gamma : Mark z 2 0 (second z)
  | da : Mark z 2 0 (z.D (Projective.radial z))
  | r : Mark z 0 1 z.r
  | real (r : ℝ) : Mark z 0 0 (algebraMap ℝ F r)
  | num (n : ℕ) [n.AtLeastTwo] : Mark z 0 0 (OfNat.ofNat n)
  | one : Mark z 0 0 1
  | mul {n k m j : ℕ} {v w : F} :
      Mark z n k v → Mark z m j w → Mark z (n+m) (k+j) (v*w)
  | pow {n k : ℕ} {v : F} :
      Mark z n k v → ∀ d : ℕ, Mark z (n*d) (k*d) (v^d)
  | frac {n k : ℕ} {v : F} :
      Mark z n k v → ∀ (d : ℕ) [d.AtLeastTwo], Mark z n k (v/OfNat.ofNat d)
  | minus {n k : ℕ} {v : F} : Mark z n k v → Mark z n k (-v)

inductive Lower (z : Jet F) : F → Prop
  | add {v w : F} : Lower z v → Lower z w → Lower z (v+w)
  | sub {v w : F} : Lower z v → Lower z w → Lower z (v-w)
  | term {v : F} {i j : ℕ} : Mark z i j v → i ≤ 4 → (i < 4 ∨ 0 < j) → Lower z v

namespace M

def leading (x p t a b f h r o : F) :=
  let A := -336*a*(a^2+b^2)*p + a^2*(-144*x^2-464*x*p+1200*p^2)
      + b^2*(-144*x^2+40*x*p+144*p^2)
  let B := a*(f*(72*x-672*p)+48*r-180*x^3-308*x^2*p+568*x*p^2+576*p^3)
      + b*(h*(72*x+48*p)+48*o)
  let C := 48*(f^2+h^2)+f*(-180*x^2-32*x*p+240*p^2)
  let D := -180*x^3*p+196*x^2*p^2+120*x*p^3-384*p^4
  let U := 2256*a^2+a*(-1056*x-3648*p)+1680*b^2+1488*f-252*x^2-984*x*p+384*p^2
  let V := b*(336*(a^2+b^2)+a*(504*x-480*p)+384*f-36*x^2-1128*x*p-864*p^2)
      + h*(336*a-144*x-768*p)
  A+B+C+D+t*V+t^2*(U+96*b*t)

def six (z : Jet F) :=
  leading z.X z.p z.T (Projective.radial z) (angular z) (radial₂ z) (angular₂ z)
    (radial₃ z) (angular₃ z)

/-- The same degree-three correction after division by G as in
TransversePolarM, with the factor 6 for the normalization used here. -/
def five (z : Jet F) :=
  let x := z.X
  let p := z.p
  let t := z.T
  let a := Projective.radial z
  let b := angular z
  let s := second z
  6*(radialError z * (z.r*(2*b - 380*t/3) + 112*algebraMap ℝ F z.c.I*t +
      16*algebraMap ℝ F z.c.P*t) +
    z.r*(b*(-182*x^2 - 142*x*a + 1130*x*p/3 - 12*a^2 + 372*a*p + 56*p^2 - 356*t^2 - 4*b^2)
      + s*(-72*x - 4*a + 224*p)
      + t*(34*x^2 - 224*x*a + 948*x*p - 212*a^2 + 1380*a*p - 908*p^2 - 372*t^2 - 128*b^2))
    + algebraMap ℝ F z.c.I*(b*(-8*x^2 - 16*x*a - 40*x*p - 64*a*p - 32*p^2 + 32*t^2)
      + s*(-8*x - 48*p)
      + t*(-104*x^2 - 112*x*a - 120*x*p + 48*a^2 - 224*a*p + 128*p^2 + 16*b^2)))

def four (z : Jet F) := 12*(4*z.p^4 + 35*z.p^2*z.D z.p + 36*z.p^2*z.T^2
  -3*z.p*z.D (z.D z.p)+18*z.p*z.T*z.D z.T - 7*z.D z.p^2 +35*z.D z.p*z.T^2
  -3*z.T*z.D (z.D z.T))

/-- The rest of the weight-four component vanishes on the zero tilt axis. -/
def shift {A : Type} [CommRing A] (e x p tt dp tdt ddp : A) :=
  (106-26*e)*x^3*p-(60+12*e)*x^2*p^2+(6*e-42)*x^2*dp+(372-192*e)*x^2*tt-
    108*x*p^3+(100+72*e)*x*p*dp-1236*x*p*tt-30*x*ddp+(72*e-84)*x*tdt

def cross (z : Jet F) :=
  shift (algebraMap ℝ F z.c.e) z.X z.p (z.T^2) (z.D z.p) (z.T*z.D z.T) (z.D (z.D z.p))

def pi (z : Jet F) := 9*algebraMap ℝ F z.c.e*algebraMap ℝ F z.c.j -
    36*algebraMap ℝ F (z.c.higher 1 3)

def two (z : Jet F) (x p c : F) :=
  let e := algebraMap ℝ F z.c.e
  x^2*(9*e^2-15*e-36*algebraMap ℝ F (z.c.higher 2 2)+12)+
    x*p*(18*e-24)+72*algebraMap ℝ F (z.c.higher 4 0)*c^2+36*p^2

-- Control the correction with one less power of p.
set_option maxHeartbeats 2000000 in
theorem five_low (z : Jet F) : Strict z 4 0 (five z) := by
  simp only [five,radialError,principalA]
  ring_nf
  repeat' first | apply Strict.add | apply Strict.sub
  all_goals apply Strict.term
  all_goals
    repeat' first
    | apply Weight.mul | apply Weight.pow | apply Weight.frac | apply Weight.minus
    | apply Weight.num | apply Weight.real
    | exact Weight.tilt | exact Weight.p | exact Weight.t
    | exact Weight.alpha | exact Weight.beta | exact Weight.gamma
    | exact Weight.da | exact Weight.r | exact Weight.one | decide

set_option maxRecDepth 8192 in
-- Substitute the full corrected M row, including its K term, in one identity.
set_option maxHeartbeats 24000000 in
theorem lower {z : Jet F} (h : Correct z) :
    Lower z (12*z.M - z.G*z.r*(six z+five z) - four z - cross z -
      z.K*(pi z*z.X^3+two z z.X z.p 1)) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.M,six,four,cross,shift,pi,two]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,five,leading,radialError,principalA]
  ring_nf
  repeat' first | apply Lower.add | apply Lower.sub
  all_goals apply Lower.term
  all_goals
    repeat' first
    | apply Mark.mul | apply Mark.pow | apply Mark.frac | apply Mark.minus
    | apply Mark.num | apply Mark.real
    | exact Mark.tilt | exact Mark.p | exact Mark.t
    | exact Mark.alpha | exact Mark.beta | exact Mark.gamma
    | exact Mark.da | exact Mark.r | exact Mark.one | decide

end M
end
end QS.RankTransverse.V.Fast.Angle
