module

public import QS.Proofs.TransverseCenterSectionRows
import Mathlib.Tactic.Ring

/-! One more weight in C and M than is needed on ℓ=0. Divide that weight by G = p² + T². The
multiple of G has a factor c² after scaling. The remainder is linear in T and survives as ℓY. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Normal

open Projective Signed

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

def cRem {A : Type} [CommRing A] (x p t a b I j : A) :=
  12*x*((j*p-I^2*t)*(3*a-4*p+5*x)-(I^2*p+j*t)*3*b)

def mRem {A : Type} [CommRing A] (x p t a b H N I j : A) :=
  4*x*((I^2*p+j*t)*(6*H-30*a*p+33*a*x-36*p^2+8*p*x+45*x^2)+
     (j*p-I^2*t)*(6*N-30*b*p+33*b*x))

def cThree (z : Jet F) := cRem z.X z.p z.T (Projective.radial z) (angular z)
    (algebraMap ℝ F z.c.I) (algebraMap ℝ F z.c.j)

def mFour (z : Jet F) := z.r*mRem z.X z.p z.T (Projective.radial z) (angular z)
    (radial₂ z) (angular₂ z) (algebraMap ℝ F z.c.I) (algebraMap ℝ F z.c.j)

def cQuot (z : Jet F) :=
  let I := algebraMap ℝ F z.c.I
  let j := algebraMap ℝ F z.c.j
  let P := algebraMap ℝ F z.c.P
  let b := angular z
  176*b*z.r^2-12*b*z.r*(6*I+P)+
    12*(-34*I*z.r*z.T-2*Projective.radial z*j+4*j*z.X-3*P*z.r*z.T+66*z.r^2*z.T)

def mQ (z : Jet F) :=
  let I := algebraMap ℝ F z.c.I
  let j := algebraMap ℝ F z.c.j
  let P := algebraMap ℝ F z.c.P
  let a := Projective.radial z
  let b := angular z
  let H := radial₂ z
  let x := z.X
  let p := z.p
  let t := z.T
  let r := z.r
  let B := H+a^2+b^2
  4*r^2*(-59*H+16*a^2-1031*a*p-128*a*x+16*b^2+1455*p^2-1948*p*x+318*x^2) +
  4*r*(I*(-116*H-152*a^2+1048*a*p+208*a*x-152*b^2-708*p^2+912*p*x+30*x^2)
      + P*(-42*B+84*a*p+21*a*x+21*p*x)) +
  4*t*(24*I^2*b-444*I*b*r-1008*I*r*t-72*a*j-24*b*P*r+697*b*r^2+
      129*j*x-72*P*r*t+1539*r^2*t) -
  12*(I^2*(-12*B+80*a*p+40*a*x-32*p^2+4*p*x+40*x^2)+
      I*P*(-4*B+8*a*p+2*a*x+2*p*x)+7*b*j*x)

def mQuot (z : Jet F) := z.r*mQ z

theorem c_low (z : Jet F) : Strict z 2 0 (cQuot z) := by
  simp only [cQuot]
  ring_nf
  repeat' first | apply Strict.add | apply Strict.sub
  all_goals apply Strict.term
  all_goals
    repeat' first
    | apply Weight.mul | apply Weight.pow | apply Weight.minus | apply Weight.num | apply Weight.real
    | exact Weight.tilt | exact Weight.t | exact Weight.alpha | exact Weight.beta | exact Weight.r
    | decide

-- Expand the quadratic quotient of the fourth magnetic weight.
set_option maxHeartbeats 3000000 in
theorem m_low (z : Jet F) : Strict z 3 0 (mQ z) := by
  simp only [mQ,radial₂]
  ring_nf
  repeat' first | apply Strict.add | apply Strict.sub
  all_goals apply Strict.term
  all_goals
    repeat' first
    | apply Weight.mul | apply Weight.pow | apply Weight.minus | apply Weight.num | apply Weight.real
    | exact Weight.tilt | exact Weight.t | exact Weight.alpha | exact Weight.beta | exact Weight.r
    | exact Weight.p | exact Weight.da | decide

inductive Band (z : Jet F) : F → Prop
  | add {a b : F} : Band z a → Band z b → Band z (a+b)
  | sub {a b : F} : Band z a → Band z b → Band z (a-b)
  | term {v : F} {i j : ℕ} : Weight z i j v → i ≤ 2 → j ≤ 1 → Band z v

set_option maxRecDepth 8192 in
-- Substitute the full corrected C row before dropping its strictly lower weights.
set_option maxHeartbeats 12000000 in
theorem spin {z : Jet F} (h : Correct z) :
    Band z (24*z.C + z.G*(sTop z - sLow z - cQuot z) - z.K*sK z - cThree z)
    := by
    obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
    obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
    obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
    simp only [Jet.C,sK,Tilt.d]
    rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
    simp only [Jet.G,Projective.radial₂,angular₂,Projective.radial₃,angular₃,radialError,angularError,
      principalA,rate,sTop,sLow,cThree,cRem,cQuot]
    ring_nf
    repeat' first | apply Band.add | apply Band.sub
    all_goals apply Band.term
    all_goals
      repeat' first
      | apply Weight.mul | apply Weight.pow | apply Weight.frac | apply Weight.minus
      | apply Weight.num | apply Weight.real
      | exact Weight.tilt | exact Weight.p | exact Weight.t
      | exact Weight.alpha | exact Weight.beta | exact Weight.gamma
      | exact Weight.da | exact Weight.r | exact Weight.k | exact Weight.one | decide

set_option maxRecDepth 8192 in
-- Compare the additional weight-four terms directly with all seventeen parts of M.
set_option maxHeartbeats 30000000 in
theorem magnetic {z : Jet F} (h : Correct z) :
    Strict z 4 0 (12*z.M - z.G*z.r*(M.six z+M.five z) - M.four z - M.cross z -
      z.K*(M.pi z*z.X^3+M.two z z.X z.p 1) - z.G*mQuot z - mFour z) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.M,M.six,M.four,
    M.cross,M.shift,M.pi,M.two,mFour,mRem,mQuot,mQ]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,M.five,M.leading,radialError,principalA]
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

end
end QS.RankTransverse.V.Fast.Angle.Normal
