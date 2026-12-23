module

public import QS.Proofs.TransversePolarRadial
public import QS.Proofs.TransversePolarC
import Mathlib.Tactic.Ring

/-! The quartic from the corrected M row, with the same subtraction and weight test as for C. All
three errors here are doubled, as is the quartic. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

/-- Multiplier of the radial error in 2 K M/G, including its own
quadratic correction. The last line comes from ordinary weight five. -/
private def mMultiplier (z : Jet F) :=
  let x := z.X
  let p := z.p
  let t := z.T
  let a := radial z
  let b := angular z
  2*radialError z - 15*x^2 + 10*x*a + 4*x*p/3 + 4*a^2 - 40*a*p
    + 4*b^2 + 32*b*t + 20*p^2 + 124*t^2
    + z.r*(2*b - 380*t/3) + 112*algebraMap ℝ F z.c.I*t + 16*algebraMap ℝ F z.c.P*t

/-- Weight five after removing G, the factor r, and the part already
included in the radial multiplier. -/
private def mCubic (z : Jet F) :=
  let x := z.X
  let p := z.p
  let t := z.T
  let a := radial z
  let b := angular z
  let s := second z
  z.r*(b*(-182*x^2 - 142*x*a + 1130*x*p/3 - 12*a^2 + 372*a*p + 56*p^2 - 356*t^2 - 4*b^2)
      + s*(-72*x - 4*a + 224*p)
      + t*(34*x^2 - 224*x*a + 948*x*p - 212*a^2 + 1380*a*p - 908*p^2 - 372*t^2 - 128*b^2))
    + algebraMap ℝ F z.c.I*(b*(-8*x^2 - 16*x*a - 40*x*p - 64*a*p - 32*p^2 + 32*t^2)
      + s*(-8*x - 48*p)
      + t*(-104*x^2 - 112*x*a - 120*x*p + 48*a^2 - 224*a*p + 128*p^2 + 16*b^2))

set_option maxHeartbeats 1200000 in -- check the two explicit polynomials after collecting Dα
private theorem mTerms (h : Correct z) :
    Term z 2 (mMultiplier z) ∧ Term z 3 (mCubic z) := by
  have hu := radialTerm h
  simp only [mMultiplier,mCubic,radialError,principalA]
  constructor
  all_goals ring_nf
  all_goals repeat' first | apply Term.add | apply Term.sub
  all_goals apply Term.mono
  all_goals
    repeat' first
    | apply Term.mul | apply Term.pow | apply Term.frac | apply Term.minus
    | apply Term.num | apply Term.real
    | exact Term.x | exact Term.p | exact Term.t | exact Term.a | exact Term.b
    | exact Term.s | exact Term.r | exact hu | decide

private def mCorrection (z : Jet F) :=
  (accelerationError z * (4*radial z) + angularError z * (4*angular z)
    + radialError z * mMultiplier z + mCubic z) * (-z.r)

private theorem mCorrection_low (h : Correct z) : Lower z 3 (mCorrection z) := by
  obtain ⟨hm,hc⟩ := mTerms h
  have ha := (accelerationLow h).mul ((Term.num 4).mul .a)
  have hb := (angularLow h).mul ((Term.num 4).mul .b)
  exact (((ha.add hb).add ((radialLow h).mul hm)).add hc.lower).mul Term.r.minus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in -- normalize the full M row and check the remaining weights
private theorem m_tail (h : Correct z) :
    Term z 4 (2*z.M - z.G * (quartic z.X z.p z.T (radial z) (angular z) (second z) * z.r
      - mCorrection z)) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  have hu := radialTerm h
  simp only [Jet.M]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,mCorrection,mMultiplier,mCubic,
    accelerationError,principalDA,angularError,radialError,principalA,rate,quartic]
  ring_nf
  repeat' first | apply Term.add | apply Term.sub
  all_goals apply Term.mono
  all_goals
    repeat' first
    | apply Term.mul | apply Term.pow | apply Term.frac | apply Term.minus
    | apply Term.num | apply Term.real
    | exact Term.x | exact Term.p | exact Term.t | exact Term.a | exact Term.b
    | exact Term.s | exact Term.k | exact Term.r | exact hu | decide

/-- After division by G the quartic occurs with multiplier r.
Recover it by multiplication by K, of weight zero. -/
theorem quarticLow (h : Correct z) :
    Lower z 3 (quartic z.X z.p z.T (radial z) (angular z) (second z)) := by
  have low := Lower.of_row h.spin (by rw [h.M,mul_zero] : 2*z.M = 0) (m_tail h)
    (mCorrection_low h)
  simpa only [mul_assoc,mul_comm z.r z.K,h.unit,mul_one] using low.mul Term.k

end

end QS.RankTransverse.V.Fast.Projective
