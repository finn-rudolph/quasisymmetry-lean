module

public import QS.Proofs.TransversePolarJets
import Mathlib.Tactic.Ring

/-! The angular equation from the corrected C row. Collecting Dα via the radial error
also absorbs the pressure coefficient in the same multiplier. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

/-- In -2 C/G, subtract this multiple of the doubled radial error
and the quadratic below from the doubled angular error. -/
private def cMultiplier (z : Jet F) :=
  4*z.T - 2*angular z + 2*algebraMap ℝ F z.c.I + algebraMap ℝ F z.c.P + 29*z.r/6

private def cQuadratic (z : Jet F) :=
  let x := z.X
  let p := z.p
  let t := z.T
  let a := radial z
  let b := angular z
  z.r*(54*x^2 + 137*x*a/2 - 103*x*p/2 - 2*a^2 - 21*a*p
    - 2*b^2 - 7*b*t + 26*p^2 - 22*t^2) - algebraMap ℝ F z.c.I*(10*x^2 + 16*x*a)

private theorem cMultiplier_term (z : Jet F) : Term z 1 (cMultiplier z) := by
  have ht := ((Term.num (z := z) 4).mul .t).sub ((Term.num 2).mul .b)
  exact ((ht.add ((Term.num 2).mul (.real _)).up).add (Term.real _).up).add
    (((Term.num 29).mul .r).frac 6).up

private theorem cQuadratic_term (z : Jet F) : Term z 2 (cQuadratic z) := by
  unfold cQuadratic
  ring_nf
  repeat' first | apply Term.add | apply Term.sub
  all_goals apply Term.mono
  all_goals
    repeat' first
    | apply Term.mul | apply Term.pow | apply Term.frac | apply Term.minus
    | apply Term.num | apply Term.real
    | exact Term.x | exact Term.p | exact Term.t | exact Term.a | exact Term.b
    | exact Term.r | decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in -- normalize the full C row and check the remaining weights
private theorem c_tail (h : Correct z) :
    Term z 3 (-2*z.C - z.G * (angularError z -
      (radialError z * cMultiplier z + cQuadratic z))) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  have hu := radialTerm h
  simp only [Jet.C]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,radialError,angularError,
    principalA,rate,cMultiplier,cQuadratic]
  ring_nf
  repeat' first | apply Term.add | apply Term.sub
  all_goals apply Term.mono
  all_goals
    repeat' first
    | apply Term.mul | apply Term.pow | apply Term.frac | apply Term.minus
    | apply Term.num | apply Term.real
    | exact Term.x | exact Term.p | exact Term.t | exact Term.a | exact Term.b
    | exact Term.s | exact Term.k | exact Term.r | exact Term.one | exact hu | decide

/-- The angular estimate uses only Q, C and the flow with G nonzero.
Any terms containing D²α cancel in the row itself. -/
theorem angularLow (h : Correct z) : Lower z 2 (angularError z) := by
  exact Lower.of_row h.spin (by rw [h.C,mul_zero] : -2*z.C = 0) (c_tail h)
    (((radialLow h).mul (cMultiplier_term z)).add (cQuadratic_term z).lower)

end

end QS.RankTransverse.V.Fast.Projective
