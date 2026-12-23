module

public import QS.Lib.ParticularPlaceFour
public import QS.Lib.ParticularPlaceSignedEval
public import QS.Lib.ActiveClockFieldReduced

/-! The two signed faces of Q₂ and C. Slot 19 holds the sign, the
six oscillator inputs move to 39 through 44. Keeping them in the
substitution checks directly that none occurs on either face. -/

@[expose] public section
namespace QS.PressurePlace.Face.ClockPhase

open Cert RowLift Formula

noncomputable section

def signed (i : ℕ) := if 19 ≤ i ∧ i < 25 then x (i+20)
  else if i < 39 then signedVar i else x (i+6)

def sub (p : CPoly) := substitute signed 39 p
def changed (p : CPoly) := sumAll ((sub p).poly.map fun t => [lower 8 t])
def valid (p : CPoly) := p.all (fun e => decide (e.2 < 256^39)) && (sub p).safe

theorem q_ok : valid jet_Q2_0 = true := by decide +kernel
theorem c_ok : valid jet_C_0 = true := by decide +kernel
theorem c32_ok : valid jet_C32_0 = true := by decide +kernel

def atUnit := weight 0 1 (-1)

theorem unit_q : good atUnit flat 2 0 (changed jet_Q2_0) = true := by decide +kernel
theorem unit_c : good atUnit flat 3 0 (changed jet_C_0) = true := by decide +kernel
theorem zero_q : good lossFour flat 4 0 (changed jet_Q2_0) = true := by decide +kernel
theorem zero_c : good lossFour flat 6 0 (changed jet_C32_0) = true := by decide +kernel

def signedQ :=
  let d := add (mul (c (-4)) (x 25)) (add (mul (c 2) (x 27))
    (add (mul (c (-1)) (x 37)) (c (-2))))
  add (mul (power (x 0) 2) d) (add (mul (c 4) stepK) (mul (c (-8)) (x 12)))

theorem unit_q_value :
    check signModel 39 (top atUnit flat 2 0 (changed jet_Q2_0)) signedQ = true := by
  decide +kernel

theorem unit_c_value :
    check signModel 39 (top atUnit flat 3 0 (changed jet_C_0)) signedC = true := by
  decide +kernel

theorem zero_q_value :
    checked (atIndex 4 (atZero (-1))) (top lossFour flat 4 0 (changed jet_Q2_0)) fourQ = true := by
  decide +kernel

theorem zero_c_value :
    checked (atIndex 4 (atZero (-1))) (top lossFour flat 6 0 (changed jet_C32_0)) fourC = true := by
  decide +kernel

end
end QS.PressurePlace.Face.ClockPhase
