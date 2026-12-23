module

public import QS.Statements.ActiveClockField_witness
import QS.Proofs.ClockTurnExampleRows

namespace QS

open ClockTurnExample

public theorem ActiveClockField_witness.proof : ActiveClockField_witness :=
  ⟨d, regular, compatible, analytic, p4, rfl, rfl, rfl, negative, square, speed,
    turn, acceleration, algebraic 0, cosine_zero, fun l => ⟨zero_norm l, amplitude l⟩⟩

end QS
