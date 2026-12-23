module

public import QS.Proofs.ParticularPlaceState
public import QS.Lib.ParticularPlaceCResonant

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)

include a

theorem c : CIdentity a.curve (Rows.constants d s) (d.germX s) (d.coord s 2) (d.coord s 3) :=
  Face.c_germ a.reg a.mem a.part a.rows.1 a.curve

end QS.PressurePlace.Orbit
