module

public import QS.Lib.ClockUnitPlaceFaces

/-! Direct checks of all leading tests at a unit of curvature. No certificate data beyond the four
RowLift inputs are used. -/

public section

namespace QS.ClockCurve.Curve.UnitPlace.Face

open ActiveClock Form RowLift
open Grade (plain)

theorem tiltQ_ok : topTilt.run (plain 6) jet_Q2_0 tiltQ = true := by decide +kernel
theorem tiltC_ok : topTilt.run (plain 8) jet_C_0 tiltC = true := by decide +kernel
theorem wideQ_ok : wide.run ⟨2,0,2⟩ jet_Q2_0 wideQ = true := by decide +kernel
theorem tiedC_ok : tied.run (plain 5) jet_C_0 tiedC = true := by decide +kernel
theorem tiedN_ok : tied.run (plain 7) jet_N_0 tiedN = true := by decide +kernel
theorem subQ_ok : sub.run ⟨2,2,0⟩ jet_Q2_0 subQ = true := by decide +kernel
theorem midC_ok : mid.run ⟨3,1,1⟩ jet_C_0 midC = true := by decide +kernel
theorem underQ_ok : under.run ⟨1,1,0⟩ jet_Q2_0 underQ = true := by decide +kernel
theorem underC_ok : under.run ⟨2,1,0⟩ jet_C_0 underC = true := by decide +kernel
theorem nearQ_ok : near.run ⟨3,0,1⟩ jet_Q2_0 nearQ = true := by decide +kernel
theorem edgeQ_ok : edge.run (plain 2) jet_Q2_0 edgeQ = true := by decide +kernel
theorem edgeC_ok : edge.run (plain 3) jet_C_0 edgeC one [Tilt.rj] = true := by decide +kernel
theorem edgeM_ok : edge.run (plain 4) jet_M_0 edgeM K [Tilt.rk,Tilt.rk] = true := by decide +kernel
theorem edgeN_ok : edge.run (plain 5) jet_N_0 edgeN = true := by decide +kernel

theorem checks : Checks := ⟨tiltQ_ok,
  tiltC_ok,
  wideQ_ok,
  tiedC_ok,
  tiedN_ok,
  subQ_ok,
  midC_ok,
  underQ_ok,
  underC_ok,
  nearQ_ok,
  edgeQ_ok,
  edgeC_ok,
  edgeM_ok,
  edgeN_ok⟩

end QS.ClockCurve.Curve.UnitPlace.Face
