module

public import QS.Lib.ParticularPlaceCPV
public import QS.Data.RowLiftJetC32

/-! Finite check for the unrestricted profiles. The stages are separate
modules to bound the number of large kernel reductions running at once. -/

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

/-- Change in 24 C₃₂, in the variable order of auxData. Written as
-36 k² x B₀₃ + 6 (k² + 3 k⁻² + 3 k² x²/n²) j₂. -/
def correction : CPoly :=
  let K := mulP (var 0) (var 0)
  let Ki := mulP (var 1) (var 1)
  let sigmaSq := mulP pilotSigma pilotSigma
  addP (shiftP (-36) 0 (mulP (mulP K (var 4)) (fullP.b 0 3)))
    (shiftP 6 0 (mulP (addP K (shiftP 3 0 (addP Ki (mulP K sigmaSq)))) fullP.j₂))

def fullC := addP RowLift.jet_C32_0 correction

def term3 := subO pvEntry (mulO B (cstO 1 [(3, 0)]) puEntry)

theorem check_c : finalCheck 64 64 fullC 6 0 0 0 term3 = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
