module

public import QS.Lib.ParticularAlgCubicFinalV

/-! The change in 12 Q₃ at arbitrary B₀₃ and j₂. -/

@[expose] public section

namespace QS.ParticularAlg.Rows

open PressureInput PressureQuartic Cert

noncomputable section

def qCorr : CPoly :=
  let bp := addP (shiftP 12 0 (mulP kiSq (var 5)))
    (addP (shiftP (-6) 0 (mulP kSq (var 4)))
      (shiftP (-12) 0 (mulP (mulP (var 3) (var 4)) (var 12))))
  let jp := addP (shiftP 5 0 kSq) (addP (negP kiSq)
    (addP (shiftP 4 0 (mulP (var 3) (var 12))) (negP tiltSq)))
  shiftP 6 (256^2) (addP (mulP bp (fullP.b 0 3)) (mulP jp fullP.j₂))

def post : OTab := subO (mulO B (cstO 1 [(3,0)]) (coeffO 3 0 vAfter)) (coeffO 2 1 uAfter)

theorem cubic_check :
    finalCheck 64 64 (addP RowLift.jet_Q3_0 qCorr) 6 (256^2) 0 0 post = true := by decide +kernel

end

end QS.ParticularAlg.Rows
