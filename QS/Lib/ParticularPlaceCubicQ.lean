module

public import QS.Lib.ParticularPlaceCubicPv

@[expose] public section

namespace QS.PressurePlace.Rows

open PressureInput Cert

noncomputable section

/-- Change in 12 Q₃ for arbitrary B₀₃ and j₂. The two displayed
groups are multiplied by 6 n. The tilt here is x = -n σ. -/
def q3Change : CPoly :=
  let b := addP (shiftP 12 0 (mulP kiSq (var 5)))
    (addP (shiftP (-12) 0 (mulP (mulP (var 3) (var 4)) (var 12)))
      (shiftP (-6) 0 (mulP kSq (var 4))))
  let j := addP (shiftP 5 0 kSq)
    (addP (negP kiSq) (addP (negP tiltSq) (shiftP 4 0 (mulP (var 3) (var 12)))))
  shiftP 6 (256 ^ 2) (addP (mulP b (fullP.b 0 3)) (mulP j fullP.j₂))

def fullQ3 := addP RowLift.jet_Q3_0 q3Change

def fullTerm30 := termAtO 3 2 0 fullPuX fullPvX

theorem fullQ3_check :
    finalCheck 64 64 fullQ3 24 (256 ^ 2) 0 0 fullTerm30 = true := by
  decide +kernel

end

end QS.PressurePlace.Rows
