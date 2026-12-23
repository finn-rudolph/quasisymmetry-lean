module

public import QS.Lib.IndependentClockExclusionSignedFace

/-! Pre-elimination forms of 24C at the signed boundary. The
coefficient of the spin component is linear because point and down
must both be attained. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert

noncomputable section

def limitColdC :=
  let f := sum [mul (.c 8) (power alpha 3),mul (.c 32) (power alpha 2),
    mul (.c (-24)) alpha,.c (-32)]
  let g := sum [power alpha 2,mul (.c (-5)) alpha,.c (-4)]
  prod [.c 12,x 19,power (x 5) 3,add (prod [x 5,x 12,f]) (mul k2 g)]

def limitHotC :=
  let f := sum [mul (.c 152) (power alpha 3),mul (.c 216) (power alpha 2),.c (-64)]
  let g := sum [prod [.c (-3),signedD,power alpha 2],mul (.c 7) (power alpha 2),
    mul (.c (-4)) alpha,.c (-8)]
  prod [.c 6,x 19,power (x 5) 3,plusOne,add (prod [x 5,x 12,f]) (mul k2 g)]

theorem edge_cold_c : test point down 5 3 alpha limitB false signedC limitColdC = true := by
  decide +kernel

theorem edge_hot_c : test point down 5 3 alpha limitB true signedC limitHotC = true := by
  decide +kernel

end
end QS.ClockExclusion.Edge
