module

public import QS.Lib.IndependentClockExclusionBoundedFace

/-! Leading Q,C at divergent tilt and speed at most linear. Work at
spin cost one until the final sublinear-spin refinement. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert

noncomputable section

def profileD := sum [.c 2,mul (.c (-4)) (x 25),mul (.c 2) (x 27),mul (.c (-1)) (x 37)]
def norm := add (mul (.c 4) p2) y2

def subQ :=
  prod [alpha,p2,sum [prod [alpha,k2,add profileD (.c (-4))],mul (.c (-4)) k2,
    prod [.c (-4),add alpha (.c 4),y2]]]

def subC :=
  let f := sum [prod [.c 3,add profileD (.c (-2)),power alpha 2],mul (.c 2) alpha,.c 9]
  let g := add (mul (.c (-18)) (power alpha 2)) (mul (.c (-58)) alpha)
  prod [.c 6,x 12,p2,add (mul k2 f) (mul y2 g)]

def unitQ := prod [p2,add (mul k2 (add profileD (.c (-8)))) (mul (.c (-20)) norm)]
def unitC := prod [.c 6,x 12,p2,add (mul k2 (add (mul (.c 3) profileD) (.c 5)))
  (mul (.c (-76)) norm)]

def hotMiddle :=
  let f := sum [mul (.c 3) profileD,.c 4,mul (.c 2) beta,mul (.c (-1)) (power beta 2)]
  let g := sum [mul (.c 2) (power beta 3),mul (.c 21) (power beta 2),mul (.c 42) beta,.c 11]
  prod [.c 6,x 12,p2,add (mul k2 f) (prod [.c (-4),p2,g])]

theorem sub_q : test base point 2 4 alpha unit true jet_Q2_0 subQ = true := by decide +kernel
theorem sub_c : test base point 3 5 alpha unit true jet_C_0 subC = true := by decide +kernel
theorem unit_q : test point point 4 4 unit unit true jet_Q2_0 unitQ = true := by decide +kernel
theorem unit_c : test point point 5 5 unit unit true jet_C_0 unitC = true := by decide +kernel
theorem hot_middle : test floor point 4 5 unit beta true jet_C_0 hotMiddle = true := by
  decide +kernel

end
end QS.ClockExclusion.Edge
