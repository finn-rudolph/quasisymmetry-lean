module

public import QS.Lib.ActiveClockFieldProlong

/-! Specializing the fourth layer of the rate equations on the W-dominant chart. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open RowLift Packed

noncomputable section

def angularSub : List (ℕ × Packed) :=
  [(40, raw []), (42, raw []), (48, piece DDL 3), (47, piece DB 3),
   (46, piece DL 2), (45, piece B 2), (44, piece L 1), (40, raw []), (42, raw [])]

def angularFactor :=
  let guard := plus (prod [const 24, Z, G]) (const (-1))
  let q := plus (const 2) (prod [const (-12), sq (v 0), Z])
  prod [const 48, sq (v 1), G, v 5, sq (sq W), plus (const 1) (times guard q)]

theorem angular_check :
    check ((piece prolonged 4).substs angularSub) angularFactor = true := by
  decide +kernel

end

end QS.ActiveClock.Polar
