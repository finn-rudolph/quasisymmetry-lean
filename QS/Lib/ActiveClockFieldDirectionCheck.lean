module

public import QS.Lib.ActiveClockFieldSignRules

/-! The fourth layer of the differential consequence on the signed fibre. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed RowLift

noncomputable section

def directionSub : List (ℕ × Packed) :=
  [(48, piece DDL 3), (47, piece DB 3), (46, piece DL 2), (45, piece B 2),
   (44, piece L 1), (40, const 1), (42, times (const 2) J)]

def yCode := plus W J

def Pcol := plus (sq (sq yCode)) (plus
  (plus (prod [const (-12), J, sq yCode, yCode]) (times (const 4) (sq yCode)))
  (times (plus (times (const (-128)) J) (neg (prod [const 24,sq (v 0),Z,yCode]))) yCode))

def Qcol := plus (sq (sq yCode)) (plus (prod [const 4,J,sq yCode,yCode]) (times (const 20) (sq yCode)))

def Tcol := plus (prod [const (-32),N,sq yCode,yCode])
  (times (plus (times (const (-48)) (v 4)) (prod [const 56,J,N])) (sq yCode))

def dirCode := plus (plus (times U Pcol)
  (times (plus (v 5) (neg (times J (v 12)))) Qcol)) Tcol

def dirTarget := prod [const 24, sq (v 1), G, dirCode]

def dirRules := [rJ,rJ,rK,rK,rG,rG,rG]

def certified (p q : Packed) (rs : List Rule) :=
  check ((plus p (neg q)).rewriteAll rs) (raw [])

theorem dir_check :
    certified ((piece prolonged 4).substs directionSub) dirTarget dirRules = true := by
  decide +kernel

end

end QS.ActiveClock.Polar
