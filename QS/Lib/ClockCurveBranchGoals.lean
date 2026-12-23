module

public import QS.Lib.ClockCurveBranchChecks

@[expose] public section
namespace QS.ClockCurve.Curve.Branch.Check
open ActiveClock Form Slice.Lift
noncomputable section

def mul (n : ℤ) (p : Packed) := Packed.times (Packed.const n) p
def mq := prod [sum [times (num 2) s,num (-3)],sum [s,num (-3)],Form.plus U (neg V)]
def mc := sum [times U (sum [times (num (-48)) (sq s),times (num 180) s,num (-162)]),
  times V (sum [times (num 30) (sq s),times (num (-153)) s,num 162])]
def hq := sum [times (num (-14)) L,times (num (-2)) U,times (num 2) V,times (num (-8)) d₀,num 43]
def hc := sum [times (num 456) L,times (num (-12)) U,times (num (-33)) V,
  times (num (-156)) d₀,times (num 216) W,num (-234)]
def hm := sum [times (num 12) W,times (num 10) L,times (num (-7)) d₀,num (-2)]
def hn := sum [times (num 108) W,times (num 6) L,times (num 33) d₀,num 80]

def rq := sum [times (sq G) (sum [times (num 126) (sq L),times (num 408) L,
  times (num (-144)) X,times (num 108) U,times (num 36) V,num (-218)]),
  times G (sum [times (num 18) (sq L),times (num 150) L,times (num (-36)) X,
  times (num 36) U,times (num (-108)) W,num (-97)]),
  times (num (-6)) L,times (num (-18)) (sq W),num (-23)]
def rc := sum [times (cube G) (sum [times (num 612) (sq L),times (num 1128) L,
  times (num (-228)) X,times (num 360) U,times (num 144) V,num 292]),
  times (sq G) (sum [times (num 96) (sq L),prod [num (-144),L,W],times (num 780) L,
  times (num (-66)) X,times (num 96) U,times (num 12) V,times (num (-36)) W,num 776]),
  times G (sum [prod [num (-36),L,W],times (num 66) L,times (num (-36)) (sq W),
  times (num 84) W,times (num (-96)) (v 30),num 100])]

end
end QS.ClockCurve.Curve.Branch.Check
