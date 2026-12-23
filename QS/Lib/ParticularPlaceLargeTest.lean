module

public import QS.Lib.ParticularPlaceRaw
public import QS.Lib.ParticularPlaceNominal

/-! Simultaneous top parts at the two ends when x dominates the speed.
V=L/x, A the exponent of x times V, and Z=Y/(k²x²). -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

def largeW := weight 0 1 2
def leftW := weight (-1) 2 2
def rightW := weight 1 0 2

def largeModel :=
  let V := x 4
  let A := x 5
  unitK (nominal (c 1) (add (c 1) V) (x 12) A (mul (c 2) (add A V)))

def largeTerm (a b t d e f h : ℤ) :=
  let V := x 4
  let A := x 5
  let u := add (mul (c a) (power V 2)) (mul (c b) (mul V A))
  let w := add (mul (c t) V) (mul (c d) (mul (x 12) (x 2)))
  let v := add (mul (c e) (power A 2)) (add (mul (c f) A) (c h))
  add (add u w) v

def largeQ := mul (mul (c 4) (power (x 12) 2)) (largeTerm 8 28 (-11) (-3) 20 (-10) (-1))

def largeC := mul (mul (c 12) (power (x 12) 3)) (largeTerm 32 112 (-70) (-22) 80 (-66) (-9))

theorem left_q : good leftW largeW 8 6 rowQ = true := by decide +kernel
theorem left_c : good leftW largeW 10 8 rowC = true := by decide +kernel
theorem right_q : good rightW largeW 4 6 rowQ = true := by decide +kernel
theorem right_c : good rightW largeW 6 8 rowC = true := by decide +kernel

theorem left_right_q :
    top leftW largeW 8 6 rowQ = top rightW largeW 4 6 rowQ := by decide +kernel
theorem left_right_c :
    top leftW largeW 10 8 rowC = top rightW largeW 6 8 rowC := by decide +kernel

theorem large_q : check largeModel 39 (top leftW largeW 8 6 rowQ) largeQ = true := by
  decide +kernel

theorem large_c : check largeModel 39 (top leftW largeW 10 8 rowC) largeC = true := by
  decide +kernel

end QS.PressurePlace.Face
