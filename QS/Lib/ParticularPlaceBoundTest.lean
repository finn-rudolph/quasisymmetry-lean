module

public import QS.Lib.ParticularPlaceReduce

/-! Leading C,M at bounded poles. Use V=p₀/(Jn), E=b₀₂−b₂₀.
The sign sits in slot 19 of the test arguments only. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def fixedW := weight 1 0 0

def boundModel : ℕ → Formula
  | 0 | 1 => c 1
  | 4 => mul (x 19) (x 2)
  | 5 => mul (mul (x 19) (x 2)) (x 5)
  | 6 | 7 | 8 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 | 26 => zeroF
  | 27 => add (x 25) (x 27)
  | i => x i

def mixTerm := add (add (x 28) (mul (c (-1)) (x 30)))
    (mul (x 19) (add (x 29) (mul (c (-1)) (x 31))))

def evenTerm := add (mul (c 2) (x 25)) (x 37)

def atEV (a b e : ℤ) := add (mul (c a) (x 27)) (add (mul (c b) (x 5)) (c e))

def fixedC :=
  let y := add (atEV (-108) 132 (-54)) (mul (c (-48)) (power (x 5) 2))
  let u := add (mul (x 27) (atEV (-72) 36 (-12))) (mul evenTerm (atEV (-36) 18 (-12)))
  let v := add (mul (mul (x 2) (x 35)) (atEV (-72) 84 (-36))) (mul (mul (x 2) (x 12)) y)
  add (mul (x 2) (add (add u v) (mul (c 36) mixTerm))) (mul (c (-12)) (x 32))

def fixedM :=
  let u := add (mul (x 27) (atEV (-144) 36 (-54))) (mul evenTerm (atEV 18 (-18) 9))
  let v := add (mul (x 5) (add (mul (c (-36)) (x 5)) (c 24))) (c (-15))
  mul (power (x 2) 2) (add (add u v) (mul (c 144) mixTerm))

theorem fixedC_bound : good fixedW flat 2 0 rowC = true := by decide +kernel

theorem fixedM_bound : good fixedW flat 2 0 rowM = true := by decide +kernel

theorem fixedC_check : checked boundModel (top fixedW flat 2 0 rowC) fixedC = true := by
  decide +kernel

theorem fixedM_check : checked boundModel (top fixedW flat 2 0 rowM) fixedM = true := by
  decide +kernel

end QS.PressurePlace.Face
