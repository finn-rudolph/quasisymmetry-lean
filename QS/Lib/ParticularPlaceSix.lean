module

public import QS.Lib.ParticularPlaceCut

/-! The final three coefficients on the second branch at a zero of curvature. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula

def lossSix := weight (-1) 2 (-4)

def lin (a b : ℤ) := add (mul (c a) (x 4)) (c b)
def quad (a b t : ℤ) := add (mul (lin a b) (x 4)) (c t)
def cub (a b t s : ℤ) := add (mul (quad a b t) (x 4)) (c s)

def stepA := add (mul (c 2) (x 27)) (add (mul (c (-4)) (x 25)) (mul (c (-1)) (x 37)))

def sixForm (a : ℤ) (j : ℕ) (S T R : Formula) :=
  baseFactor a j (mul (x 2)
    (add (mul S stepA) (add (mul (mul (x 4) T) stepZ) R)))

def sixQ := sixForm 2 0 (lin (-2) (-2)) (lin 16 32) (c (-3))

def sixC := sixForm 8 1 (quad (-4) (-22) (-6)) (quad 32 (-176) 96) (lin (-3) (-9))

def sixH := sixForm 32 2 (cub (-4) (-18) 18 14) (cub 32 (-208) 256 (-224))
  (quad (-3) (-6) 21)

theorem q_six_bound : good lossSix flat 2 0 (cut (signPoly rowQ)) = true := by
  decide +kernel

theorem c_six_bound : good lossSix flat 4 0 (cut (signPoly rowC32)) = true := by
  decide +kernel

theorem q_six :
    checked (atIndex 6 (atZero (-1))) (top lossSix flat 2 0 (cut (signPoly rowQ))) sixQ =
      true := by decide +kernel

theorem c_six :
    checked (atIndex 6 (atZero (-1))) (top lossSix flat 4 0 (cut (signPoly rowC32))) sixC =
      true := by decide +kernel

end QS.PressurePlace.Face
