module

public import QS.Proofs.PlaceMixtureResidual

/-! Small residuals for both fractional tests at spin poles. Each
identity is checked on the actual symbolic arclength jets. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Cross

open Formula Cert Face Rows

noncomputable section

def n := x 2
def t := x 18
def P := x 13
def U := x 14

def linear (a b c' : ℤ) := add (add (sc a (x 9)) (sc b (x 10))) (sc c' (x 11))
def tailF (a b : ℤ) := add (sc a P) (sc b U)
def quad (a b c' : ℤ) := add (mul (tailF a b) P) (sc c' (sqF U))

def q₆ := add (linear (-490) 405 (-162)) (quad 135 594 (-81))
def c₆ := add (linear (-990) 1005 (-342)) (quad 360 2854 (-1542))
def m₆ := add (linear (-6240) 6180 (-2292)) (quad 1260 24324 (-17567))

theorem firstQ_ok : check 1 (add (sc 25 firstQ) (sc 72 (mul (sqF n) (tailF 5 (-6))))) = true := by
  decide +kernel
theorem ric₆_ok : check 1 (subF (sc 5 (ric false)) (sc 4 (mul (sqF n) (x 9)))) = true := by
  decide +kernel
theorem q₆_ok : check 1 (add (sc 75 (q false)) (sc 2 (mul (sqF n) q₆))) = true := by
  decide +kernel
theorem c₆_ok : check 1 (add (sc 25 (cRow false)) (sc 6 (mul (mul (sqF n) t) c₆))) = true := by
  decide +kernel
theorem m₆_ok : check 1 (subF (sc 25 (mRow false)) (sc 12 (mul (sqF n) m₆))) = true := by
  decide +kernel

def pair (a b c' i j : ℤ) := add (mul n (linear a b c')) (mul t (tailF i j))
def r₅ := add (sc (-1) (mul n (x 9))) (mul t (tailF 4 (-4)))
def q₅ := pair 10 0 (-12) 48 (-31)
def c₅ := add (mul (mul n t) (linear 288 (-288) (-528)))
  (subF (tailF 150 59) (sc 288 (mul Spin.W U)))
def m₅ := subF (pair (-395) 432 792 968 217) (sc 1296 (mul Spin.W (mul t U)))
def n₅ := add (add (pair (-29816) 3024 16548 17136 (-40309))
    (mul Spin.W (pair (-768) 0 192 31040 (-23536))))
    (sc 20736 (mul (x 25) (mul P t)))

theorem firstM_ok : check 4 (subF (sc 2 firstM) (sc 45 (mul (sqF n) (tailF 2 (-1))))) = true := by
  decide +kernel
theorem ric₅_ok : check 4 (subF (sc 2 (ric true)) (mul n r₅)) = true := by decide +kernel
theorem q₅_ok : check 4 (subF (sc 12 (q true)) (mul n q₅)) = true := by decide +kernel
theorem c₅_ok : check 4 (subF (sc 16 (cRow true)) (mul n c₅)) = true := by decide +kernel
theorem m₅_ok : check 4 (subF (sc 8 (mRow true)) (mul n m₅)) = true := by decide +kernel
theorem n₅_ok : check 4 (subF (sc 24 nRow) (mul (mul (x 19) (sqF n)) n₅)) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Cross
