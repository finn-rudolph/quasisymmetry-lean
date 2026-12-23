module

public import QS.Lib.ParticularPlaceSpinChart

/-! When Y has growth k², use the three highest coefficients. In
the open interval k to k², just Q and C suffice. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Formula Rows

def spinW (y : ℤ) := weight 1 0 y
def spinZ := weight 0 0 1

def spinModel (b : Formula) (i : ℕ) : Formula :=
  if i = 19 then zeroF else
  unitK (nominal (x 4) (add (x 4) (x 5)) (x 12) zeroF (mul (x 5) b)) i

def highTerm (a b e f g : ℤ) :=
  add (add (mul (c a) (power (x 5) 2)) (mul (c b) (mul (x 5) (x 4))))
    (add (mul (c e) (mul (x 12) (x 2))) (add (mul (c f) (power (x 2) 2))
      (mul (c g) (power (x 4) 2))))

def highSpin (a : ℤ) (j : ℕ) (f : Formula) := mul (mul (c a) (power (x 12) j)) f

def openSpin (a b e f : ℤ) :=
  let D := mul (x 19) (x 5)
  add (add (mul (c a) (power D 2)) (mul (c (-a)) (mul D (x 5))))
    (add (mul (c b) (mul D (x 4)))
      (add (mul (c e) (mul (x 5) (x 4))) (add (mul (c (-1)) (power (x 2) 2))
        (mul (c f) (power (x 4) 2)))))

theorem high_q_bound : good (spinW 2) flat 4 0 rowQ = true := by decide +kernel
theorem high_c_bound : good (spinW 2) flat 6 0 rowC = true := by decide +kernel
theorem high_m_bound : good (spinW 2) flat 6 0 rowM = true := by decide +kernel

theorem high_q : check (spinModel (c 2)) 39 (top (spinW 2) flat 4 0 rowQ)
    (highSpin (-2) 2 (highTerm (-16) 22 6 (-1) 2)) = true := by decide +kernel
theorem high_c : check (spinModel (c 2)) 39 (top (spinW 2) flat 6 0 rowC)
    (highSpin (-12) 3 (highTerm (-32) 70 22 (-1) 9)) = true := by decide +kernel
theorem high_m : check (spinModel (c 2)) 39 (top (spinW 2) flat 6 0 rowM)
    (highSpin (-12) 4 (highTerm (-688) 786 186 (-29) 71)) = true := by decide +kernel

theorem open_q_bound : ends (spinW 1) spinZ 2 2 1 rowQ = true := by decide +kernel
theorem open_c_bound : ends (spinW 1) spinZ 3 3 1 rowC = true := by decide +kernel

theorem open_q : check (spinModel (x 19)) 39 (top (spinW 1) spinZ 2 2 rowQ)
    (highSpin (-2) 2 (openSpin (-8) 10 2 2)) = true := by decide +kernel
theorem open_c : check (spinModel (x 19)) 39 (top (spinW 1) spinZ 3 3 rowC)
    (highSpin (-12) 3 (openSpin (-16) 33 4 9)) = true := by decide +kernel

end QS.PressurePlace.Face
