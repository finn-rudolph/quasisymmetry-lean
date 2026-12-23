module

public import QS.Lib.ParticularPlaceSignM

/-! For a finite spin pole, write r = 1/p, u = k-k₀ and D of
size 1/(ru). In signed variables the orders to compare are that
of p q and that of u. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Rows

def poleWeight (p q : ℤ) : ℕ → ℤ
  | 5 => p
  | 6 => p + 1
  | 7 => p + 2
  | 8 => p + 3
  | 9 => p + 4
  | 10 => p + 5
  | 11 => p + 6
  | 12 => q
  | 13 => q + 1
  | 14 => q + 2
  | 15 => q + 3
  | 16 => q + 4
  | 17 => q + 5
  | 18 => q + 6
  | _ => 0

def wr := poleWeight 1 (-1)
def wu := poleWeight 0 0
def wg := poleWeight 0 (-1)

theorem c_polar_bound : good wr wu 3 3 (signPoly rowC) = true := by decide +kernel

theorem c_polar_edge : good wr wg 3 2 (signPoly rowC) = true := by decide +kernel

end QS.PressurePlace.Face
