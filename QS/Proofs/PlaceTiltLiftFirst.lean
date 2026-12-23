module

public import QS.Proofs.PlaceTiltLiftPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! First-order compatibility at a bounded-spin pole. Riccati gives
V₁ = 2 X₁ and Q expresses n b₁₁ in terms of X₁. Thus both M and N
must annihilate X₁. Their factors are distinct affine polynomials
in the common shift Δ. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def lead := shape first alpha (c 0) prev₁ prev₂ (elim (c 1)) par

def pivot := mul (add (sc 52 (sqF alpha)) (c 1)) (x 10)

theorem q_one : Rule.check [] (subF (lead.row 4 rowQ)
    (sc 6 (mul alpha (subF (mul (x 2) (x 26)) pivot)))) = true := by decide +kernel

/-- Eliminate b₁₁ by Q, b₀₃ by Π = 0 and b₃₀ by M₀. -/
def B := mul (x 3) pivot

def c03 := add (x 29) (mul B (subF (sc 3 I.gap)
  (add (sc 3 (x 0)) (sc 20 (sqF alpha)))))

def c30 :=
  let y := sqF alpha
  let s := add (tri 3144 476 17 y) (mul (subF (sc 12 I.gap)
    (add (c 18) (sc 240 y))) I.gap)
  add (subF (x 30) (sqF B)) (mul (x 1) (add (mul (x 32) (x 3)) (mul (x 0) s)))

def parOne (i : ℕ) :=
  if i = 26 then B else if i = 31 then c03 else if i = 28 then c30 else par i

def one := shape first alpha (c 0) prev₁ prev₂ (elim (c 1)) parOne

def checks (a b : ℤ) := [Rule.mk 0 1 1 2 4,Rule.mk 1 1 1 3 3,Rule.mk 19 2 a b 12]

def factor (j : ℕ) (u v : ℤ) :=
  mul (mul (power alpha j) (x 10)) (add (sc u I.gap) (c v))

theorem m_left : Rule.check (checks (-1) 9)
    (add (sc 3 (one.row 4 leanM)) (factor 3 20898 17821)) = true := by decide +kernel
theorem m_right : Rule.check (checks 5 583)
    (add (sc 2915 (one.row 4 leanM)) (sc 9 (factor 3 8846442 (-19232591)))) = true := by
  decide +kernel

theorem n_left : Rule.check (checks (-1) 9)
    (add (one.row 7 fullN) (sc 48 (factor 6 10449 35248))) = true := by decide +kernel
theorem n_right : Rule.check (checks 5 583)
    (subF (sc 25 (one.row 7 fullN)) (sc 7632 (factor 6 83457 (-264760)))) = true := by
  decide +kernel

end
end QS.PressurePlace.LiftJet.Line.Bounded
