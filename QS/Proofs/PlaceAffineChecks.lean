module

public import QS.Proofs.PlaceAffineDouble
public import QS.Proofs.PlaceAffineExceptional
public import QS.Proofs.PlaceAffineBezout

/-! Compare the coefficient calculations with the scalar equations used
in the Bézout checks. Each check starts at the integer Q, C, M tables,
including the unrestricted-profile corrections. -/

public section

namespace QS.PressurePlace.Affine

open Data

theorem negative_rows : reproduces (Double.three (-1) 9) Negative.rows = true := by
  decide +kernel

theorem positive_rows : reproduces (Double.three 5 583) Positive.rows = true := by
  decide +kernel

theorem single_rows : reproduces Linear.four Single.rows = true := by
  decide +kernel

theorem Double.exclude {u : ℕ → ℂ} (s : Scaled false u)
    (hn : u 4 ≠ 0) (hl : u 7 = u 4) (hy : u 5 = -1 / 9 ∨ u 5 = 5 / 583) : False := by
  rcases hy with hy | hy
  · exact inconsistent (vanish (a := -1) (b := 9) s hn hl (by rw [hy]; norm_num))
      negative_rows negative_cert
  exact inconsistent (vanish (a := 5) (b := 583) s hn hl (by rw [hy]; norm_num))
    positive_rows positive_cert

theorem Linear.exclude {u : ℕ → ℂ} (s : Scaled true u) (n : Normal u) : False :=
  inconsistent (vanish n s) single_rows single_cert

end QS.PressurePlace.Affine
