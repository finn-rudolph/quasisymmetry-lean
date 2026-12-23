module

public import QS.Data.ClockProfileShared

/-! A common input for the column bounds and the modular minor grids.
Only seven polynomials per profile are stored. Use exactly the same
multipliers and selection of rows as in ClockProfileMatrix. -/

@[expose] public section
namespace QS.ClockProfile.Kind

def cachedRow (s : Kind) (i : Fin 22) : P s :=
  P.shift (multiplier i) 1 (s.cachedRows[(s.select i).val]?.getD [])

theorem row_eq_cached {s : Kind} (h : s.rows = s.cachedRows) : s.row = s.cachedRow := by
  funext i
  rw [row,cachedRow,← h,List.getElem?_eq_getElem (s.select i).isLt]
  rfl

end QS.ClockProfile.Kind
