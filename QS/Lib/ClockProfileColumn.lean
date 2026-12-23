module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Defs

/-! A column factor can vanish at the point where we specialize.
Move it onto the vector before taking any determinant. -/

public section

namespace QS.ClockProfile

/-- Apply with a column other than the constant column. Then the vector's
constant coordinate stays 1 even if the new coordinate becomes zero. -/
theorem moveColumn {ι κ K : Type} [Fintype κ] [DecidableEq κ] [Field K]
    (M N : Matrix ι κ K) (v : κ → K) (j : κ) (b : K)
    (col : ∀ i k, M i k = N i k * (if k = j then b else 1))
    (hv : M.mulVec v = 0) :
    N.mulVec (fun k => (if k = j then b else 1) * v k) = 0 := by
  funext i
  rw [← hv]
  simp only [Matrix.mulVec, dotProduct, col, mul_assoc]

end QS.ClockProfile
