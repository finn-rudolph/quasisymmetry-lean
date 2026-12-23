module

public import QS.Lib.ActiveClockFieldSurfaceRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Scaled expansions in the two charts of V. -/

public section

namespace QS.ActiveClock.Torsion.Surface

open Packed Cert

theorem q_tail : residual qrem 2 = true := by decide +kernel

theorem c_tail : residual crem 3 = true := by decide +kernel

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {e : K} {R : Subring K}

theorem q_expansion (f : Frame x δ) (he : e ∈ R) (hz : Polar.Contains R (zoom e x) slots) :
    ∃ r ∈ R, e^2 * (8*x 44*δ (x 46)) = quad (x 45) (e*x 46) e + x 44*r := by
  obtain ⟨r, hr, h⟩ := expansion he hz q_tail (f.acc_val.add (q0_val x).neg)
  refine ⟨r,hr,?_⟩
  unfold quad at *
  linear_combination h

theorem c_expansion (f : Frame x δ) (he : e ∈ R) (hz : Polar.Contains R (zoom e x) slots) :
    ∃ r ∈ R, e^3 * (768*x 44^5*x 22) = shape (x 45) (e*x 46) e + x 44*r := by
  obtain ⟨r, hr, h⟩ := expansion he hz c_tail ((f.col_val.add (osc_val x)).add (c0_val x).neg)
  refine ⟨r,hr,?_⟩
  unfold shape at *
  linear_combination h

end QS.ActiveClock.Torsion.Surface
