module

public import QS.Lib.ParticularPlacePolarM
public import QS.Lib.ParticularPlacePolarChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! With scale (k-k₀)/p, let a be the pole order of p and b
the order of the chosen scale for p(p-JY), both measured in k-k₀.
The open edge allows b = 0. At b = 1 use both C and M. -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Formula

noncomputable section

def polarCoeffs (u : ℕ → ℂ) (K X J Q a b : ℂ) :=
  putSign J (polarValue u K X Q (-(a+1)*K) (-a*K) ((a+b)*K))

variable {u : ℕ → ℂ} {K X J Q a b : ℂ}

theorem c_polar_value :
    eval (polarCoeffs u K X J Q a b) (top wr wu 3 3 (signPoly rowC)) =
      -24 * J * Q * K ^ 3 * (2 * a + b) * (a - b + 1) * (2 * a - b + 2) := by
  have he := check_ok c_polar_lead (polarCoeffs u K X J Q a b)
  change eval (polarCoeffs u K X J Q a b) _ = _ at he
  rw [he]
  norm_num only [detC, val, polarCoeffs, putSign, polarValue, rise, ↓reduceIte]
  ring

theorem c_polar_edge_value :
    eval (polarCoeffs u K X J Q a 1) (top wr wg 3 2 (signPoly rowC)) =
      -24 * J * Q * K ^ 3 * (2 * a + 1) * a * (2 * a + 1) +
      6 * J * K ^ 4 * a * (2 * a + 1) := by
  have he := check_ok c_polar_tie (polarCoeffs u K X J Q a 1)
  change eval (polarCoeffs u K X J Q a 1) _ = _ at he
  rw [he]
  norm_num only [edgeC, detC, power, val, polarCoeffs, putSign, polarValue, rise, ↓reduceIte]
  ring

theorem m_polar_edge_value :
    eval (polarCoeffs u K X J Q a 1) (top wr wg 4 3 (signPoly Rows.rowM)) =
      -48 * K⁻¹ ^ 2 * K ^ 4 * Q * a * (a + 1) * (2 * a + 1) * (3 * a + 2) := by
  have he := check_ok m_polar_tie (polarCoeffs u K X J Q a 1)
  change eval (polarCoeffs u K X J Q a 1) _ = _ at he
  rw [he]
  norm_num only [edgeM, power, val, polarCoeffs, putSign, polarValue, rise, ↓reduceIte]
  ring

end

end QS.PressurePlace.Face
