module

public import QS.Proofs.RankMixedJets
import QS.Lib.RankRowsTwo
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! **`RankMixed.Row20Identity`** (degree two of `BinormalMixedRigidity`): `R₂₀ = 2w (Df₂ - fd₂)` in
L with `e ≠ 0`.

The closed form `RankRows.row_two_zero_closed` (`b = 0`, tilt law) gives
`R₂₀ = 2K Df₂ + initialTwoZero d`. In L with `e ≠ 0` (`h = 1`, `j = d₃ = 0`) the closed part
is `-2K fd₂` with `fd₂ = Data.fd2` in the generated data, evaluated at `w = K`, `iw = 1/K`,
`m = -s` and the state jets `x⁽ⁱ⁾`, `y⁽ⁱ⁾` (`i ≤ 2`). -/

public section

namespace QS.RankMixed

open QS.RankOne

theorem deriv_y (d : RankOne.Data) : deriv (y d) = deriv d.τ := by
  funext t
  exact deriv_sub_const (f := d.τ) d.c.I

theorem xj_zero (d : RankOne.Data) (l : ℝ) : xj d l 0 = d.L₀ l := rfl

theorem xj_one (d : RankOne.Data) (l : ℝ) : xj d l 1 = deriv d.L₀ l := rfl

theorem yj_zero (d : RankOne.Data) (l : ℝ) : yj d l 0 = d.τ l - d.c.I := rfl

theorem yj_one (d : RankOne.Data) (l : ℝ) : yj d l 1 = deriv d.τ l := by
  simp only [yj, Function.iterate_one, deriv_y]

theorem yj_two (d : RankOne.Data) (l : ℝ) : yj d l 2 = deriv (deriv d.τ) l := by
  simp only [yj, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, deriv_y,
    Function.id_def]

/-- `R₂₀ = 2w (Df₂ - fd₂)` (degree two of `BinormalMixedRigidity`). -/
theorem row20_identity_proof : Row20Identity := by
  intro d J hL he reg ric l hl
  obtain ⟨hh, hb, hj, _, hd⟩ := hL
  have hd3 := hd he
  have hk := (reg.positive l hl).ne'
  rw [RankRows.row_two_zero_closed reg ric hb l hl, RankRows.initialTwoZero]
  simp only [Data.fd2, Algebra.algebraMap_self_apply, xj_zero, xj_one, yj_zero, yj_one, yj_two, w,
    m, hh, hj, hd3, Data.K]
  field_simp
  ring

end QS.RankMixed
