module

public import QS.Proofs.ParticularPlaceZero
public import QS.Lib.ParticularPlaceNFinite
public import QS.Lib.ParticularPlaceLinear
public import QS.Lib.ParticularPlaceNLimit
import QS.Proofs.PlaceProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The unrestricted quartic bridge used for the two finite tests and
the bounded speed selection. This needs only the indicated projection
of the C₄₃ reduction, modulo lower weight terms. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

open Face Rows

/-- Restore the unrestricted C₄₃ row and all changed lower multipliers.
The two explicit groups in nLeading leave a common remainder satisfying
the four bounds of NProjection. -/
theorem n_projection : NProjection a.curve (constants d s)
    (d.germX s) (d.coord s 2) (d.coord s 3) :=
  Lift.projection a.reg a.mem a.part a.rows a.curve

theorem n_identity : NIdentity a.curve (constants d s)
    (d.germX s) (d.coord s 2) (d.coord s 3) := a.n_projection.identity

theorem speed_test (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (_hx : v (d.germX s) ≤ 1) (hl : v (d.coord s 2 - d.germX s) ≤ 1)
    (hy : v (d.coord s 3) ≤ 1) (j t : ℂ) (hj : j ^ 2 = -1)
    (hjx : HasLimit v (d.germX s) (j * d.profiles.n))
    (hjl : HasLimit v (d.coord s 2 - d.germX s) (j * d.profiles.n * t)) :
    (t + 1) ^ 2 * (2 * t + 1) = 0 := by
  have he := a.q.slope a.motion hv hk hjx hj hjl hy
  obtain ⟨T, hT⟩ := a.curve.residue hv hy
  have hp := hjl.add hjx
  rw [sub_add_cancel] at hp
  have hp' : HasLimit v (d.coord s 2) (j * (d.profiles.n : ℂ) * (t + 1)) := by
    rw [mul_add, mul_one]; exact hp
  have hl' := a.motion.fixed_chart (u := constants d s) hv hk hl hjx hp' hT
  have hh : constants d s 27 = constants d s 25 + (t + 1 - 1 / 2) + j * constants d s 26 := by
    change (d.profiles.b 0 2 : ℂ) =
      d.profiles.b 2 0 + (t + 1 - 1 / 2) + j * d.profiles.b 1 1
    unfold delta at he
    rw [Complex.ofReal_sub] at he
    linear_combination he
  have hn := n_speed hj a.constants_inverse hh (a.n_identity.fixed hl')
    (hl'.vanish fixedM_bound (m_germ a.reg a.mem a.part a.rows.1 a.curve))
  linear_combination hn

end QS.PressurePlace.Orbit
