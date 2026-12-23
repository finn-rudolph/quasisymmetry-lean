module

public import QS.Proofs.ParticularPlaceBound
public import QS.Lib.ParticularPlaceHalf
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace.Orbit

open Pole Face Rows
open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

theorem half_shift (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (h : BoundedInfinity v d.profiles (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3))
    (hh : Half (delta d.profiles) (Ccoef d.profiles)) :
    Hcoef d.profiles = (2 * Wcoef d.profiles + dCoef d.profiles - 1) / 4 := by
  have he := hh.1
  obtain ⟨_, hl, hy, hb, j, hj, hx, h'⟩ := h
  rcases h' with ⟨hd, _⟩ | ⟨_, hp⟩
  · unfold delta at he
    rw [hd] at he
    norm_num at he
  have hf := hp.add hx
  rw [sub_add_cancel] at hf
  have hp' : HasLimit v (d.coord s 2) (j * (d.profiles.n : ℂ) * (1 / 2)) := by
    rw [show j * (d.profiles.n : ℂ) * (1 / 2) =
      -j * d.profiles.n / 2 + j * d.profiles.n by ring]
    exact hf
  have hs := (a.shifts_aux hv hk hl hy hb hj hx hp' (by rw [he]; ring)).1
  have hz : shiftCoef (constants d s) j = 1 / 12 := by rw [hs]; ring
  obtain ⟨T, hT⟩ := a.curve.residue hv hy
  have l := a.motion.fixed_chart (u := constants d s) hv hk hl hx hp' hT
  have hB : constants d s 26 = 0 := by
    change (d.profiles.b 1 1 : ℂ) = 0
    rw [hb, Complex.ofReal_zero]
  unfold delta at he
  rw [Complex.ofReal_sub] at he
  exact half_value a.constants_inverse hj hB he hz (l.vanish fixedC_bound a.c)

end QS.PressurePlace.Orbit
