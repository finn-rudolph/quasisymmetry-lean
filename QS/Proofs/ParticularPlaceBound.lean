module

public import QS.Proofs.ParticularPlaceLocal
public import QS.Lib.ParticularPlaceTypes
public import QS.Lib.ParticularPlaceBoundValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open Pole Face Rows

theorem shift_real {d : PressureData} {s : ℝ} {J : ℂ} {u : ℝ}
    (hj : J ^ 2 = -1) (hs : shiftCoef (constants d s) J = (u : ℂ)) :
    Ccoef d.profiles = u := by
  have he : (u : ℂ) = ((d.profiles.b 3 0 - d.profiles.b 1 2 : ℝ) : ℂ) +
      J * ((d.profiles.b 2 1 - d.profiles.b 0 3 : ℝ) : ℂ) := by
    push_cast
    exact hs.symm
  have ht := (real_sign hj he).2
  rw [ht, Complex.ofReal_sub]
  rfl

namespace Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

theorem shifts_aux (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (hl : v (d.coord s 2 - d.germX s) ≤ 1) (hy : v (d.coord s 3) ≤ 1)
    (hb : d.profiles.b 1 1 = 0) {J V : ℂ} (hj : J ^ 2 = -1)
    (hx : HasLimit v (d.germX s) (J * d.profiles.n))
    (hp : HasLimit v (d.coord s 2) (J * d.profiles.n * V))
    (he : (delta d.profiles : ℂ) = V - 1 / 2) :
    shiftCoef (constants d s) J = V ^ 2 - 2 * V / 3 + 1 / 6 ∧
      (V = 0 → Hcoef d.profiles = -dCoef d.profiles / 2) := by
  obtain ⟨T, hT⟩ := a.curve.residue hv hy
  have l := a.motion.fixed_chart (u := constants d s) hv hk hl hx hp hT
  have hB : constants d s 26 = 0 := by
    change (d.profiles.b 1 1 : ℂ) = 0
    rw [hb, Complex.ofReal_zero]
  unfold delta at he
  rw [Complex.ofReal_sub] at he
  exact bound_values a.constants_inverse hj hB he (l.vanish fixedC_bound a.c)
    (l.vanish fixedM_bound (m_germ a.reg a.mem a.part a.rows.1 a.curve))

/-- The bounded shifts at infinity. -/
theorem bounded_shift (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (h : BoundedInfinity v d.profiles (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3)) :
    Full (delta d.profiles) (dCoef d.profiles) (Hcoef d.profiles) (Ccoef d.profiles) ∨
      Half (delta d.profiles) (Ccoef d.profiles) := by
  obtain ⟨_, hl, hy, hb, j, hj, hx, hh⟩ := h
  rcases hh with ⟨he, hp, _⟩ | ⟨he, hp⟩
  · have hd : (delta d.profiles : ℂ) = -1 / 2 := by
      unfold delta; rw [he]; push_cast; ring
    have hf := hp.add hx
    rw [sub_add_cancel] at hf
    obtain ⟨hs, hH⟩ := a.shifts_aux (V := 0) hv hk hl hy hb hj hx (by
      rw [show j * (d.profiles.n : ℂ) * 0 = -j * d.profiles.n + j * d.profiles.n by ring]
      exact hf) (by rw [hd]; ring)
    left
    refine ⟨hd, hH rfl, ?_⟩
    have hc := shift_real (d := d) (s := s) (u := 1 / 6) hj (by rw [hs]; push_cast; ring)
    simpa using hc
  · have hd : (delta d.profiles : ℂ) = 0 := by unfold delta; rw [he, Complex.ofReal_zero]
    have hf := hp.add hx
    rw [sub_add_cancel] at hf
    have hs := (a.shifts_aux (V := 1 / 2) hv hk hl hy hb hj hx (by
      rw [show j * (d.profiles.n : ℂ) * (1 / 2) =
        -j * d.profiles.n / 2 + j * d.profiles.n by ring]
      exact hf) (by rw [hd]; ring)).1
    right
    refine ⟨hd, ?_⟩
    have hc := shift_real (d := d) (s := s) (u := 1 / 12) hj (by rw [hs]; push_cast; ring)
    simpa using hc

end Orbit

end QS.PressurePlace
