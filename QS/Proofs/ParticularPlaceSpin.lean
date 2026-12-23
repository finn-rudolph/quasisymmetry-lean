module

public import QS.Proofs.ParticularPlaceBound
public import QS.Lib.ParticularPlaceSpinReal
import QS.Proofs.ClockDiskInput
import QS.Proofs.PlaceSpinLiftSpinApply
import QS.Proofs.PlaceSpinLiftSeven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Spin poles with bounded speed. Project the first correction at a spin pole
and lower C₄₂ before extracting the exceptional obstruction. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

open Pole Rows Face

/-- The first-order spin expansion and the third-order exclusion of the exceptional ratio −7/16.
No reality conclusion about the spin or the cubic shift is required of this step. -/
theorem spin_fine (hv : IsPlace v) (hk : 1 < v (d.coord s 0)) {j r t : ℂ}
    (hj : j ^ 2 = -1) (hx : HasLimit v (d.germX s) (j * d.profiles.n))
    (hl : HasLimit v (d.coord s 2 - d.germX s) (j * (d.profiles.n : ℂ) * r))
    (ht : HasLimit v (d.coord s 3 / d.coord s 0) t) (ht0 : t ≠ 0)
    (he : (delta d.profiles : ℂ) =
      1 / 2 + r + j * d.profiles.b 1 1 + (1 + 4 * r) * t ^ 2)
    (hs : r = -1 ∨ r = -2 / 3 ∧ t ^ 2 = -1 ∨ r = -7 / 16 ∧ t ^ 2 = 1 / 32) :
    Hcoef d.profiles = 0 ∧
      (r = -1 ∧ (dCoef d.profiles - 3 * j * d.profiles.b 1 1 + 9 * t ^ 2) *
        (2 * t ^ 2 - 1) + t ^ 2 = 0 ∨ r = -2 / 3 ∧ t ^ 2 = -1) := by
  refine LiftJet.Spin.finish a hv hk hj hx hl ht ht0 he hs (LiftJet.Spin.no_seven a ?_)
  intro l hl'
  rw [Quartic.c42_identity a.reg (PressureRowModel.ratesOn_of_riccatiOn a.reg a.rows.1.1) hl',
    (a.rows.2 l hl').1,mul_zero]

theorem spin_pole (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (hx : v (d.germX s) ≤ 1) (hl : v (d.coord s 2 - d.germX s) ≤ 1)
    (hy : 1 < v (d.coord s 3)) :
    ∃ r g, Sp d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) r g := by
  have hm := m_germ a.reg a.mem a.part a.rows.1 a.curve
  obtain ⟨j, r, t, hj, hx', hl', ht, ht0, he, hs⟩ := a.motion.spin_L
    (raw_germ a.reg a.mem a.part a.rows.1 a.curve).1 a.c hm a.n_identity a.constants_inverse hv hk hx hl hy
  have he' : (delta d.profiles : ℂ) =
      1 / 2 + r + j * d.profiles.b 1 1 + (1 + 4 * r) * t ^ 2 := by
    unfold delta; rw [Complex.ofReal_sub]; exact he
  obtain ⟨hh, hf⟩ := a.spin_fine hv hk hj hx' hl' ht ht0 he' hs
  refine ⟨r, t ^ 2, ⟨hh, pow_ne_zero 2 ht0, ?_⟩, j, t, hj, hx', hl', ht, rfl⟩
  have hM := (a.motion.spinning_chart (u := constants d s) hv hk hx' hl' ht).vanish spinM_bound hm
  have hr (hb : d.profiles.b 1 1 = 0) := spin_shift a.constants_inverse hj
    (E := (delta d.profiles : ℂ)) (by
      unfold delta; rw [Complex.ofReal_sub]
      change _ = constants d s 25 + (constants d s 27 - constants d s 25)
      rw [add_sub_cancel]) (by
        change (d.profiles.b 1 1 : ℂ) = 0; rw [hb, Complex.ofReal_zero]) hM
  rcases hf with ⟨rfl, hd⟩ | ⟨rfl, hg⟩
  · left
    let D := 2 - 4 * d.profiles.b 2 0 + 2 * d.profiles.b 0 2 - d.profiles.pp
    have hD : dCoef d.profiles = D := by unfold dCoef D; push_cast; rfl
    rw [hD] at hd
    obtain ⟨hb, w, hw⟩ := spin_real hj he' hd
    rw [hb, Complex.ofReal_zero] at he' hd
    have hE : (delta d.profiles : ℂ) = -1 / 2 - 3 * t ^ 2 := by linear_combination he'
    refine ⟨rfl, hE, ?_, by rw [hD]; linear_combination hd⟩
    have hc := (hr hb).1 rfl hE
    rw [hw] at hc ⊢
    have hc' := shift_real (d := d) (s := s) (u := (58 * w ^ 2 + 8 * w + 1) / 6)
      hj (by push_cast; exact hc)
    simpa using hc'
  right
  rw [hg] at he'
  have hb := real_sign (a := delta d.profiles) (b := d.profiles.b 1 1) (c := 3 / 2) hj
    (by push_cast; linear_combination he')
  have hE : (delta d.profiles : ℂ) = 3 / 2 := by rw [hb.2]; push_cast; rfl
  refine ⟨rfl, hE, ?_, hg⟩
  have hc := shift_real (d := d) (s := s) (u := 7 / 2) hj
    (by rw [(hr hb.1).2 rfl hg hE]; push_cast; rfl)
  simpa using hc

end QS.PressurePlace.Orbit
