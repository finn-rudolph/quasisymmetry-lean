module

public import QS.Proofs.ParticularPlaceFast
public import QS.Lib.ParticularPlaceLinearApply
public import QS.Lib.ParticularPlaceLinearProfile
public import QS.Lib.ParticularPlaceSublineApply
import QS.Proofs.PlaceTiltLiftBounded
import QS.Proofs.PlaceTiltLiftBothInput
import QS.Proofs.PlaceTiltLiftBothConflict
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local obligations at poles of k. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

open Pole

/-- The exceptional simultaneous linear pole. -/
theorem tilt_both (hv : IsPlace v) (hk : 1 < v (d.coord s 0)) {A Z : ℂ}
    (hx : HasLimit v ((d.coord s 0)⁻¹ * d.germX s) A)
    (hy : HasLimit v ((d.coord s 0)⁻¹ * d.coord s 3) Z)
    (hg : 4 * A ^ 2 + Z ^ 2 = 29 / 16) (ha : A ^ 2 = -3711 / 57904) : False := by
  obtain ⟨_,g,hr,l⟩ := LiftJet.Line.Both.input a hv hk hx hy hg ha
  exact LiftJet.Line.Both.impossible g hr l

/-- First corrections at a pole with linear tilt and bounded spin.
The pair of constants t,u in I is common at fixed square y. -/
theorem linear_coeff (y : ℂ) (hy : y = -1 / 9 ∨ y = 5 / 583) :
    ∃ t u, All (d.coord s 0) fun v => ∀ A : ℂ, A ^ 2 = y →
      HasLimit v (d.germX s / d.coord s 0) A →
      HasLimit v ((d.coord s 2 - d.germX s) / d.coord s 0) A → v (d.coord s 3) ≤ 1 →
      d.profiles.b 1 1 = 0 ∧ Tilt.Lift v y t u
        (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) := by
  let e := Lift.coefficients d s
  let t := LiftJet.Line.Bounded.spin e y
  refine ⟨t,LiftJet.Line.Bounded.diff e y t,?_⟩
  intro v hv hk A ha hx hl hY
  subst y
  have hA : A ≠ 0 := by rintro rfl; norm_num at hy
  have hs := limit_zero.mpr (small_of_reg_div_pole hY hk)
  rw [div_eq_inv_mul] at hx hl hs
  obtain ⟨hb,he⟩ := LiftJet.Line.Bounded.at_pole
    (LiftJet.Line.base_of_orbit a hv hk hA hx hl hs) hy
  exact ⟨Complex.ofReal_eq_zero.mp hb,he⟩

theorem tilt_profile (hv : IsPlace v) (hk : 1 < v (d.coord s 0)) {A : ℂ}
    (ha : A ^ 2 = -1 / 9 ∨ A ^ 2 = 5 / 583)
    (hd : dCoef d.profiles = 8 + 80 * A ^ 2)
    (hx : HasLimit v (d.germX s / d.coord s 0) A)
    (hl : HasLimit v ((d.coord s 2 - d.germX s) / d.coord s 0) A)
    (hy : v (d.coord s 3) ≤ 1) :
    TiltProfile (delta d.profiles) (dCoef d.profiles) (Hcoef d.profiles)
      (Ccoef d.profiles) (A ^ 2) := by
  obtain ⟨_, _, he⟩ := a.linear_coeff _ ha
  have hb := (he v hv hk A rfl hx hl hy).1
  have hp := hl.add hx
  rw [← add_div, sub_add_cancel, ← two_mul, div_eq_inv_mul] at hp
  rw [div_eq_inv_mul] at hx hl
  have hY := limit_zero.mpr (small_of_reg_div_pole hy hk)
  rw [div_eq_inv_mul] at hY
  have hz := line_chart hv hk hx hp hY (h := a.curve) (by rwa [a.motion.log_k])
    (Rows.constants d s)
  have na : A ≠ 0 := by rintro rfl; norm_num at ha
  have hB : Rows.constants d s 26 = 0 := by
    change (d.profiles.b 1 1 : ℂ) = 0
    rw [hb, Complex.ofReal_zero]
  have hm := Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve
  unfold delta
  rw [Complex.ofReal_sub]
  exact Face.line_profile na a.constants_inverse hB ha hd (line_lower hz na a.constants_inverse hm)

theorem linear_pole (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (L : High a.curve v (d.germX s) (d.coord s 2) (d.coord s 2 - d.germX s)⁻¹ 1) :
    ∃ y, Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y := by
  have hq := (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1
  have hm := Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve
  have hy := L.spin_bound a.motion a.q a.c a.nonzero (ord_ne_of_pole hk)
  obtain ⟨A, Z, hA, hZ, h⟩ := L.line_list hk hy hq a.c hm a.constants_inverse a.n_projection
  rcases h with ⟨_, hY, ha⟩ | ⟨hg, ha⟩
  · obtain ⟨g, hg, he⟩ := L.relation a.motion a.q a.c a.nonzero hk (by decide)
    obtain ⟨B, hb, hx, hl⟩ := L.linear hk hY rfl hg
    rw [← div_eq_inv_mul] at hA
    have hE := hA.unique hx hv
    subst B
    have hd : dCoef d.profiles = 8 + 80 * A ^ 2 := by
      rw [Rat.cast_one] at he
      linear_combination he - 80 * hb
    exact ⟨A ^ 2, a.tilt_profile hv hk ha hd hx hl hY, hY, A, rfl, hx, hl⟩
  exact (a.tilt_both hv hk hA hZ hg ha).elim

theorem tilt_pole (hv : IsPlace v) (hk : 1 < v (d.coord s 0)) (hx : 1 < v (d.germX s)) :
    ∃ y, Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y := by
  let b := ord v (d.germX s) / ord v (d.coord s 0)
  have hb : 0 < b := div_pos_of_neg_of_neg ((ord_neg (pole_ne hx)).mpr hx)
    ((ord_neg (pole_ne hk)).mpr hk)
  have hh := (reg_pow ((limit_inv_pole hk).reg hv) 2).trans_lt hx
  have hq := (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1
  have hm := Rows.m_germ a.reg a.mem a.part a.rows.1 a.curve
  have L := high_limit a.motion (u := Rows.constants d s) rfl a.q hq a.c a.nonzero hv
    (.inr hk) hx hh (.inr hb) rfl
  have hs := L.exact_linear a.motion a.q hq a.c hm a.constants_inverse a.n_identity a.nonzero hk hb
  rw [hs] at L
  exact a.linear_pole hv hk L

theorem local_list :
    All (d.coord s 0) fun v => Cases d.profiles v
      (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) := by
  intro v hv hk
  rcases le_or_gt (v (d.germX s)) 1 with hx | hx
  · rcases le_or_gt (v (d.coord s 2 - d.germX s)) 1 with hl | hl
    · rcases le_or_gt (v (d.coord s 3)) 1 with hy | hy
      · have hh := a.q.bounded_of_equation a.motion hv hk hx hl hy (a.speed_test hv hk hx hl hy)
        exact .inl ⟨hh, a.bounded_shift hv hk hh⟩
      exact .inr (.inr (.inr (a.spin_pole hv hk hx hl hy)))
    exact .inr (.inl (a.speed_pole hv hk hx hl))
  exact .inr (.inr (.inl (a.tilt_pole hv hk hx)))

end QS.PressurePlace.Orbit
