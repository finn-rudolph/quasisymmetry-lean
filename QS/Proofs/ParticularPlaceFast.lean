module

public import QS.Proofs.ParticularPlaceSpin
public import QS.Lib.ParticularPlaceFastShift
import QS.Proofs.PlaceSpinLiftFastFinish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The fast entry of H and its local lift in I. -/

public section

namespace QS.PressurePlace.Orbit

open scoped WithZero

variable {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
  {v : Valuation (d.germField s) ℤᵐ⁰}

include a

open Pole

/-- Expansion at a fast pole up to the third coefficient. The two nonreal profile
equations are stated before imposing reality. -/
theorem fast_coeff (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (hx : v (d.germX s) ≤ 1) (hy : v (d.coord s 3) ≤ 1)
    {y : ℂ} (hl : HasLimit v ((d.coord s 2 - d.germX s) / d.coord s 0) y)
    (hy' : y ^ 2 = -1 / 4) :
    let P := d.profiles
    let D := dCoef P
    ∃ A : ℂ, HasLimit v (d.germX s) A ∧ 2 * A ^ 2 = -(P.n : ℂ) ^ 2 ∧
      v (d.coord s 0 * ((d.coord s 2 - d.germX s) - algebraMap ℂ (d.germField s) y *
        d.coord s 0)) ≤ 1 ∧
      v ((d.coord s 0) ^ 2 * (d.coord s 3 -
        algebraMap ℂ (d.germField s) (Fast.spinConst P))) ≤ 1 ∧
      (delta P : ℂ) = (D - 7) / 12 + A / P.n * P.b 1 1 ∧
      Ccoef P = -Hcoef P / 5 - D ^ 2 / 120 - D / 10 + 13 / 40 +
        A / P.n * (7 * ((P.b 0 3 : ℂ) - P.b 2 1) / 5) := by
  let l := LiftJet.inputs a hv hk
  have hL := hl
  rw [div_eq_inv_mul] at hL
  obtain ⟨A,V,t,l₁⟩ := LiftJet.I.levelOne l hy' hx hy hL
  obtain ⟨rfl,ha⟩ := LiftJet.I.one l₁ hx hy
  obtain ⟨X,P,U',l₂⟩ := LiftJet.I.levelTwo l₁
  obtain ⟨rfl,hs,rfl,he⟩ := LiftJet.I.two l₂ hx hy
  obtain ⟨Z,V',T,l₃⟩ := LiftJet.I.levelThree l₂
  have hA : 2*(A/(d.profiles.n : ℂ))^2 = -1 := by
    change 2*(A/Rows.constants d s 2)^2 = -1
    rw [div_pow, ← mul_div_assoc,hs,neg_div,div_self (pow_ne_zero 2 l.motion.nn)]
  have he' : (delta d.profiles : ℂ) = (dCoef d.profiles-7)/12 + A/d.profiles.n*d.profiles.b 1 1 := by
    unfold delta; rw [Complex.ofReal_sub]; exact he
  obtain ⟨ht,hc⟩ := LiftJet.I.common a.motion.nn hA he' l₃
  obtain ⟨hp,hy''⟩ := LiftJet.I.errors l₂ l₃
  rw [ht] at hy''
  exact ⟨A,ha,hs,hp,hy'',he',hc⟩

theorem speed_pole (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (hx : v (d.germX s) ≤ 1) (hl : 1 < v (d.coord s 2 - d.germX s)) :
    Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) := by
  obtain ⟨hY, y, hy, hy'⟩ := fast_at_infinity a.motion a.q a.nonzero
    (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1 a.c a.constants_inverse hv hk hx hl
  obtain ⟨A, _, hA, _, _, he, hc⟩ := a.fast_coeff hv hk hx hY hy hy'
  refine ⟨Fast.profile ?_ he hc, hx, hY, y, hy, hy'⟩
  rw [div_pow, ← mul_div_assoc, hA, neg_div, div_self (pow_ne_zero 2 a.motion.nn)]

theorem fast_lift (hf : All (d.coord s 0) fun v =>
    Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3)) :
    ∃ t, All (d.coord s 0) fun v => Fast.Lift v d.profiles.n t
      (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) := by
  refine ⟨Fast.spinConst d.profiles, fun v hv hk => ?_⟩
  obtain ⟨_, hx, ht, y, hy, hy'⟩ := hf v hv hk
  obtain ⟨A, ha, hA, hs, hT, _⟩ := a.fast_coeff hv hk hx ht hy hy'
  exact ⟨hT, y, A, hy', hA, ha, hs⟩

end QS.PressurePlace.Orbit
