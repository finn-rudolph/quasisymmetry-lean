module

public import QS.Lib.ClockOrdinaryPoleEdge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The one term of M of weight five is k² x³ times a profile.
Its vanishing permits the weight four test with the entire row left
intact apart from this term. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

open Slice.Lift (asPacked embed)

def piProfile (u : Curve) :=
  -10*u.B*u.d.profiles.b 0 2 + 8*u.B*u.d.profiles.b 2 0 - u.B*u.d.profiles.pp - 4*u.C₂₁

namespace Code
open Form

def pi := sum [prod [num (-10),v 26,v 27],prod [num 8,v 26,v 25],
  prod [num (-1),v 26,v 37],times (num (-4)) (v 29)]

def piTop := prod [num 9,cube X,v 3,pi]
def piRaw := prod [num 9,sq (v 0),cube (v 4),v 3,pi]
def lowM := addP jet_M_0 (negP piRaw.code)

theorem pi_ok : (test true 3 2).check jet_M_0 piTop = true := by decide +kernel

theorem pi_mem (u : Curve) :
    pi.val (jetVars u.d u.s) = c (piProfile u) := by
  have hc (i : ℕ) (hi : 25 ≤ i) (hj : i < 39) :
      jetVars u.d u.s i = c (PressureRowModel.vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  simp only [pi,Form.sum,Form.prod,Form.val,hc 26 (by decide) (by decide),
    hc 25 le_rfl (by decide),hc 27 (by decide) (by decide),hc 37 (by decide) (by decide),
    hc 29 (by decide) (by decide),PressureRowModel.vars,piProfile,Curve.B,Curve.C₂₁,
    map_sub,map_mul,map_add,map_neg,map_ofNat]
  push_cast
  ring

theorem low_eq (u : Curve) (hp : piProfile u = 0) : eval (jetVars u.d u.s) lowM = 0 := by
  rw [lowM,eval_addP,eval_negP,u.four_rows.1.m,Form.eval_code _ piRaw (by decide +kernel)]
  simp only [piRaw,Form.prod,Form.val,pi_mem,hp,map_zero,mul_zero,neg_zero,add_zero]

end Code

variable {u : Curve} {v : Place} {r y : ℂ}

def LinearTilt (u : Curve) (v : Place) (r y : ℂ) := Middle u v (slope u v) r y

namespace LinearTilt

variable (h : LinearTilt u v r y)
include h

theorem positive : 0 < slope u v := (Chart.toOrdinaryPole h).positive

theorem pi : piProfile u = 0 := by
  obtain ⟨Z,hz,_,he⟩ := Chart.checked h (fun _ => rfl) Code.pi_ok u.four_rows.1.m
  let z := (mid (slope u v) (slope u v) r y).env u Z
  have hv : Code.pi.val z = piProfile u := by
    simp only [Code.pi,Form.sum,Form.prod,Form.val]
    change ((-10:ℤ):ℂ) * (Z 26 * Z 27) + ((8:ℤ)*(Z 26*Z 25) +
      ((-1:ℤ)*(Z 26*Z 37) + (-4:ℤ)*Z 29)) = _
    rw [hz 26 (by decide),hz 27 (by decide),hz 25 le_rfl,hz 37 (by decide),hz 29 (by decide)]
    simp only [PressureRowModel.vars,piProfile,Curve.B,Curve.C₂₁]
    push_cast
    ring
  change Code.piTop.val z = 0 at he
  simp only [Code.piTop,Form.prod,Form.val,Form.cube,Form.sq,hv] at he
  have hb : (slope u v:ℂ) ≠ 0 := by exact_mod_cast h.positive.ne'
  change ((9:ℤ):ℂ) * ((slope u v:ℂ)*(slope u v:ℂ)*(slope u v:ℂ)*(u.n⁻¹*piProfile u)) = 0 at he
  simpa [mul_eq_zero, hb,u.nn] using he

theorem relation :
    (slope u v:ℂ)*r = r := by
  rcases Middle.dichotomy h with he|he <;> simp [he]

theorem q :
    (slope u v:ℂ)*u.d₀ = 4*slope u v + 4 + 4*((slope u v:ℂ)+4)*y^2 + 80*r^2 := by
  have he := Chart.Q_eq h
  simp only [mid,Values.Q] at he
  have hb : (slope u v:ℂ) ≠ 0 := by exact_mod_cast h.positive.ne'
  rcases Middle.dichotomy h with hr | hr
  · rw [hr] at he ⊢
    apply mul_left_cancel₀ hb
    linear_combination he
  rw [hr,Rat.cast_one] at he ⊢
  linear_combination he

theorem cRow : y*(6*(slope u v:ℂ)^2+14*slope u v+9 -
    (6*(slope u v:ℂ)^2+10*slope u v)*y^2 - 64*r^2) = 0 := by
  have he := Chart.C_eq h
  have hq := h.q
  simp only [mid,Values.C] at he
  rcases Middle.dichotomy h with hr | hr
  · rw [hr] at he hq ⊢
    linear_combination he/6 - 3*y*(slope u v:ℂ)*hq
  rw [hr,Rat.cast_one] at he hq ⊢
  linear_combination he/6 - 3*y*hq

end LinearTilt
end

end QS.ClockCurve.Curve.OrdinaryPole
