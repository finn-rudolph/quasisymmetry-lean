module

public import QS.Lib.ClockEndBalanceCalmSpin
public import QS.Lib.ClockEndBalanceCalmFirst
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Complete the bounded-spin estimate through order 1/K.
The indicial polynomial in C has no negative root for any
speed between one half and one. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Rates MomentField LaurentSeries IntermediateField TaylorField

variable {u : Curve} {w : EndPlace u} {t : ℂ}

structure Precision (w : EndPlace u) (t : ℂ) : Prop where
  tilt : OrdGe w.o (u.x+c (Complex.I*u.n)) (-2*w.o u.k)
  speed : OrdGe w.o (u.P - c (EndPlace.rate u (w.index u.k))) (-2*w.o u.k)
  spin : OrdGe w.o (u.Y-c t) (-2*w.o u.k)
  second : OrdGe w.o (derivative ℂ (u.cosMode 2 2/u.K)) (-2*w.o u.k)

theorem indicial {r l : ℚ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hl : l < 0) :
    -l^2 + (2*r-1)*l + (8*r^2-12*r+4) ≠ 0 := by
  apply ne_of_lt
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*r-1 by linarith) hl.le,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*r-1 by linarith) (sub_nonpos.mpr hr'),
    sq_pos_of_neg hl]

namespace Data

variable (h : Data w t)
include h

theorem spin_bound (ha : ¬u.present 1 1) (hr : 1/2 ≤ w.index u.k) :
    OrdGe w.o (u.Y-c t) (-2*w.o u.k) := by
  let e := u.Y-c t
  by_cases he : e = 0
  · exact Or.inl he
  refine Or.inr (le_of_not_gt fun hh => ?_)
  have hf : e ∈ u.E := sub_mem u.state.2.2.2.2.2 (C_mem _ _)
  have hl : w.index e < 0 :=
    div_neg_of_pos_of_neg ((show w.small e from h.spin).resolve_left he) w.pole
  have h₁ := (unit (w := w) he).ratio_D hf hf he
  have h₂ := h₁.ratio_D (u.E_closed _ hf) hf he
  have h₃ := h₂.ratio_D (u.E_closed _ (u.E_closed _ hf)) hf he
  have hd : derivative ℂ e = derivative ℂ u.Y := by rw [show e = u.Y-c t from rfl,map_sub,derivative_C,sub_zero]
  have hv := (h₃.sub ((AtValue.fixed w (shift w)).mul h₂)).add
    ((AtValue.fixed w (mass w)).mul h₁)
  rw [hd] at hv
  have hz := Full.ratio_zero he (h.spin_equation ha) hh
  rw [add_div,sub_div,mul_div_assoc,mul_div_assoc] at hz
  have hm := hv.unique hz
  let l := w.index e
  let r := w.index u.k
  have hn : EndPlace.rate u l ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn) (Rat.cast_ne_zero.mpr hl.ne)
  have hq : ((-l^2+(2*r-1)*l+(8*r^2-12*r+4):ℚ):ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (indicial hr h.speed hl)
  apply mul_ne_zero hn (mul_ne_zero (pow_ne_zero 2 u.nn) hq)
  unfold l r
  unfold shift mass EndPlace.rate at hm
  unfold EndPlace.rate
  push_cast
  linear_combination hm - Complex.I*u.n^3*(w.index e:ℂ)^2*
    ((w.index e:ℂ)-(2*w.index u.k-1))*Complex.I_sq

theorem precision (ha : ¬u.present 1 1) (hr : 1/2 ≤ w.index u.k) :
    Precision w t := by
  have hb := h.second_bound ha
  rw [second_eq] at hb
  exact ⟨h.tilt,h.speed_bound ha,h.spin_bound ha hr,hb⟩

end Data

end QS.ClockCurve.Curve.Calm
