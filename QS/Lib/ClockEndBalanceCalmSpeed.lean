module

public import QS.Lib.ClockEndBalanceCalmBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Read Q at any order before the next weight. There is no
resonance for the speed in this range. -/

public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Envelope Rates MomentField LaurentSeries IntermediateField TaylorField Slice.Lift

variable {u : Curve} {w : EndPlace u} {t a r : ℂ} {d : ℚ} {e : Ser}

theorem q_val : q.val (X u w) =
    2*c (Complex.I*u.n)*(c (w.index u.k:ℂ)-2)*X u w 19 +
    2*X u w 19*deviation u w + 6*c (Complex.I*u.n)*deviation u w +
    2*derivative ℂ (deviation u w) := by
  have hd : X u w 6 = derivative ℂ u.p := by rw [raw u w (by decide) rfl]; exact taylor_deriv _ _
  have hs : speed.val (X u w) = c (Complex.I*u.n) := by
    rw [speed,Form.val,Slice.Lift.J,Slice.Lift.n,Form.val,Form.val,j_val,n_val,map_mul]
  have hr : R.val (X u w) = c (w.index u.k:ℂ) := rfl
  have hz : Z.val (X u w) = deviation u w := rfl
  rw [derivative_eq]
  simp only [q,Form.sum,Form.prod,Form.val,hs,hr,hz,hd,Int.cast_neg,Int.cast_ofNat]
  ring

theorem first_eq : X u w 19 = u.cosMode 1 1/u.K := by rw [first u w (by decide) rfl]; rfl

theorem first_zero (ha : ¬u.present 1 1) : X u w 19 = 0 := by
  rw [first_eq,cosMode,(inactive_zero u.hr u.hs (by decide)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) ha).1,zero_div]

theorem unit {x : Ser} (hx : x ≠ 0) : AtValue w (x/x) 1 := by
  rw [div_self hx,AtValue,map_one,sub_self]
  exact Or.inl rfl

theorem zero {y : Ser} (h : w.small y) : AtValue w y 0 := by rw [AtValue,map_zero,sub_zero]; exact h

namespace Data

variable (h : Data w t)
include h

theorem q_read (he : e ≠ 0) (hf : e ∈ u.E) (hi : w.o e < -2*w.o u.k)
    (hp : AtValue w (deviation u w/e) r) (ha : AtValue w (X u w 19/e) a) :
    ((w.index u.k:ℂ)-2)*a + (3+(w.index e:ℂ))*r = 0 := by
  have hq := Full.ratio_zero he h.q_bound hi
  have hd := hp.ratio_D alg hf he
  have hh := ((((AtValue.fixed w (2*(Complex.I*u.n)*((w.index u.k:ℂ)-2))).mul ha).add
    (((AtValue.fixed w 2).mul ha).mul (Calm.zero h.small))).add
    ((AtValue.fixed w (6*(Complex.I*u.n))).mul hp)).add ((AtValue.fixed w 2).mul hd)
  rw [q_val] at hq
  simp only [map_ofNat,map_mul,map_sub] at hh
  have eq := hh.unique (by convert hq using 1; rw [map_mul c Complex.I]; ring)
  rw [EndPlace.rate] at eq
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn))
  linear_combination eq

theorem rate_bound (hd : d ≤ -2*w.o u.k) (ha : OrdGe w.o (X u w 19) d) :
    OrdGe w.o (deviation u w) d := by
  by_cases hn : deviation u w = 0
  · exact Or.inl hn
  refine Or.inr (le_of_not_gt fun hl => ?_)
  have hh := h.q_read hn alg (hl.trans_le hd) (unit hn) (Full.ratio_zero hn ha hl)
  have hi : w.index (deviation u w) = -3 := by
    have he : (w.index (deviation u w):ℂ) = -3 := by linear_combination hh
    exact_mod_cast he
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hi
  have hr := h.speed
  rw [EndPlace.index,div_le_iff_of_neg w.pole] at hr
  linarith [w.pole]

theorem sharp (ha : ¬u.present 1 1) : OrdGe w.o (deviation u w) (-2*w.o u.k) :=
  h.rate_bound le_rfl (Or.inl (first_zero ha))

theorem speed_bound (ha : ¬u.present 1 1) :
    OrdGe w.o (u.P - c (EndPlace.rate u (w.index u.k))) (-2*w.o u.k) := by
  convert w.law.ge_sub (h.sharp ha) h.tilt using 1
  rw [deviation,u.pn,EndPlace.rate,EndPlace.rate]
  push_cast
  simp only [map_mul,map_sub,map_one]
  ring

end Data

end QS.ClockCurve.Curve.Calm
