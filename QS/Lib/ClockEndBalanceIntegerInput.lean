module

public import QS.Lib.ClockEndBalanceCalmPrecision
public import QS.Lib.ClockEndBalanceIndicialPrecision
public import QS.Lib.ClockEndBalanceIntegerLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Supply the two projections for the integer jets. The bounded-spin projection uses the axial
coefficients through h², as their raw contributions carry at least one more h. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock IntermediateField LaurentSeries TaylorField MomentField

variable {u : Curve} {w : EndPlace u} {t : ℂ} {x : Ser}

theorem Calm.Precision.ready (h : Calm.Precision w t) (J : IntegerJet w 2 2) : J.Ready u.Y := by
  have ht : OrdGe w.o (u.x-c (-(Complex.I*u.n))) (-2*w.o u.k) := by
    rw [map_neg,sub_neg_eq_add]; exact h.tilt
  refine ⟨J.order_two u.state.2.2.2.1 ht,
    J.order_two (div_mem (u.E_closed _ u.state.1) u.state.1) h.speed,
    J.order_two u.state.2.2.2.2.2 h.spin,?_,rfl⟩
  rw [IntegerJet.H,div_eq_inv_mul]
  rfl

theorem Calm.Precision.wave (h : Calm.Precision w t) (J : IntegerJet w 2 2) {a : ℂ}
    (ha : AtValue w (u.cosMode 2 2/u.K) a) : J.Good (u.cosMode 2 2/u.K) := by
  have hm := Calm.second_mem (w := w)
  rw [Calm.second_eq] at hm
  apply J.order_two (a := a) hm
  by_cases he : u.cosMode 2 2/u.K-c a = 0
  · exact Or.inl he
  have ht := w.log_near (sub_mem hm (C_mem _ a)) he
  have hi : w.index (u.cosMode 2 2/u.K-c a) < 0 := div_neg_of_pos_of_neg
    (ha.resolve_left he) w.pole
  have hn : EndPlace.rate u (w.index (u.cosMode 2 2/u.K-c a)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn) (Rat.cast_ne_zero.mpr hi.ne)
  rw [map_sub,derivative_C,sub_zero] at ht
  obtain ⟨hd,ho⟩ := Place.small.unit ht hn
  have hd' := (div_ne_zero_iff.mp hd).1
  rw [w.law.div hd' he] at ho
  exact Or.inr (by rw [← sub_eq_zero.mp ho]; exact h.second.resolve_left hd')

namespace Rates.Indicial

theorem Approx.good (h : Approx w 1 x t) (J : IntegerJet w 1 3) : J.Good x := by
  obtain ⟨a,ha⟩ := h
  have hh : J.H = u.k⁻¹ := by rw [IntegerJet.H,pow_one]
  have hd : J.cut = depth w 1 := by
    norm_num [IntegerJet.cut,IntegerJet.ord,depth]
  refine ⟨t,a,x-(c t+c a*u.k⁻¹),by rw [hd]; exact ha,?_⟩
  rw [hh,add_sub_cancel]

theorem Precision.ready (h : Precision w 1 t) (J : IntegerJet w 1 3) :
    J.Ready (u.Y/u.k) := by
  refine ⟨h.tilt.good J,h.speed.good J,h.spin.good J,?_,?_⟩
  · rw [IntegerJet.H,K,pow_one]; ring
  rw [IntegerJet.H,pow_one,K,← inv_pow,← pow_mul]

end Rates.Indicial

end QS.ClockCurve.Curve
