module

public import QS.Lib.ClockEndBalanceCalmSpeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The normalized second harmonic is constant to order 1/K
even when it matches at unit speed. -/

public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Rates MomentField LaurentSeries IntermediateField TaylorField

variable {u : Curve} {w : EndPlace u} {t : ℂ}

theorem second_eq : X u w 21 = u.cosMode 2 2/u.K := by rw [first u w (by decide) rfl]; rfl

theorem second_mem : X u w 21 ∈ u.E := by
  rw [second_eq]
  exact div_mem (u.modes (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).1 (pow_mem u.state.1 2)

theorem second_D : derivative ℂ (X u w 21) =
    c (-2*u.n)*Full.wave u 2 + c (-2)*(u.P-c (Complex.I*u.n)) * X u w 21 := by
  have he : derivative ℂ (u.cosMode 2 2) = -c (2*u.n)*u.sinMode 2 2 := by
    have ht := (oscillator_D u.hr u.hs (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).1
    rw [Nat.cast_ofNat] at ht
    exact ht
  rw [second_eq,div_eq_mul_inv,derivative_mul,he,derivative_inv u.nK,Full.wave,P,K,derivative_pow]
  have hk := u.nk
  simp only [map_mul,map_neg,map_ofNat,Nat.cast_ofNat]
  field_simp
  ring

namespace Data

variable (h : Data w t)
include h

theorem second_bound (ha : ¬u.present 1 1) :
    OrdGe w.o (derivative ℂ (X u w 21)) (-2*w.o u.k) := by
  rcases h.speed.eq_or_lt with hr|hr
  swap
  · rw [second_eq,cosMode,(inactive_zero u.hr u.hs (by decide)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) (h.second_gone hr)).1,
      zero_div,map_zero]
    exact Or.inl rfl
  have he := h.speed_bound ha
  rw [EndPlace.rate,hr,Rat.cast_one,mul_one] at he
  have hw := h.common (d := -w.o u.k) le_rfl 42 (by decide)
  rw [show cost 42 = 2 from rfl,Int.cast_ofNat,mul_neg,← neg_mul] at hw
  have h₁ := w.law.ge_mul (w.mem.mp (w.const (-2*u.n))) hw
  have h₂ := w.law.ge_mul (w.law.ge_mul (w.mem.mp (w.const (-2))) he)
    (w.mem.mp (h.inputs.reg 21 (by decide)))
  rw [zero_add] at h₁
  rw [zero_add,add_zero] at h₂
  rw [second_D]
  exact w.law.ge_add h₁ h₂

theorem c_bound (ha : ¬u.present 1 1) :
    OrdGe w.o (Calm.spin.val (X u w)) (-2*w.o u.k) := by
  have hp := h.sharp ha
  rw [neg_mul,← mul_neg]
  apply h.inputs.checked (neg_nonneg.mpr h.sign.hk.le) le_rfl _ (rules_ok u w h.sig)
    leadingC u.four_rows.1.c
  intro i hi
  unfold last
  split
  · rename_i hs
    rw [Int.cast_ofNat,mul_neg,← neg_mul]
    rcases hs with he|rfl|rfl
    · exact jets hp he.1 he.2
    · exact hp
    exact Or.inl (first_zero ha)
  exact h.common le_rfl i hi

end Data

end QS.ClockCurve.Curve.Calm
