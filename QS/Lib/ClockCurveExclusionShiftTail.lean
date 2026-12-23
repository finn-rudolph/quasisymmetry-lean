module

public import QS.Lib.ClockCurveExclusionShiftEquation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The remaining two terms force incompatible orders. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure ActiveClock MomentField LaurentSeries Tilt TaylorField

variable {u : Curve} (w : EndPlace u) {j : ℂ} {t : ℚ}

theorem shift_D (h : Higher w.o (u.cosMode 1 1 - 2*u.shift j^3) (3*t)) :
    Higher w.o (c u.n * u.sinMode 1 1 + 6*u.shift j^2*derivative ℂ (u.shift j)) (3*t) := by
  have hl : 1 ≤ 4 := by decide
  have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  have he := sub_mem (u.modes hl hm).1 (mul_mem (ofNat_mem u.E 2)
    (pow_mem (u.shift_E j) 3))
  have hd := (w.D_gt he h).neg w.law
  rw [map_sub,two_mul,map_add,derivative_pow,cosMode,(oscillator_D u.hr u.hs hl hm).1] at hd
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at hd
  convert hd using 1
  unfold sinMode n c
  ring

theorem reduced_tail (hx : OrdGe w.o (u.shift j) t)
    (h : Higher w.o (u.cosMode 1 1 - 2*u.shift j^3) (3*t))
    (h' : Higher w.o (remainder u j) (4*t)) :
    Higher w.o (12*u.sinMode 2 2 -
      (c (-360*j)*u.shift j^3*derivative ℂ (u.shift j))) (4*t) := by
  have h₁ := (h.mul_ge w.law (w.law.ge_mul hx (w.toPlace.mem.mp w.P_mem))).mul_ge w.law
    (w.toPlace.mem.mp (w.const (-28*j)))
  have h₂ := ((w.shift_D h).mul_ge w.law hx).mul_ge w.law (w.toPlace.mem.mp (w.const (22*j)))
  rw [add_zero,add_zero,show 3*t+t=4*t by ring] at h₁
  rw [add_zero,show 3*t+t=4*t by ring] at h₂
  convert (h'.add w.law h₁).add w.law h₂ using 1
  simp only [remainder,Tilt.tail,map_mul,map_neg,map_ofNat]
  ring

theorem tail_exact (hj : j ≠ 0) (ht : t < 0)
    (hx : u.shift j ≠ 0) (he : w.o (u.shift j) = t)
    (h : Higher w.o (12*u.sinMode 2 2 -
      (c (-360*j)*u.shift j^3*derivative ℂ (u.shift j))) (4*t)) :
    u.sinMode 2 2 ≠ 0 ∧ w.o (u.sinMode 2 2) = 4*t := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨hd,hd'⟩ := w.derivative_exact (u.shift_E j) hx (by rw [he]; exact ht.ne)
  have hc := mul_ne_zero (by norm_num : (-360:ℂ) ≠ 0) hj
  have hc' := (map_ne_zero c).mpr hc
  have hn := mul_ne_zero hc' (pow_ne_zero 3 hx)
  have hh := w.transfer h (mul_ne_zero hn hd) (by
    rw [w.law.mul _ _ hn hd,w.law.mul _ _ hc' (pow_ne_zero _ hx),w.trivial _ hc,
      w.law.pow hx,hd',he,Nat.cast_ofNat]
    ring)
  obtain ⟨_,hs⟩ := mul_ne_zero_iff.mp hh.1
  have ho := hh.2
  have h₀ : w.o 12 = 0 := by simpa only [map_ofNat] using w.trivial 12 (by norm_num)
  rw [w.law.mul _ _ (by norm_num : (12:Ser) ≠ 0) hs,h₀,zero_add] at ho
  exact ⟨hs,ho⟩

theorem incompatible (ht : t < 0) (ha : u.cosMode 1 1 ≠ 0)
    (he : w.o (u.cosMode 1 1) = 3*t) (hb : u.sinMode 2 2 ≠ 0)
    (hf : w.o (u.sinMode 2 2) = 4*t) : False := by
  have hl : 1 ≤ 4 := by decide
  have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  have hn : 2 ≤ 4 := by decide
  have ho : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  have h₁ : u.present 1 1 := by
    by_contra h
    exact ha (inactive_zero u.hr u.hs hl hm h).1
  have h₂ : u.present 2 2 := by
    by_contra h
    exact hb (inactive_zero u.hr u.hs hn ho h).2
  rw [(w.phase_exact hl hm h₁).1.2,Nat.cast_one,one_mul] at he
  rw [(w.phase_exact hn ho h₂).2.2,Nat.cast_ofNat] at hf
  linarith

end QS.ClockCurve.Curve.EndPlace
