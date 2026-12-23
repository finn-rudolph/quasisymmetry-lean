module

public import QS.Lib.ClockEndBalanceFullRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same precision estimate covers the indicial equation for
p larger than 1/k, the linear pair at 1/k, and the last direct mode. -/

public section

namespace QS.ClockCurve.Curve.Full

open ActiveClock Slice Envelope Rates MomentField LaurentSeries

variable {u : Curve} {w : EndPlace u} {t : ℚ}

structure Pole (w : EndPlace u) : Prop where
  inputs : Remainder.Inputs w low.wt (X u) (jetVars u.d u.s)
  sign : Signed w 1
  hr : w.index u.k = 1
  hy : u.Y ∈ w.reg
  sig : u.Signature (-1/2) (1/6)

theorem of_stationary {y a b l m : ℂ} (f : Stationary w 1 y a b l m)
    (hr : w.index u.k = 1) (hp : u.Signature (-1/2) (1/6)) : Pole w := by
  have ht := f.fit.spin 0
  change AtValue w (u.Y/1) _ at ht
  rw [div_one] at ht
  refine ⟨⟨f.fit.signed.hk,fun i hi => by rw [X,ite_eq_left hi],?_⟩,f.fit.signed,hr,ht.regular,hp⟩
  intro i hi
  rw [X,ite_eq_left hi]
  exact (Point.bounded f.fit rfl i hi).regular

namespace Pole

variable (h : Pole w)
include h

theorem speed : w.o u.k = w.o u.z := by
  have hh := h.hr
  rwa [EndPlace.index,div_eq_iff w.pole.ne,one_mul] at hh

theorem quiet : w.small u.p := by
  have hh := h.sign.hp
  rwa [AtValue,h.hr,sub_self,EndPlace.rate,Rat.cast_zero,mul_zero,map_zero,sub_zero] at hh

theorem phase (j : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j 1) :
    OrdGe w.o (u.cosMode j 1) (w.o u.k) := by
  by_cases ha : u.present j 1
  · exact OrdGe.of_eq (by rw [(w.phase_exact hj hm ha).1.2,Nat.cast_one,one_mul,h.speed])
  exact Or.inl (inactive_zero u.hr u.hs hj hm ha).1

theorem first : OrdGe w.o (X u 19) (-w.o u.k) := by
  have hh := w.law.ge_div (h.phase 1 (by decide) (by unfold TransportPairs.slot; decide)) u.nK
  rw [Full.first u (by decide) rfl]
  exact hh.mono (by rw [K,w.law.pow u.nk,Nat.cast_ofNat]; linarith)

theorem third : OrdGe w.o (X u 23) (-2*w.o u.k) := by
  have hh := w.law.ge_div (h.phase 3 (by decide) (by unfold TransportPairs.slot; decide))
    (pow_ne_zero 4 u.nk)
  rw [Full.third u (by decide) rfl]
  exact hh.mono (by rw [w.law.pow u.nk,Nat.cast_ofNat]; linarith [h.sign.hk])

theorem tilt : OrdGe w.o (X u 40) (-2*w.o u.k) := by
  have hc := w.correction_bound h.sign.hk h.sign.growing (y := 1) one_ne_zero
    (one_mem u.E) w.law.one.le (by rw [div_one]; exact h.hy)
    (by rw [h.hr,show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div]]; norm_num)
  rw [tiltCorrection,div_one] at hc
  have he := w.law.ge_div (w.mem.mp hc) u.nK
  rw [mul_div_cancel_right₀ _ u.nK,K,w.law.pow u.nk,Nat.cast_ofNat,zero_sub,← neg_mul] at he
  exact he

theorem slots (last : Bool) (ht : t ≤ -w.o u.k)
    (hp : OrdGe w.o u.p ((if last then 2 else 1)*t))
    (ha : OrdGe w.o (X u 19) ((if last then 2 else 1)*t))
    (i : ℕ) (hi : i < 43) : OrdGe w.o (X u i) (cost last i*t) := by
  by_cases hx : 40 ≤ i ∨ i = 23
  · rw [cost,ite_eq_left hx,Int.cast_ofNat]
    have hv : 2*t ≤ -2*w.o u.k := by linarith
    have hw (j : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j j) :
        OrdGe w.o (wave u j) (2*t) := by
      apply (w.law.ge_div (w.mem.mp (w.return_mode hj hm)) u.nK).mono
      rw [K,w.law.pow u.nk,Nat.cast_ofNat]
      linarith
    rcases (show i = 23 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with rfl|rfl|rfl|rfl
    · exact h.third.mono hv
    · exact h.tilt.mono hv
    · exact hw 1 (by decide) (by unfold TransportPairs.slot; decide)
    · exact hw 2 (by decide) (by unfold TransportPairs.slot; decide)
  rw [cost,ite_eq_right hx]
  by_cases he : (5 ≤ i ∧ i < 12) ∨ i = 19
  · rw [ite_eq_left he,apply_ite ((↑) : ℤ → ℚ),Int.cast_one,Int.cast_ofNat]
    rcases he with he|rfl
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he.1
      rw [Full.raw u (by omega) (by unfold Level.wt; split_ifs <;> omega),jet_p _ _ _ (by omega)]
      exact w.jet_ge u.state.2.2.2.2.1 hp j
    exact ha
  rw [ite_eq_right he,Int.cast_zero,zero_mul]
  by_cases hi' : i < 39
  · exact h.inputs.reg i hi'
  rw [show i = 39 by omega]
  exact w.const Complex.I

end Pole

end QS.ClockCurve.Curve.Full
