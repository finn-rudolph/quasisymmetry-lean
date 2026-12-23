module

public import QS.Lib.ClockEndBalanceBoundaryCode
public import QS.Lib.ClockEndBalanceValues
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Scaled residues on the boundary. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Cap.Boundary

open ActiveClock PressureRowModel Slice.Lift TaylorField

noncomputable section

structure Args where
  u : Curve
  r : ℚ
  s : ℂ
  t : ℂ
  a : ℂ
  b : ℂ

namespace Args

variable (v : Args)

def env (i : ℕ) : ℂ :=
  if 25 ≤ i ∧ i < 39 then vars v.u.d i v.u.s
  else match i with
  | 2 => v.u.n
  | 3 => v.u.n⁻¹
  | 39 => Complex.I
  | 40 => v.r
  | 41 => v.s
  | 42 => v.a
  | 43 => v.b
  | 44 => v.t
  | _ => 0

structure Fits (w : EndPlace v.u) : Prop where
  hk : w.o v.u.k < 0
  hr : w.index v.u.k = v.r
  tilt : AtValue w v.u.x (-(Complex.I*v.u.n*v.s))
  spin : AtValue w (v.u.Y/v.u.K) (v.u.n*v.t)
  riccati : 2*v.t = v.s^2-1
  h₁ : AtValue w (v.u.cosMode 1 1/v.u.k^4) (Complex.I*(v.u.n^3*v.a))
  h₂ : AtValue w (v.u.sinMode 1 1/v.u.k^4) (v.u.n^3*v.a)
  h₃ : AtValue w (v.u.cosMode 2 2/v.u.k^6) (Complex.I*(v.u.n^5*v.b))
  h₄ : AtValue w (v.u.sinMode 2 2/v.u.k^6) (v.u.n^5*v.b)
  ma : v.a ≠ 0 → 4*v.r = 1
  mb : v.b ≠ 0 → 6*v.r = 2

theorem freq_val : freq.val v.env = EndPlace.rate v.u v.r := rfl
theorem y_val : y.val v.env = v.u.n*v.t := rfl
theorem n_val : Slice.Lift.n.val v.env = v.u.n := rfl

variable {v} {w : EndPlace v.u} (h : v.Fits w)

include h

theorem p_slot {i : ℕ} (hi : 5 ≤ i) (hj : i < 12) :
    AtValue w (inputs v.u i) ((src i).val v.env) := by
  have he := jet_p v.u.d v.u.s (i-5) (by omega)
  rw [show 5+(i-5) = i by omega] at he
  rw [Cap.none (by omega),he,← Tilt.taylor_iter]
  have hp : AtValue w v.u.P (EndPlace.rate v.u v.r) := by rw [← h.hr]; exact w.speed_near
  have hp' := hp.add h.tilt
  rw [← v.u.pn] at hp'
  have hh := hp'.constant_iter (i-5) v.u.state.2.2.2.2.1
  by_cases hi' : i = 5
  · subst i
    rw [ite_eq_left (by decide)] at hh
    change AtValue w _ (Complex.I*v.u.n*((v.r:ℂ)+((-1:ℤ):ℂ)*v.s))
    rw [show Complex.I*v.u.n*((v.r:ℂ)+((-1:ℤ):ℂ)*v.s) = EndPlace.rate v.u v.r + (-(Complex.I*v.u.n*v.s)) by
      unfold EndPlace.rate
      push_cast
      ring]
    exact hh
  rw [ite_eq_right (by omega)] at hh
  have hs : src i = nilSlot := by unfold src; split_ifs <;> first | rfl | omega
  rw [hs,nilSlot,Form.val,Form.val,Form.val,Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
  exact hh

theorem y_slot {i : ℕ} (hi : 12 ≤ i) (hj : i < 19) :
    AtValue w (inputs v.u i) ((src i).val v.env) := by
  have he := jet_Y v.u.d v.u.s (i-12) (by omega)
  rw [show 12+(i-12) = i by omega] at he
  have hs : src i = .times (raised (.times (.num 2) freq) (i-12)) y := by
    unfold src
    split_ifs <;> first | rfl | omega
  unfold inputs scaled masked
  rw [ite_eq_right (by omega),show large i = (2:ℕ) by unfold large; split_ifs <;> first | rfl | omega,
    scaled_nat,he,← Tilt.taylor_iter,hs,Form.val,raised_val,Form.val,Form.val,Int.cast_ofNat,
    v.freq_val,v.y_val,← h.hr]
  have hh := AtValue.scaled_iter 2 (i-12) h.spin v.u.state.2.2.2.2.2
  rw [Nat.cast_ofNat] at hh
  exact hh

theorem slots : Slots w large v.env src (masked v.u.d v.u.s) := by
  intro i hi
  change AtValue w (inputs v.u i) _
  by_cases h₅ : i < 5
  · interval_cases i
    · rw [Cap.k]
      change AtValue w 1 ((1:ℤ):ℂ)
      simpa only [map_one,Int.cast_one] using AtValue.fixed w 1
    · rw [ki]
      change AtValue w 1 ((1:ℤ):ℂ)
      simpa only [map_one,Int.cast_one] using AtValue.fixed w 1
    · rw [Cap.none (by decide),jet_n]
      exact AtValue.fixed w _
    · have he : jetVars v.u.d v.u.s 3 = c (v.u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => v.u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [Cap.none (by decide),he]
      exact AtValue.fixed w _
    · rw [Cap.none (by decide)]
      change AtValue w v.u.x (((-1:ℤ):ℂ)*(Complex.I*v.u.n*v.s))
      rw [Int.cast_neg,Int.cast_one,neg_one_mul]
      exact h.tilt
  by_cases h₁₂ : i < 12
  · exact p_slot h (by omega) h₁₂
  by_cases h₁₉ : i < 19
  · exact y_slot h (by omega) h₁₉
  by_cases h₂₅ : 25 ≤ i
  · have hh : jetVars v.u.d v.u.s i = c (v.env i) := by
      interval_cases i <;> exact taylor_const _ _
    have hs : src i = .v i := by unfold src; split_ifs <;> first | rfl | omega
    rw [Cap.none (by omega),hh,hs]
    exact AtValue.fixed w _
  have hl : 19 ≤ i := by omega
  have hu : i ≤ 24 := by omega
  interval_cases i
  · rw [Cap.a,show src 19 = .times Slice.Lift.J (arc 3 A) from rfl,Form.val,arc,Form.val,raised_val]
    exact h.h₁
  · rw [Cap.b,show src 20 = arc 3 A from rfl,arc,Form.val,raised_val]
    exact h.h₂
  · rw [c₂,show src 21 = .times Slice.Lift.J (arc 5 B) from rfl,Form.val,arc,Form.val,raised_val]
    exact h.h₃
  · rw [d₂,show src 22 = arc 5 B from rfl,arc,Form.val,raised_val]
    exact h.h₄
  · change AtValue w (0*v.u.k^(0:ℤ)) (nilSlot.val v.env)
    simpa only [nilSlot,Form.val,zero_mul,Int.cast_neg,Int.cast_one,add_neg_cancel,map_zero] using AtValue.fixed w 0
  · change AtValue w (0*v.u.k^(0:ℤ)) (nilSlot.val v.env)
    simpa only [nilSlot,Form.val,zero_mul,Int.cast_neg,Int.cast_one,add_neg_cancel,map_zero] using AtValue.fixed w 0

end Args

end

end QS.ClockCurve.Curve.Cap.Boundary
