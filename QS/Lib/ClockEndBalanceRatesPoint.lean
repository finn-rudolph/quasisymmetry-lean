module

public import QS.Lib.ClockEndBalanceRatesCode
public import QS.Lib.ClockEndBalanceEnvelopeEnd
public import QS.Lib.ClockEndBalanceCorrection
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Uniform residues on the three charts below the K boundary. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates

open ActiveClock Slice.Lift Cap.Boundary LaurentSeries TaylorField PressureRowModel

noncomputable section

structure Point where
  u : Curve
  d : Chart
  r : ℚ
  s : ℚ
  p : ℚ
  t : ℂ
  a : ℂ
  b : ℂ
  l : ℂ
  m : ℂ

namespace Point

variable (z : Point)

def env (i : ℕ) : ℂ :=
  if 25 ≤ i ∧ i < 39 then vars z.u.d i z.u.s else
  match i with
  | 2 => z.u.n
  | 3 => z.u.n⁻¹
  | 39 => Complex.I
  | 40 => z.r
  | 41 => z.s
  | 42 => z.a
  | 43 => z.b
  | 44 => z.t
  | 45 => z.p
  | 46 => z.l
  | 47 => z.m
  | _ => 0

def H : Ser :=
  match z.d with
  | .bounded => 1
  | .fast => z.u.k
  | .inner => z.u.Y

def jets : ℕ → Ser :=
  match z.d with
  | .bounded => jetVars z.u.d z.u.s
  | _ => masked z.u.d z.u.s

def divide (i : ℕ) (x : Ser) : Ser :=
  if i = 0 then x/z.u.k else if i = 1 then x*z.u.k else if i < 12 then x
  else if i < 19 then x/z.H else if i < 21 then x/z.u.K else if i < 23 then x/(z.u.K*z.H)
  else if i < 25 then x/(z.u.k^4*z.H) else x

structure Fits (w : EndPlace z.u) : Prop where
  signed : Signed w z.s
  rate : w.index z.u.k = z.r
  spin : ∀ j, AtValue w ((derivative ℂ)^[j] z.u.Y/z.H) ((z.d.spin j).val z.env)
  ha : AtValue w (z.u.cosMode 1 1/z.u.K) (Complex.I*(z.u.n*z.a))
  ha' : AtValue w (z.u.sinMode 1 1/z.u.K) (z.u.n*z.a)
  hb : AtValue w (z.u.cosMode 2 2/(z.u.K*z.H)) (Complex.I*(z.u.n^2*z.b))
  hb' : AtValue w (z.u.sinMode 2 2/(z.u.K*z.H)) (z.u.n^2*z.b)
  hl : AtValue w (z.jets 23/(z.u.k^4*z.H)) (Complex.I*(z.u.n^3*z.l))
  hm : AtValue w (z.jets 24/(z.u.k^4*z.H)) (Complex.I*(z.u.n^3*z.m))

theorem jets_eq {i : ℕ} (hi : i ≠ 23 ∧ i ≠ 24) : z.jets i = jetVars z.u.d z.u.s i := by
  unfold jets
  cases z.d <;> simp [masked,hi.1,hi.2]

theorem r_val : R.val z.env = z.r := rfl
theorem s_val : Cap.Boundary.S.val z.env = z.s := rfl
theorem a_val : Cap.Boundary.A.val z.env = z.a := rfl
theorem b_val : Cap.Boundary.B.val z.env = z.b := rfl
theorem t_val : Cap.Boundary.T.val z.env = z.t := rfl
theorem p_val : Rates.L.val z.env = z.p := rfl
theorem n_val : Slice.Lift.n.val z.env = z.u.n := rfl
theorem j_val : Slice.Lift.J.val z.env = Complex.I := rfl

variable {z} {w : EndPlace z.u} (h : z.Fits w)
include h

theorem slots (i : ℕ) (hi : i < 39) : AtValue w (z.divide i (z.jets i)) ((z.d.src i).val z.env) := by
  by_cases ht : i = 23 ∨ i = 24
  · rcases ht with rfl|rfl
    · rw [show z.d.src 23 = .times Slice.Lift.J (arc 3 Rates.U) from rfl,
        Form.val,arc,Form.val,Cap.raised_val]
      exact h.hl
    · rw [show z.d.src 24 = .times Slice.Lift.J (arc 3 Rates.V) from rfl,
        Form.val,arc,Form.val,Cap.raised_val]
      exact h.hm
  rw [z.jets_eq (by omega)]
  by_cases h₅ : i < 5
  · interval_cases i
    · change AtValue w (z.u.k/z.u.k) ((1:ℤ):ℂ)
      rw [div_self z.u.nk,Int.cast_one]
      simpa only [map_one] using AtValue.fixed w 1
    · change AtValue w (jetVars z.u.d z.u.s 1*z.u.k) ((1:ℤ):ℂ)
      rw [show jetVars z.u.d z.u.s 1 = z.u.k⁻¹ from jet_k_inv z.u.hr z.u.hs,Int.cast_one,show z.u.k⁻¹*z.u.k = 1 from inv_mul_cancel₀ z.u.nk]
      simpa only [map_one] using AtValue.fixed w 1
    · rw [jet_n]
      exact AtValue.fixed w _
    · have he : jetVars z.u.d z.u.s 3 = c (z.u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => z.u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he]
      exact AtValue.fixed w _
    · change AtValue w z.u.x (((-1:ℤ):ℂ)*(Complex.I*z.u.n*z.s))
      simpa only [EndPlace.rate,Rat.cast_neg,mul_neg,Int.cast_neg,Int.cast_one,neg_one_mul] using h.signed.hx
  by_cases h₁₂ : i < 12
  · have he := jet_p z.u.d z.u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    rw [show z.divide i = id by funext x; unfold divide; split_ifs <;> first | rfl | omega,
      id_eq,he,← Tilt.taylor_iter,Chart.src,ite_eq_left h₁₂]
    have hh := h.signed.hp.constant_iter (i-5) z.u.state.2.2.2.2.1
    rw [h.rate] at hh
    by_cases hi' : i = 5
    · subst i
      rw [ite_eq_left (by decide)] at hh
      change AtValue w _ (Complex.I*z.u.n*((z.r:ℂ)+((-1:ℤ):ℂ)*z.s))
      rw [show Complex.I*z.u.n*((z.r:ℂ)+((-1:ℤ):ℂ)*z.s) = EndPlace.rate z.u (z.r-z.s) by
        unfold EndPlace.rate
        push_cast
        ring]
      exact hh
    rw [ite_eq_right (by omega)] at hh
    have hs : Cap.Boundary.src i = nilSlot := by
      unfold Cap.Boundary.src
      split_ifs <;> first | rfl | omega
    rw [hs,nilSlot,Form.val,Form.val,Form.val,Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
    exact hh
  by_cases h₁₉ : i < 19
  · have he := jet_Y z.u.d z.u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    rw [divide,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h₁₂,ite_eq_left h₁₉,
      he,← Tilt.taylor_iter,Chart.src,ite_eq_right h₁₂,ite_eq_left h₁₉]
    exact h.spin _
  by_cases h₂₅ : 25 ≤ i
  · have hh : jetVars z.u.d z.u.s i = c (z.env i) := by
      interval_cases i <;> exact taylor_const _ _
    have hs : z.d.src i = .v i := by unfold Chart.src; split_ifs <;> first | rfl | omega
    rw [show z.divide i = id by funext x; unfold divide; split_ifs <;> first | rfl | omega,
      id_eq,hh,hs]
    exact AtValue.fixed w _
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with rfl|rfl|rfl|rfl
  · rw [show z.d.src 19 = .times Slice.Lift.J (arc 1 Cap.Boundary.A) from rfl,Form.val,arc,Form.val,Cap.raised_val,pow_one]
    exact h.ha
  · rw [show z.d.src 20 = arc 1 Cap.Boundary.A from rfl,arc,Form.val,Cap.raised_val,pow_one]
    exact h.ha'
  · rw [show z.d.src 21 = .times Slice.Lift.J (arc 2 Cap.Boundary.B) from rfl,Form.val,arc,Form.val,Cap.raised_val]
    exact h.hb
  · rw [show z.d.src 22 = arc 2 Cap.Boundary.B from rfl,arc,Form.val,Cap.raised_val]
    exact h.hb'

end Point

end

end QS.ClockCurve.Curve.Rates
