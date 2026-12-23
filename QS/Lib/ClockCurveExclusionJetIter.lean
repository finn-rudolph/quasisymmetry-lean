module

public import QS.Lib.ClockCurveExclusionJetSeeds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first two coefficients of all input derivatives. The first
correction of DY and the subsequent derivatives comes from Dk. -/

public section

namespace QS.ClockCurve.Curve.Expansion

open TaylorField LaurentSeries ActiveClock IntermediateField

variable {u : Curve} {w : EndPlace u} {t r L : ℂ} (h : Expansion w r L t)

include h

theorem lower {x : Ser} {a : ℂ} (hx : Jet w x 0 a) (he : x ∈ u.E) :
    Jet w (derivative ℂ x) 0 (-Complex.I*u.n*a) := by
  have hs : w.small (x*u.k-c a) := by
    rw [Jet,map_zero,sub_zero] at hx
    exact hx
  have hh : w.small (derivative ℂ (x*u.k)) := w.D_small (mul_mem he u.state.1)
    (by simpa only [sub_add_cancel] using w.reg.add_mem hs.regular (w.const a))
  have hd : x*u.k ∈ w.reg := by
    simpa only [sub_add_cancel] using w.reg.add_mem hs.regular (w.const a)
  rw [derivative_mul,show derivative ℂ u.k = u.P*u.k by rw [P,div_mul_cancel₀ _ u.nk]] at hh
  unfold Jet
  convert (hh.sub (h.speed_small.mul hd)).sub (hs.mul (w.const (Complex.I*u.n))) using 1
  simp only [map_mul,map_zero,map_neg]
  ring

theorem upper {x : Ser} {a b : ℂ} (hx : Jet w (x/u.k) a b) (he : x ∈ u.E) :
    Jet w (derivative ℂ x/u.k) (Complex.I*u.n*a) (Complex.I*t*L*a) := by
  rw [Jet,sub_mul,div_mul_cancel₀ _ u.nk] at hx
  have hd : x-c a*u.k ∈ w.reg := by
    simpa only [sub_add_cancel] using w.reg.add_mem hx.regular (w.const b)
  have hh := w.D_small (sub_mem he (mul_mem (C_mem _ _) u.state.1)) hd
  rw [map_sub,derivative_mul,derivative_C] at hh
  rw [Jet,sub_mul,div_mul_cancel₀ _ u.nk]
  convert hh.add (h.speed.mul (w.const a)) using 1
  simp only [map_mul,u.speed_D]
  ring

omit h in
theorem mem_iter {x : Ser} (hx : x ∈ u.E) (n : ℕ) :
    (derivative ℂ)^[n] x ∈ u.E := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact u.E_closed _ ih

theorem p_iter (n : ℕ) :
    Jet w ((derivative ℂ)^[n] u.p) 0 ((-Complex.I*u.n)^n*(Complex.I*t*(L-2))) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact h.jet_p
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact h.lower ih (mem_iter u.state.2.2.2.2.1 n)

theorem Y_iter (n : ℕ) :
    Jet w (((derivative ℂ)^[n+1] u.Y)/u.k) ((Complex.I*u.n)^(n+1)*t)
      ((Complex.I*u.n)^n*(Complex.I*t^2*L)) := by
  induction n with
  | zero =>
    rw [zero_add,Function.iterate_one]
    convert h.upper h.jet_Y u.state.2.2.2.2.2 using 1 <;> ring
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    convert h.upper ih (mem_iter u.state.2.2.2.2.2 (n+1)) using 1 <;> ring

end QS.ClockCurve.Curve.Expansion
