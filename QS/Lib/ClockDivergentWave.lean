module

public import QS.Lib.ClockDivergentAxis
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second cosine in units k³ and its exact differential equation.
The returning mode is regular before normalization, so the polarization
is needed only through degree two. -/

public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Packed IntegerJet Coeffs LaurentSeries IntermediateField TaylorField MomentField

variable {u : Curve} {w : EndPlace u} {J : IntegerJet w 1 3} {t b : ℂ}

theorem slot22 : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide

theorem return22 (J : IntegerJet w 1 3) :
    OrdGe w.o (u.sinMode 2 2/(u.K*u.k) + c Complex.I*(u.cosMode 2 2/(u.K*u.k))) (3*J.ord) := by
  have hh := w.law.ge_mul (w.law.ge_pow (OrdGe.of_eq J.order) 3)
    (w.mem.mp (w.return_mode (by decide) slot22))
  rw [add_zero,Nat.cast_ofNat] at hh
  rw [← mul_div_assoc,← add_div,div_eq_mul_inv,K,← pow_succ,← inv_pow,mul_comm]
  rw [IntegerJet.H,pow_one] at hh
  exact hh

theorem cosine_D (u : Curve) :
    derivative ℂ (u.cosMode 2 2/(u.K*u.k)) + c 3*(u.P*(u.cosMode 2 2/(u.K*u.k))) +
      c (2*u.n)*(u.sinMode 2 2/(u.K*u.k)) = 0 := by
  have hd : derivative ℂ (u.cosMode 2 2) = -c (2*u.n)*u.sinMode 2 2 := by
    have hh := (oscillator_D u.hr u.hs (by decide) slot22).1
    rw [Nat.cast_ofNat] at hh
    exact hh
  rw [div_eq_mul_inv,derivative_mul,derivative_inv (mul_ne_zero u.nK u.nk),hd,
    derivative_mul,u.DK,P,K]
  have hk := u.nk
  rw [map_ofNat]
  field_simp
  ring

namespace Frame

variable (h : Frame J t b)
include h

theorem cos_fits : J.Fits (env J t b) cosine (u.cosMode 2 2/(u.K*u.k)) := by
  refine ⟨h.wave,fun j hj => ?_⟩
  cases j with
  | zero =>
    rw [J.zero h.cos]
    exact (var _ 0).mul ((var _ 2).square.mul (var _ 5))
  | succ j =>
    have : j ≤ 2 := by omega
    interval_cases j <;> exact var _ _

theorem sin_fits : J.Fits (env J t b) sine (u.sinMode 2 2/(u.K*u.k)) := by
  have hg := return22 J
  constructor
  · have hh := Higher.of_ge hg (show J.cut < 3*J.ord by linarith [J.bounds.2,J.positive])
    have he : J.Good (u.sinMode 2 2/(u.K*u.k) + c Complex.I*(u.cosMode 2 2/(u.K*u.k))) :=
      ⟨0,0,_,hh,by simp⟩
    have ha := he.add ((J.fixed (-Complex.I)).mul h.wave)
    rw [map_neg] at ha
    convert ha using 1
    ring
  intro j hj
  by_cases hl : j < 3
  · have he := J.high (j := j) (Higher.of_ge hg (mul_lt_mul_of_pos_right
      (by exact_mod_cast hl : (j:ℚ) < 3) J.positive))
    rw [J.add,J.mul_c] at he
    rw [sine,ite_eq_left hl,eq_neg_of_add_eq_zero_left he,← neg_mul]
    exact (var _ 0).neg.mul (h.cos_fits.get j hj)
  have he : j = 3 := by omega
  subst j
  exact var _ 18

theorem wave_eq (j : ℕ) (hj : j ≤ 3) : Gives (env J t b) (Divergent.wave j) 0 := by
  have h₀ := h.cos_fits
  have hm := div_mem (u.modes (by decide) slot22).1 (mul_mem (pow_mem u.state.1 2) u.state.1)
  have hd := h₀.deriv hm h.speed_fits
  have hp := (h.speed_fits.mul h₀).byConst (num (env J t b) 3)
  have hn : Gives (env J t b) (times (const 2) (v 2)) (2*u.n) := by
    simpa only [Int.cast_ofNat,show env J t b 2 = u.n from rfl] using
      (num (env J t b) 2).mul (var _ 2)
  have hh := ((hd.add hp).add (h.sin_fits.byConst hn)).get j hj
  rw [Int.cast_ofNat,cosine_D,J.high (Higher.zero _ _)] at hh
  exact hh

end Frame

end QS.ClockCurve.Curve.Divergent
