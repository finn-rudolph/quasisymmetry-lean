module

public import QS.Lib.ClockOrdinaryPoleScale
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Polynomial approximation at an ordinary curvature pole. Adapt the
integer expansion of ClockMixedPolePolynomial with δ = D/P, so δq = −q. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole.Series

open ActiveClock TaylorField IntermediateField Polynomial

noncomputable section

variable {u : Curve} {w : Place} (h : OrdinaryPole u w)

def q (u : Curve) := u.k⁻¹
def ev (u : Curve) : Polynomial ℂ →+* Ser := eval₂RingHom c (q u)
def flow (p : Polynomial ℂ) := -X*derivative p

theorem q_ne (u : Curve) : q u ≠ 0 := inv_ne_zero u.nk
include h in
theorem q_small : w.small (q u) := w.small_inv h.pole
theorem q_mem (u : Curve) : q u ∈ u.E := inv_mem u.state.1

theorem ev_X (u : Curve) : ev u X = q u := eval₂_X _ _
theorem ev_C (u : Curve) (a : ℂ) : ev u (C a) = c a := eval₂_C _ _

theorem ev_mem (p : Polynomial ℂ) : ev u p ∈ u.E := by
  induction p using Polynomial.induction_on with
  | C a => rw [ev_C]; exact C_mem _ _
  | add p r hp hr => rw [map_add]; exact add_mem hp hr
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,ev_X]
    exact mul_mem h (q_mem _)

include h in
theorem ev_reg (p : Polynomial ℂ) : ev u p ∈ w.reg := by
  induction p using Polynomial.induction_on with
  | C a => rw [ev_C]; exact w.const _
  | add p r hp hr => rw [map_add]; exact w.reg.add_mem hp hr
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,ev_X]
    exact w.reg.mul_mem ih (q_small h).regular

theorem q_D (u : Curve) : LaurentSeries.derivative ℂ (q u) = -u.P*q u := by
  rw [q,TaylorField.derivative_inv u.nk,k_D]
  have hk := u.nk
  field_simp

theorem ev_D (p : Polynomial ℂ) :
    LaurentSeries.derivative ℂ (ev u p) = u.P * ev u (flow p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [ev_C,TaylorField.derivative_C,flow,Polynomial.derivative_C,mul_zero,map_zero,mul_zero]
  | add p r hp hr => rw [map_add,map_add,hp,hr]; simp only [flow,mul_add,map_add]
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,ev_X,TaylorField.derivative_mul,h,q_D]
    unfold flow
    conv_rhs => rw [Polynomial.derivative_mul,derivative_X,mul_one]
    simp only [map_mul,map_add,map_neg,ev_X]
    ring

include h in
theorem ev_first (p : Polynomial ℂ) : w.small (ev u p - c (p.coeff 0)) := by
  obtain ⟨r,hr⟩ := X_dvd_iff.mpr (show (p - C (p.coeff 0)).coeff 0 = 0 by simp)
  rw [← ev_C, ← map_sub, hr, map_mul, ev_X]
  exact (q_small h).mul (ev_reg h r)

variable {p r : Polynomial ℂ} {m : ℕ}

include h in
theorem order_dvd (ht : w.small (ev u p / q u ^ m)) : X^(m+1) ∣ p := by
  suffices hh : ∀ (i : ℕ) (s : Polynomial ℂ), w.small (ev u s / q u ^ i) → X ∣ s by
    induction m generalizing p with
    | zero => simpa only [zero_add,pow_one] using hh _ _ ht
    | succ m ih =>
      obtain ⟨r,rfl⟩ := hh _ _ ht
      rw [map_mul,ev_X,pow_succ',mul_div_mul_left _ _ (q_ne u)] at ht
      rw [pow_succ' X (m+1)]
      exact mul_dvd_mul_left _ (ih ht)
  intro m p he
  have hh := he.mul (w.reg.pow_mem (q_small h).regular m)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (q_ne u))] at hh
  have hc := hh.sub (ev_first h p)
  rw [sub_sub_cancel] at hc
  exact X_dvd_iff.mpr hc.const_zero

end

end QS.ClockCurve.Curve.OrdinaryPole.Series
