module

public import QS.Lib.ClockOrdinaryPoleLift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite jets at an ordinary pole, with δ = D/P. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole.Series.Fits

open ActiveClock TaylorField IntermediateField LaurentSeries
open Polynomial (X C)

noncomputable section

variable {u : Curve} {w : Place} {g₀ : OrdinaryPole u w} {x y : Ser} {p s : Polynomial ℂ} {m : ℕ}

theorem exact_ev (g₀ : OrdinaryPole u w) (m) (p) : Fits g₀ m (ev u p) p :=
  Or.inl (by rw [sub_self,zero_div])

theorem num (g₀ : OrdinaryPole u w) (m) (a : ℂ) : Fits g₀ m (c a) (C a) :=
  by rw [← ev_C]; exact exact_ev _ _ _

theorem phase (g₀ : OrdinaryPole u w) (m) : Fits g₀ m (q u) X :=
  by rw [← ev_X]; exact exact_ev _ _ _

theorem zero (g₀ : OrdinaryPole u w) (m) : Fits g₀ m 0 0 :=
  by simpa only [map_zero] using exact_ev g₀ m 0

theorem one (g₀ : OrdinaryPole u w) (m) : Fits g₀ m 1 1 :=
  by simpa only [map_one] using exact_ev g₀ m 1

theorem small (h : Fits g₀ m x p) : w.small (x-ev u p) := by
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (q_ne u))] using
    (Place.small.mul h (w.reg.pow_mem (q_small g₀).regular m))

theorem regular (h : Fits g₀ m x p) : x ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem h.small.regular (ev_reg g₀ p)

theorem add (h : Fits g₀ m x p) (g : Fits g₀ m y s) : Fits g₀ m (x+y) (p+s) := by
  unfold Fits at *
  convert h.add g using 1
  rw [map_add]
  ring

theorem sub (h : Fits g₀ m x p) (g : Fits g₀ m y s) : Fits g₀ m (x-y) (p-s) := by
  unfold Fits at *
  convert h.sub g using 1
  rw [map_sub]
  ring

theorem mul (h : Fits g₀ m x p) (g : Fits g₀ m y s) : Fits g₀ m (x*y) (p*s) := by
  have hr := g.regular
  unfold Fits at *
  convert (h.mul hr).add (g.mul (ev_reg g₀ p)) using 1
  rw [map_mul]
  ring

theorem pow (h : Fits g₀ m x p) (j : ℕ) : Fits g₀ m (x^j) (p^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact one _ _
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem D (h : Fits g₀ m x p) (hx : x ∈ u.E) : Fits g₀ m (derivative ℂ x / u.P) (flow p) := by
  have he : x-ev u p ∈ u.E := sub_mem hx (ev_mem p)
  by_cases hz : x-ev u p = 0
  · rw [sub_eq_zero.mp hz,ev_D,mul_div_cancel_left₀ _ (nP u)]
    exact exact_ev _ _ _
  unfold Fits at *
  convert h.mul (g₀.log he hz).reg using 1
  rw [map_sub,ev_D]
  have hn := nP u
  field_simp

theorem vanishes (h : Fits g₀ m 0 p) : X^(m+1) ∣ p := by
  apply order_dvd g₀
  unfold Fits at h
  convert h.mul (w.const (-1)) using 1
  rw [map_neg,map_one]
  ring

theorem same (h : Fits g₀ m x p) (g : Fits g₀ m x s) : X^(m+1) ∣ p-s := by
  have ht := h.sub g
  rw [sub_self] at ht
  exact ht.vanishes

theorem lead (h : Fits g₀ m x p) {a : ℂ} (ha : w.small (x-c a)) : p.coeff 0 = a := by
  have ht := ha.sub (h.small.add (ev_first g₀ p))
  apply sub_eq_zero.mp
  apply Place.small.const_zero (v := w)
  convert ht using 1
  rw [map_sub]
  ring

theorem shorten (h : Fits g₀ m x p) {l : ℕ} (hl : l ≤ m) : Fits g₀ l x p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  unfold Fits at *
  rw [pow_add,← div_div] at h
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (q_ne u))] using
    h.mul (w.reg.pow_mem (q_small g₀).regular i)

theorem remainder (h : Fits g₀ (m+1) x p) {a : ℂ} (ha : p.coeff 0 = a) :
    Fits g₀ m ((x-c a)/q u) (Polynomial.divX p) := by
  unfold Fits at *
  have he : p = Polynomial.divX p * X + C a := by
    rw [← ha,Polynomial.divX_mul_X_add]
  convert h using 1
  conv_rhs => rw [he,map_add,map_mul,ev_C,ev_X,pow_succ]
  have hn := q_ne u
  field_simp
  ring

end

end QS.ClockCurve.Curve.OrdinaryPole.Series.Fits
