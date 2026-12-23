module

public import QS.Lib.ClockMixedPoleLift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Arithmetic of an arbitrary finite logarithmic jet, including the
Euler derivative and the two initial values supplied by the end data. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Fits

open ActiveClock TaylorField IntermediateField LaurentSeries
open Polynomial (X C)

noncomputable section

variable {u : Curve} {w : EndPlace u} {x y : Ser} {p s : Polynomial ℂ} {m : ℕ}

theorem exact_ev (w : EndPlace u) (m) (p) : Fits w m (ev u p) p :=
  Or.inl (by rw [sub_self,zero_div])

theorem num (w : EndPlace u) (m) (a : ℂ) : Fits w m (c a) (C a) :=
  by rw [← ev_C]; exact exact_ev _ _ _

theorem phase (w : EndPlace u) (m) : Fits w m (q u) X :=
  by rw [← ev_X]; exact exact_ev _ _ _

theorem zero (w : EndPlace u) (m) : Fits w m 0 0 :=
  by simpa only [map_zero] using exact_ev w m 0

theorem one (w : EndPlace u) (m) : Fits w m 1 1 :=
  by simpa only [map_one] using exact_ev w m 1

theorem small (h : Fits w m x p) : w.small (x-ev u p) := by
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (q_ne u))] using
    (Place.small.mul h (w.reg.pow_mem (q_small w).regular m))

theorem regular (h : Fits w m x p) : x ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem h.small.regular (ev_reg w p)

theorem add (h : Fits w m x p) (g : Fits w m y s) : Fits w m (x+y) (p+s) := by
  unfold Fits at *
  convert h.add g using 1
  rw [map_add]
  ring

theorem sub (h : Fits w m x p) (g : Fits w m y s) : Fits w m (x-y) (p-s) := by
  unfold Fits at *
  convert h.sub g using 1
  rw [map_sub]
  ring

theorem mul (h : Fits w m x p) (g : Fits w m y s) : Fits w m (x*y) (p*s) := by
  have hr := g.regular
  unfold Fits at *
  convert (h.mul hr).add (g.mul (ev_reg w p)) using 1
  rw [map_mul]
  ring

theorem pow (h : Fits w m x p) (j : ℕ) : Fits w m (x^j) (p^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact one _ _
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem D (h : Fits w m x p) (hx : x ∈ u.E) : Fits w m (derivative ℂ x) (flow u p) := by
  have he : x-ev u p ∈ u.E := sub_mem hx (ev_mem p)
  have hn := pow_ne_zero m (q_ne u)
  have hi : Higher w.o (x-ev u p) (w.o (q u^m)) := by
    by_cases hz : x-ev u p = 0
    · exact Or.inl hz
    have hh := Or.resolve_left h (div_ne_zero hz hn)
    rw [w.law.div hz hn] at hh
    exact Or.inr (sub_pos.mp hh)
  have hh := w.D_gt he hi
  rw [map_sub,ev_D] at hh
  rcases hh with hz | hl
  · exact Or.inl (by rw [hz,zero_div])
  by_cases hz : derivative ℂ x-ev u (flow u p) = 0
  · exact Or.inl (by rw [hz,zero_div])
  exact Or.inr (by rw [w.law.div hz hn]; exact sub_pos.mpr hl)

theorem vanishes (h : Fits w m 0 p) : X^(m+1) ∣ p := by
  apply order_dvd (w := w)
  unfold Fits at h
  convert h.mul (w.const (-1)) using 1
  rw [map_neg,map_one]
  ring

theorem same (h : Fits w m x p) (g : Fits w m x s) : X^(m+1) ∣ p-s := by
  have ht := h.sub g
  rw [sub_self] at ht
  exact ht.vanishes

theorem lead (h : Fits w m x p) {a : ℂ} (ha : w.small (x-c a)) : p.coeff 0 = a := by
  have ht := ha.sub (h.small.add (ev_first w p))
  apply sub_eq_zero.mp
  apply Place.small.const_zero (v := w.toPlace)
  convert ht using 1
  rw [map_sub]
  ring

theorem start (h : Fits w (m+1) x p) {a b d : ℂ}
    (hk : w.o u.k < 0) (hj : Jet w x a b) (hd : w.small (u.z/u.k-c d)) :
    p.coeff 0 = a ∧ p.coeff 1 = b*d := by
  have he := h.lead (hj.first hk)
  refine ⟨he,?_⟩
  obtain ⟨r,hr⟩ := Polynomial.X_dvd_iff.mpr (show (p - C a).coeff 0 = 0 by simp [he])
  have hg : Fits w m ((x-c a)/q u) r := by
    unfold Fits at *
    convert h using 1
    rw [show p = X*r+C a from (sub_eq_iff_eq_add.mp hr),map_add,map_mul,ev_C,ev_X,pow_succ]
    have hn := q_ne u
    field_simp
    ring
  have h₁ := w.reg.add_mem hd.regular (w.const d)
  rw [sub_add_cancel] at h₁
  have hl := (Place.small.mul hj h₁).add (hd.mul (w.const b))
  have hs : w.small ((x-c a)/q u-c (b*d)) := by
    convert hl using 1
    rw [map_mul,q]
    have hn := u.nk
    field_simp
    ring
  rw [sub_eq_iff_eq_add.mp hr, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right (by decide : (1:ℕ) ≠ 0), add_zero, Polynomial.coeff_X_mul]
  exact hg.lead hs

end

end QS.ClockCurve.Curve.Mixed.Fits
