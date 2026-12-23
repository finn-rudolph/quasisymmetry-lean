module

public import QS.Lib.ClockSpinHigh
import Mathlib.Tactic.Ring

/-! The face in B = Y/(kb²) has just two layers surviving at
Y/k² bounded relative to b². -/

public section

namespace QS.ClockCurve.Curve.Ridge.Input

open ActiveClock Cert

variable {u : Curve} {w : EndPlace u} {s : Bool} {b B : Ser} {q : ℂ} {y : ℕ → ℂ}
    (h : Input w s b B q y)
include h

theorem row {d n : ℤ} {p : CPoly} (hp : p.all (test d n) = true) :
    AtValue w (normalize u.k b B (eval (masked u.d u.s) p) d (2*n+2) n)
      (eval y (front s d n 0 p)+q*eval y (front s d n 1 p)) := by
  induction p with
  | nil =>
    simp only [front,List.filter_nil,eval_nil,normalize,zero_mul,mul_zero,add_zero]
    exact AtValue.zero (Or.inl rfl)
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨hm,hg⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    obtain ⟨hi,hj,hl,ht⟩ := of_decide_eq_true hg
    have hh := (((AtValue.fixed w (a.1:ℂ)).mul (h.mon hm')).mul
      (h.rest hi hj hl ht)).add (ih hp)
    convert hh using 1
    · simp only [normalize,eval_cons,map_intCast,zpow_sub₀ (inv_ne_zero u.nk),
        zpow_sub₀ (inv_ne_zero h.nb),zpow_sub₀ (inv_ne_zero h.nB)]
      have nk := u.nk
      have nb := h.nb
      have nB := h.nB
      field_simp
    · simp only [front,List.filter_cons,decide_eq_true_eq]
      split_ifs <;> (try simp only [eval_cons]) <;> ring

theorem vanish {d n : ℤ} {p : CPoly} (hp : p.all (test d n) = true)
    (he : eval (masked u.d u.s) p = 0) :
    eval y (front s d n 0 p)+q*eval y (front s d n 1 p) = 0 := by
  have hh := h.row hp
  rw [he,normalize,zero_mul,zero_mul,zero_mul,AtValue,zero_sub,← map_neg] at hh
  exact neg_eq_zero.mp (Place.small.const_zero hh)

end QS.ClockCurve.Curve.Ridge.Input
