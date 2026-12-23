module

public import QS.Lib.ClockSpinRules
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The three coefficients propagate along derivatives of p and Y
and determine the normalized second coefficients of Q and C. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries Slice

noncomputable section

variable {u : Curve} {w : EndPlace u} {z : Params u}

structure Second (w : EndPlace u) (z : Params u) : Prop where
  pole : w.o u.k < 0
  modes : u.NoEarly
  base : z.Assumptions
  x : Two w u.x (-z.j*u.n) (-z.j*z.t*z.X) (-z.j*z.l/u.n)
  p : Two w u.p (z.j*u.n*(z.R-1)) (-z.j*z.t*z.V) (-z.j*z.T/u.n)
  Y : Two w (u.Y/u.k) z.t (z.t^2*z.U/u.n) (z.t*z.M/u.n^2)

namespace Second

variable (h : Second w z)
include h

theorem P : z.Has (Two w) u.P speed := by
  have he : u.P = u.p-u.x := by rw [u.pn]; ring
  rw [he,Params.Has]
  simp only [speed,Form.prod,Form.val,neg]
  change Two w _ (z.j*(u.n*z.R)) (z.j*(z.t*(z.X+((-1:ℤ):ℂ)*z.V)))
    (z.j*((z.l+((-1:ℤ):ℂ)*z.T)*u.n⁻¹))
  convert h.p.sub h.x using 1 <;> push_cast <;> ring

theorem x_slot : z.Has (Two w) u.x xSlot := by
  rw [Params.Has]
  simp only [xSlot,Form.prod,Form.val,neg]
  push_cast
  change Two w _ (-1*(z.j*u.n)) (-1*(z.j*(z.t*z.X))) (-1*(z.j*(z.l*u.n⁻¹)))
  convert h.x using 1 <;> ring

theorem p_slot (i : ℕ) : z.Has (Two w) ((derivative ℂ)^[i] u.p) (pSlot i) := by
  induction i with
  | zero =>
    rw [Params.Has,pSlot]
    simp only [Form.prod,Form.val,neg]
    push_cast
    change Two w u.p (z.j*(u.n*(z.R-1))) (-1*(z.j*(z.t*z.V))) (-1*(z.j*(z.T*u.n⁻¹)))
    convert h.p using 1 <;> ring
  | succ i ih =>
    have hp := h.P
    unfold Params.Has at ih hp ⊢
    rw [Function.iterate_succ_apply',pSlot]
    simp only [Form.prod,neg,Form.val,Int.cast_zero,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
      neg_one_mul]
    convert ih.D (Expansion.mem_iter u.state.2.2.2.2.1 i) h.pole (hp.low h.pole) using 1; ring

theorem y_slot (i : ℕ) : z.Has (Two w) ((derivative ℂ)^[i] u.Y/u.k) (ySlot i) := by
  induction i with
  | zero =>
    rw [Params.Has,ySlot,Function.iterate_zero_apply]
    simp only [Form.prod,Form.sq,Form.val]
    change Two w _ z.t (z.t*z.t*(z.U*u.n⁻¹)) (z.t*(z.M*(u.n⁻¹*u.n⁻¹)))
    convert h.Y using 1 <;> ring
  | succ i ih =>
    have hp := h.P
    unfold Params.Has at ih hp ⊢
    rw [Function.iterate_succ_apply',ySlot]
    simp only [neg,Form.val,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg]
    exact ih.DY (Expansion.mem_iter u.state.2.2.2.2.2 i) h.pole hp

theorem input : ∀ i < 39,
    Triple.Fits w z.env (table i) (scale u (weight i) (masked u.d u.s i)) := by
  intro i hi _
  obtain ⟨hh,hl⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp valid i (List.mem_range.mpr hi))
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  simp only [table,Lift.packed_eval _ ha,Lift.packed_eval _ hb,Lift.packed_eval _ hl]
  exact z.slots h.modes (Two.const w) h.x_slot h.p_slot h.y_slot i hi

theorem checked {k a : ℤ} {row : Cert.CPoly} {rs : List Packed.Rule} {target : Form}
    (ht : test k row a rs target = true)
    (hr : ∀ q ∈ rs, q.Holds z.env)
    (he : Cert.eval (masked u.d u.s) row = 0) :
    target.val z.env = 0 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp ht
  exact h.base.result (Triple.last h.pole h.input hv he) hr hc

end Second

end

end QS.ClockCurve.Curve.SpinJet
