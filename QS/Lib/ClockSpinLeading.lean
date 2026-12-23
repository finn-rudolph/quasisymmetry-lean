module

public import QS.Lib.ClockSpinSlowRules
public import QS.Lib.ClockSpinHighEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Q,C,M fix the speed and the spin residue using only the slow
signature. The sign in Riccati is initially left open. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries Slice IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {z : Params u}

structure Lead (w : EndPlace u) (z : Params u) : Prop where
  hs : u.Slow
  hk : w.o u.k < 0
  hj : z.j^2 = -1
  hx : AtValue w u.x (-z.j*u.n)
  hp : AtValue w u.P (z.j*u.n*z.R)
  hy : AtValue w (u.Y/u.k) z.t

namespace Lead

variable (h : Lead w z)
include h

theorem p_slot (i : ℕ) :
    AtValue w ((derivative ℂ)^[i] u.p) ((pSlot i).hi.val z.env) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,u.pn]
    change AtValue w _ (z.j*(u.n*(z.R-1)))
    convert h.hp.add h.hx using 1
    ring
  | succ i ih =>
    rw [Function.iterate_succ_apply',pSlot,Form.val,Int.cast_zero]
    exact ih.D (Expansion.mem_iter u.state.2.2.2.2.1 i)

theorem y_slot (i : ℕ) :
    AtValue w ((derivative ℂ)^[i] u.Y/u.k) ((ySlot i).hi.val z.env) := by
  have hh := h.hy.iter u.state.2.2.2.2.2 u.state.1 u.nk h.hp i
  have he : (ySlot i).hi.val z.env = (z.j*u.n*z.R)^i*z.t := by
    clear hh
    induction i with
    | zero => rw [pow_zero,one_mul]; rfl
    | succ i ih =>
      rw [ySlot,Form.val,ih,pow_succ',mul_assoc]
      change z.j*(u.n*z.R)*_ = _
      ring
  rwa [he]

theorem input : Input (leading w) z.env top (masked u.d u.s) := by
  refine ⟨h.hk,?_⟩
  intro i hi
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp valid i (List.mem_range.mpr hi))).1).1
  change AtValue w _ (Packed.val z.env (Lift.packed (slot i).hi)) ∧
    Packed.val z.env Pair.zeroP = 0
  rw [Lift.packed_eval _ hh,Pair.val_zero]
  refine ⟨?_,rfl⟩
  apply z.slots h.hs.2.1 (rel := fun x a _ _ => AtValue w x a)
    (AtValue.fixed w) _ h.p_slot h.y_slot i hi
  change AtValue w u.x (((-1:ℤ):ℂ)*(z.j*u.n))
  convert h.hx using 1
  push_cast
  ring

theorem checked {k a : ℤ} {row : Cert.CPoly} {target : Form}
    (ht : testTop k row a leadRules target = true)
    (he : Cert.eval (masked u.d u.s) row = 0) : target.val z.env = 0 := by
  have hb : z.Assumptions := ⟨h.hj,h.hs.1.1,h.hs.1.2.1⟩
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp ht
  exact hb.result (h.input.both (d := k) hv he).1 (Params.lead_rules h.hs) hc

theorem rows : topQ.val z.env = 0 ∧ z.t*topC.val z.env = 0 ∧ topM.val z.env = 0 := by
  have hq := h.checked leadQ (eqQ _)
  have hc := h.checked leadC (eqC _)
  have hm := h.checked leadM (eqM _)
  simp only [Form.prod,Form.val,Form.sq,show n.val z.env = u.n from rfl,
    show t.val z.env = z.t from rfl] at hq hc hm
  have hn : ((-6:ℤ):ℂ)*(u.n*u.n) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero u.nn u.nn)
  rw [← mul_assoc] at hq hc hm
  exact ⟨(mul_eq_zero.mp hq).resolve_left hn,(mul_eq_zero.mp hc).resolve_left hn,
    (mul_eq_zero.mp hm).resolve_left hn⟩

omit h in
private theorem solve {R t : ℂ}
    (hq : 4*R*t^2+R-t^2+1 = 0)
    (hc : t*(9*R^2+74*R*t^2+5*R-20*t^2+22) = 0)
    (hm : 96*R^2*t^4+102*R^2*t^2+6*R^2+804*R*t^4+76*R*t^2+R-
      200*t^4+265*t^2-21 = 0) : R = 2/3 ∧ t^2 = -1 := by
  have ht : t ≠ 0 := by
    intro he
    rw [he] at hq hm
    have hr : R = -1 := by linear_combination hq
    rw [hr] at hm
    norm_num at hm
  have hf := (mul_eq_zero.mp hc).resolve_left ht
  have he : (R-1)*(3*R-2)*(12*R-1) = 0 := by
    linear_combination (4*R-1)*hf - (74*R-20)*hq
  rcases mul_eq_zero.mp he with he | he
  · rcases mul_eq_zero.mp he with he | he
    · rw [sub_eq_zero.mp he] at hq hm
      have hh : t^2 = -2/3 := by linear_combination hq/3
      rw [show t^4 = (t^2)^2 by ring,hh] at hm
      norm_num at hm
    · have hr : R = 2/3 := by linear_combination he/3
      rw [hr] at hq
      exact ⟨hr,by linear_combination 3*hq/5⟩
  · have hr : R = 1/12 := by linear_combination he/12
    rw [hr] at hq hm
    have hh : t^2 = 13/8 := by linear_combination -3*hq/2
    rw [show t^4 = (t^2)^2 by ring,hh] at hm
    norm_num at hm

theorem fixed : z.R = 2/3 ∧ z.t^2 = -1 := by
  obtain ⟨hq,hc,hm⟩ := h.rows
  simp only [topM,Form.sum,Form.prod,Form.val,hq,mul_zero,zero_add] at hm
  simp only [topQ,topC,Form.sum,Form.prod,Form.val,Form.sq,neg,
    show R.val z.env = z.R from rfl,show t.val z.env = z.t from rfl] at hq hc hm
  push_cast at hq hc hm
  apply solve
  · linear_combination hq
  · linear_combination hc
  · linear_combination hm

end Lead

end

end QS.ClockCurve.Curve.SpinJet
