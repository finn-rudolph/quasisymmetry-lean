module

public import QS.Lib.ClockEndBalanceFifthSlots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! With H the first amplitude the packed equations give
2U−5V = 375H² and 4U = −705H² in the fixed clock. These differ
from the curvature coordinate by the reparametrization of the
first variation. The residual in M is −12·224 n² H². -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift.Fifth.Args

open ActiveClock Triple

variable (v : Args) {w : EndPlace v.z.u} {s : Square w}

open Packed in
theorem elem (j : Rule) (hj : j ∈ elementary) : j.Holds v.env := by
  have he : j = rn ∨ j = rj := by simpa [elementary] using hj
  rcases he with rfl | rfl
  · change Gives v.env (const 1) (((1:ℤ):ℂ)*(v.z.u.n*(v.z.u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ v.z.u.nn,mul_one]
    exact num v.env 1
  · change Gives v.env (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using num v.env (-1)

open Form in
theorem rule_b (ht : v.z.t^2 = v.z.u.g) : rb.Holds v.env := by
  have hg : g.val v.env = v.z.u.g := (pow_two _).symm.trans ht
  unfold Packed.Rule.Holds rb
  convert embed v.env
    (sum [times (num 2) (Form.v 27),num 1,times (num 6) g,prod [num 2,J,Form.v 26]]) using 1
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    sum,prod,Form.val,hg]
  push_cast
  change 2*(v.z.u.d.profiles.b 2 0:ℂ) = 2*(v.z.u.d.profiles.b 0 2:ℂ)+
    (1+(6*v.z.u.g+2*(Complex.I*v.z.u.B)))
  have hh := v.z.u.Δ_eq
  unfold Curve.Δ at hh
  linear_combination -2*hh

theorem holds (ht : v.z.t^2 = v.z.u.g) (hg : v.z.u.g = -1)
    (j : Packed.Rule) (hj : j ∈ rules) : j.Holds v.env := by
  rcases List.mem_append.mp hj with h | h
  swap
  · exact v.elem j h
  have he : j = rd ∨ j = rb ∨ j = rt := by simpa using h
  rcases he with rfl | rfl | rfl
  · change Packed.Gives v.env (asPacked _) (((5:ℤ):ℂ)*((-3*(Complex.I*v.z.u.n)/5)*1))
    convert embed v.env (Form.times (.num (-3)) speed) using 1
    rw [Form.val,Form.val,v.N]
    push_cast
    ring
  · exact v.rule_b ht
  · change Packed.Gives v.env (Packed.const (-1)) (((1:ℤ):ℂ)*(v.z.t*(v.z.t*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,ht,hg]
    simpa only [Int.cast_neg,Int.cast_one] using Packed.num v.env (-1)

open Packed in
theorem checked (ht : v.z.t^2 = v.z.u.g) (hg : v.z.u.g = -1)
    (hi : Inputs s v.env src (jetVars v.z.u.d v.z.u.s)) {d : ℤ} {l : Cert.CPoly} {goal : Form}
    (hh : test d l goal = true) (he : Cert.eval (jetVars v.z.u.d v.z.u.s) l = 0) :
    goal.val v.env = 0 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hh
  have h₁ : Gives v.env (reduceT src d l).low 0 := fun _ => hi.low hv he
  have h₂ := embed v.env goal
  have h₃ := ((num v.env 600).mul h₁).rewriteAll (v.holds ht hg)
  have h₄ := ((num v.env 24).mul h₂).rewriteAll (rs := [] ++ elementary) v.elem
  have heq := h₃.checked h₄ hc
  rw [mul_zero] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left (by norm_num)

open Form in
theorem rows (ht : v.z.t^2 = v.z.u.g) (hg : v.z.u.g = -1)
    (hi : Inputs s v.env src (jetVars v.z.u.d v.z.u.s)) (hh : v.z.L ≠ 0) :
    (224:ℂ) = 0 := by
  have ht' : v.z.t ≠ 0 := by
    intro h
    rw [h,hg] at ht
    norm_num at ht
  have hn : n.val v.env = v.z.u.n := rfl
  have hT : t.val v.env = v.z.t := rfl
  have hL : L.val v.env = v.z.L := rfl
  have hq := v.checked ht hg hi q v.z.u.four_rows.1.q
  have hc := v.checked ht hg hi col v.z.u.four_rows.1.c
  have hm := v.checked ht hg hi m v.z.u.four_rows.1.m
  simp only [prod,Form.sq,val,hn,hT] at hq hc hm
  have hq' : qEq.val v.env = 0 := by
    have hu := v.z.u.nn
    simpa [hu] using hq
  have hc' : cEq.val v.env = 0 := by
    have hu := v.z.u.nn
    simpa [hu,ht'] using hc
  have hm' : mEq.val v.env = 0 := by
    have hu := v.z.u.nn
    simpa [hu] using hm
  simp only [mEq,sum,prod,val,hq',mul_zero,zero_add] at hm'
  simp only [qEq,cEq,Form.sq,sum,val,hL] at hq' hc' hm'
  push_cast at hq' hc' hm'
  apply mul_left_cancel₀ (pow_ne_zero 2 hh)
  linear_combination (-hm' + 1116*hq' + 18*hc')/50

end QS.ClockCurve.Curve.Slice.Lift.Fifth.Args
