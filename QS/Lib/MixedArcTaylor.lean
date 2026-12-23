module

public import QS.Lib.MixedArcGerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Taylor expansions with one additional term linear in the unknown deviations.
The valuation need not be discrete. Only strict bounds on remainders are used. -/

@[expose] public section

namespace QS.MixedArc

open QS.MomentField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]

namespace Germ

variable {p : Germ K} {a b c d : K} {n m : ℚ}

variable {θ r : ℚ} {t x y A B C E F H J z w : K}


structure Range (p : Germ K) (t : K) (θ r : ℚ) : Prop where
  ht : p.Term θ t
  pos : 0 < r
  le : r ≤ 3*θ

theorem Range.th (ht : p.Range t θ r) : 0 < θ := by linarith [ht.pos,ht.le]
theorem Range.reg (ht : p.Range t θ r) : p.Reg t := ht.ht.mono ht.th.le

def approx (t A B C E z : K) : K := A + B*t + C*t^2 + E*t^3 + z

structure Taylor (p : Germ K) (t : K) (θ r : ℚ) (x A B C E z : K) : Prop where
  scale : p.Range t θ r
  c0 : p.Reg A
  c1 : p.Reg B
  c2 : p.Reg C
  c3 : p.Reg E
  lin : p.Term r z
  err : p.Err r (x-approx t A B C E z)

variable {D : K}

theorem Taylor.main (h : p.Taylor t θ r x A B C D z) : p.Reg (approx t A B C D z) :=
  (((h.c0.add (h.c1.prod h.scale.reg)).add (h.c2.prod (h.scale.reg.power 2))).add
    (h.c3.prod (h.scale.reg.power 3))).add (h.lin.mono h.scale.pos.le)

theorem Taylor.reg (h : p.Taylor t θ r x A B C D z) : p.Reg x := by
  simpa only [sub_add_cancel] using (h.err.term.mono h.scale.pos.le).add h.main

theorem Taylor.add (h : p.Taylor t θ r x A B C D z) (g : p.Taylor t θ r y E F H J w) :
    p.Taylor t θ r (x+y) (A+E) (B+F) (C+H) (D+J) (z+w) := by
  refine ⟨h.scale,h.c0.add g.c0,h.c1.add g.c1,h.c2.add g.c2,h.c3.add g.c3,h.lin.add g.lin,?_⟩
  convert h.err.add g.err using 1
  unfold approx
  ring

theorem Taylor.neg (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (-x) (-A) (-B) (-C) (-D) (-z) := by
  refine ⟨h.scale,h.c0.neg,h.c1.neg,h.c2.neg,h.c3.neg,h.lin.neg,?_⟩
  convert h.err.neg using 1
  unfold approx
  ring

theorem Taylor.mul (h : p.Taylor t θ r x A B C D z) (g : p.Taylor t θ r y E F H J w) :
    p.Taylor t θ r (x*y) (A*E) (A*F+B*E) (A*H+B*F+C*E) (A*J+B*H+C*F+D*E) (A*w+E*z) := by
  refine ⟨h.scale,h.c0.prod g.c0,(h.c0.prod g.c1).add (h.c1.prod g.c0),
    ((h.c0.prod g.c2).add (h.c1.prod g.c1)).add (h.c2.prod g.c0),
    (((h.c0.prod g.c3).add (h.c1.prod g.c2)).add (h.c2.prod g.c1)).add (h.c3.prod g.c0),
    (h.c0.smul g.lin).add (g.c0.smul h.lin),?_⟩
  have ht := h.scale.reg
  have h4 := (((h.c1.prod g.c3).add (h.c2.prod g.c2)).add (h.c3.prod g.c1))
  have h5 := ((h.c2.prod g.c3).add (h.c3.prod g.c2)).prod ht
  have h6 := (h.c3.prod g.c3).prod (ht.power 2)
  have h7 := ((h.scale.ht.pow 4).small (m := r) (by push_cast; linarith [h.scale.th,h.scale.le])).prod
    ((h4.add h5).add h6)
  have h8 := ((g.lin.mul h.scale.ht).small (m := r) (by linarith [h.scale.th])).prod
    ((h.c1.add (h.c2.prod ht)).add (h.c3.prod (ht.power 2)))
  have h9 := ((h.lin.mul h.scale.ht).small (m := r) (by linarith [h.scale.th])).prod
    ((g.c1.add (g.c2.prod ht)).add (g.c3.prod (ht.power 2)))
  have h10 := (h.lin.mul g.lin).small (m := r) (by linarith [h.scale.pos])
  convert (((((h.err.prod g.reg).add (g.err.prod h.main)).add h7).add h8).add h9).add h10 using 1
  unfold approx
  ring

theorem Range.const (h : p.Range t θ r) (ha : p.Reg a) : p.Taylor t θ r a a 0 0 0 0 :=
  ⟨h,ha,(p.zero _).term,(p.zero _).term,(p.zero _).term,(p.zero _).term,
    by simp only [approx,zero_mul,add_zero,sub_self]; exact p.zero _⟩

theorem Range.arg (h : p.Range t θ r) : p.Taylor t θ r t 0 1 0 0 0 :=
  ⟨h,(p.zero _).term,p.one,(p.zero _).term,(p.zero _).term,(p.zero _).term,
    by simp only [approx,one_mul,zero_mul,zero_add,add_zero,sub_self]; exact p.zero _⟩

theorem Taylor.congr (h : p.Taylor t θ r x A B C D z)
    (ha : A = a) (hb : B = b) (hc : C = c) (hd : D = d) (hz : z = w) :
    p.Taylor t θ r x a b c d w := by subst a b c d w; exact h

theorem Taylor.first (h : p.Taylor t θ r x A B C D z) : p.Van (x-A) := by
  have he := h.err.mono h.scale.pos.le
  have ht := h.scale.ht
  have h1 := (ht.small h.scale.th).prod h.c1
  have h2 := ((ht.pow 2).small (m := 0) (by push_cast; linarith [h.scale.th])).prod h.c2
  have h3 := ((ht.pow 3).small (m := 0) (by push_cast; linarith [h.scale.th])).prod h.c3
  convert (((he.add h1).add h2).add h3).add (h.lin.small h.scale.pos) using 1
  unfold approx
  ring


theorem Taylor.smul (h : p.Taylor t θ r x A B C D z) (ha : p.Reg a) :
    p.Taylor t θ r (a*x) (a*A) (a*B) (a*C) (a*D) (a*z) := by
  apply ((h.scale.const ha).mul h).congr <;> ring

theorem Taylor.shift (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (t*x) 0 A B C 0 := by
  apply (h.scale.arg.mul h).congr <;> ring

theorem Taylor.shift₂ (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (t^2*x) 0 0 A B 0 := by
  rw [sq,mul_assoc]; exact h.shift.shift

theorem Taylor.shift₃ (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (t^3*x) 0 0 0 A 0 := by
  rw [pow_succ',mul_assoc]; exact h.shift₂.shift

theorem Taylor.shift₄ (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (t^4*x) 0 0 0 0 0 := by
  rw [pow_succ',mul_assoc]; exact h.shift₃.shift

theorem Taylor.sq (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (x^2) (A^2) (2*A*B) (2*A*C+B^2) (2*A*D+2*B*C) (2*A*z) := by
  rw [pow_two x]
  apply (h.mul h).congr <;> ring

theorem Taylor.cube (h : p.Taylor t θ r x A B C D z) :
    p.Taylor t θ r (x^3) (A^3) (3*A^2*B) (3*A^2*C+3*A*B^2)
      (3*A^2*D+6*A*B*C+B^3) (3*A^2*z) := by
  rw [pow_succ]
  apply (h.sq.mul h).congr <;> ring

theorem Taylor.out (h : p.Taylor t θ r x A B C D z) (he : x = y) :
    p.Taylor t θ r y A B C D z := he ▸ h

theorem Range.cut (h : p.Range t θ r) {n : ℕ} (hn : r < n*θ) (ha : p.Reg a) :
    p.Err r (a*t^n) := ((h.ht.pow n).small hn).smul ha

theorem Range.top (h : p.Range t θ r) {n : ℕ} (hn : r ≤ n*θ) (ha : p.Van a) :
    p.Err r (a*t^n) := (ha.mul (h.ht.pow n)).mono (by rw [zero_add]; exact hn)

theorem Range.deviation (h : p.Range t θ r) (ha : p.Reg a) (hb : p.Reg b)
    (hc : p.Reg c) (hx : p.Term r (x-(a+b*t+c*t^2))) :
    p.Taylor t θ r x a b c 0 (x-(a+b*t+c*t^2)) := by
  refine ⟨h,ha,hb,hc,(p.zero _).term,hx,?_⟩
  convert p.zero r using 1
  unfold approx
  ring

end Germ

end
end QS.MixedArc
