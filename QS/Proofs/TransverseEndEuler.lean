module

public import QS.Proofs.TransverseEndScaled
public import QS.Proofs.TransverseEndRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The derivative of a trial jet and of its discrepancy at any rational loss below five. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {z : Jet F} {s : Scale o z.K E} {J t : F} {Y Z : E} {p q : Series4}
variable {j : ℚ} {w : Window s t j Z}

theorem Series4.mem (p : Series4) (g : t ∈ z.curve J) : p.val t ∈ z.curve J := by
  unfold val
  repeat' first | apply add_mem | apply mul_mem | apply pow_mem |
    exact (z.curve J).algebraMap_mem _ | exact g

theorem Series4.dval (p : Series4) (h : Flow z) :
    t * z.D (p.val t) = z.D t * p.euler.val t := by
  simp only [val,euler,h.der.add,h.der.mul,h.der.const,h.der.pow,Nat.cast_ofNat,
    Nat.cast_one,Nat.cast_zero,zero_add,zero_mul,map_mul,map_zero,map_ofNat]
  ring

theorem Flow.eulerPow (h : Flow z) (t : F) (n : ℕ) :
    t*z.D (t^n) = n*t^n*z.D t := by
  induction n with
  | zero => simp [h.der.one]
  | succ n ih =>
    rw [pow_succ,h.der.mul,Nat.cast_succ]
    linear_combination t*ih

def Series4.step (p q : Series4) (n : ℕ) :=
  q.prod (p.euler.plus ((Series4.pure n).prod p).neg)

theorem Window.Scaled.diff {n : ℕ} (d : EndJet z s J 1 Y) (f : w.Scaled x (n:ℤ) p A)
    (mem : x ∈ z.curve J) (u : t ∈ z.curve J) (v : Z*Y=1)
    (g : w.Fits (z.D t) q 0) (e : q.a = -1) :
    w.Scaled (z.D x) ((n:ℤ)+1) (p.step q n) (((n:E)-(j:E))*A) := by
  have b : w.Fits (t^n*x) p A := by simpa only [Scaled,zpow_natCast] using f
  have l : s.Top (t^n*x-p.val t) (-j) A := b
  have h := d.flow
  have i := d.diff (sub_mem (mul_mem (pow_mem u n) mem) (p.mem u)) l
  have k := (w.param.mul i).change (show -1+(-j+1) = -j by ring)
  have a : w.Fits (t*z.D (t^n*x-p.val t)) (.pure 0) (-(j:E)*A) := by
    unfold Fits
    simp only [Series4.val,Series4.pure,map_zero,zero_mul,add_zero,sub_zero]
    apply k.trans
    push_cast
    linear_combination -(j:E)*A*v
  have c : w.Fits (n:F) (.pure n) 0 := by simpa only [map_natCast] using w.constant n
  have r := a.add (g.mul ((w.exactVal p.euler).add (c.mul b).neg))
  have i' : t*z.D (t^n*x-p.val t) + z.D t*(p.euler.val t + -((n:F)*(t^n*x))) =
      t^((n:ℤ)+1)*z.D x := by
    rw [h.der.sub,h.der.mul,zpow_add₀ w.tn,zpow_natCast,zpow_one]
    linear_combination x*(h.eulerPow t n) - p.dval h
  rw [i'] at r
  apply r.trans
  · simp only [Series4.plus,Series4.pure,Series4.step,zero_add]
  simp only [e,map_neg,map_one,Series4.pure,map_natCast]
  ring

end

end QS.RankTransverse.V
