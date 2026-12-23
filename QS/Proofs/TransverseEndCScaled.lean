module

public import QS.Proofs.TransverseEndCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Lift

/-! Operations and differentiation in the complex reciprocal-tilt chart. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J t : F} {l : ℚ} {Z : E} {p q : Cube}
variable {n m : ℤ}
namespace CWindow

variable (w : CWindow z s J t l Z)

def Scaled (w : CWindow z s J t l Z) (x : F) (n : ℤ) (p : Cube) (A : E) : Prop :=
  w.Fits (t^n*x) p A

theorem const (r : ℝ) : w.Scaled (algebraMap ℝ F r) 0 (.pure (r:ℂ)) 0 := by
  simpa only [Scaled,zpow_zero,one_mul,w.cc.re] using w.constant (r:ℂ)

theorem number (i : ℕ) [i.AtLeastTwo] :
    w.Scaled (OfNat.ofNat i) 0 (.pure (OfNat.ofNat i)) 0 := by
  simpa only [Scaled,zpow_zero,one_mul,map_ofNat] using w.constant (OfNat.ofNat i)

theorem one : w.Scaled 1 0 (.pure 1) 0 := by simpa only [Scaled,zpow_zero,one_mul,map_one] using w.constant 1

theorem drop (h : s.Top x a A) (e : a < (n:ℚ)-l) (nn : 0 ≤ n) :
    w.Scaled x n (.pure 0) 0 := by
  lift n to ℕ using nn
  unfold Scaled Fits
  simp only [Cube.pure,Cube.val,map_zero,zero_mul,add_zero,sub_zero,zpow_natCast]
  exact ((w.param.pow n).mul h).raise (by push_cast at *;linarith)

namespace Scaled

variable {w : CWindow z s J t l Z}

theorem add (f : w.Scaled x n p A) (g : w.Scaled y n q B) :
    w.Scaled (x+y) n (p.plus q) (A+B) := by
  unfold Scaled at *
  rw [mul_add]
  exact f.add g

theorem neg (f : w.Scaled x n p A) : w.Scaled (-x) n p.neg (-A) := by
  unfold Scaled at *
  rw [mul_neg]
  exact f.neg

theorem mul (f : w.Scaled x n p A) (g : w.Scaled y m q B) :
    w.Scaled (x*y) (n+m) (p.prod q) (A*w.cc.res q.a+w.cc.res p.a*B) := by
  unfold Scaled at *
  rw [zpow_add₀ w.tn,mul_mul_mul_comm]
  exact f.mul g

theorem higher (f : w.Scaled x n p A) : w.Scaled x (n+1) (Cube.var.prod p) 0 := by
  unfold Scaled at *
  rw [zpow_add₀ w.tn,zpow_one,mul_comm (t^n),mul_assoc]
  simpa only [Cube.var,map_zero,zero_mul,add_zero] using w.point.mul f

theorem square (f : w.Scaled x n p A) :
    w.Scaled (x^2) (n+n) (p.prod p) (A*w.cc.res p.a+w.cc.res p.a*A) := by
  rw [sq];exact f.mul f

theorem more {l : ℕ} (f : w.Scaled (x^l) n p A) (g : w.Scaled x m q B) :
    w.Scaled (x^(l+1)) (n+m) (p.prod q) (A*w.cc.res q.a+w.cc.res p.a*B) := by
  rw [pow_succ];exact f.mul g

theorem congr (f : w.Scaled x n p A) (h : n=m) (i : p=q) (e : A=B) :
    w.Scaled x m q B := h ▸ i ▸ e ▸ f

theorem change (f : w.Scaled x n p A) (h : n=m) : w.Scaled x m p A := h ▸ f

theorem coeff (f : w.Scaled x n p A) (e : x = 0) (i : p = .pure 0) : A = 0 := by
  have d : s.Top (t^n*x-p.val w.cc.coef t) (-l) A := f
  exact d.vanishes (by simp [e,i,Cube.pure,Cube.val])

end Scaled

variable {w : CWindow z s J t l Z} {Y : E}

theorem Scaled.diff {n : ℕ} (d : EndJet z s J 1 Y) (f : w.Scaled x (n:ℤ) p A)
    (mem : x ∈ z.curve J) (u : t ∈ z.curve J) (v : Z*Y=1)
    (g : w.Fits (z.D t) q 0) (e : q.a = -1) :
    w.Scaled (z.D x) ((n:ℤ)+1) (p.step q n) (((n:E)-(l:E))*A) := by
  have b : w.Fits (t^n*x) p A := by simpa only [Scaled,zpow_natCast] using f
  have ll : s.Top (t^n*x-p.val w.cc.coef t) (-l) A := b
  have h := d.flow
  have i := d.diff (sub_mem (mul_mem (pow_mem u n) mem) (p.mem w.cc u)) ll
  have k := (w.param.mul i).change (show -1+(-l+1) = -l by ring)
  have a : w.Fits (t*z.D (t^n*x-p.val w.cc.coef t)) (.pure 0) (-(l:E)*A) := by
    unfold Fits
    simp only [Cube.val,Cube.pure,map_zero,zero_mul,add_zero,sub_zero]
    apply k.trans
    push_cast
    linear_combination -(l:E)*A*v
  have c : w.Fits (n:F) (.pure n) 0 := by simpa only [map_natCast] using w.constant (n:ℂ)
  have r := a.add (g.mul ((w.exactVal p.euler).add (c.mul b).neg))
  have i' : t*z.D (t^n*x-p.val w.cc.coef t) + z.D t*(p.euler.val w.cc.coef t + -((n:F)*(t^n*x))) =
      t^((n:ℤ)+1)*z.D x := by
    rw [h.der.sub,h.der.mul,zpow_add₀ w.tn,zpow_natCast,zpow_one]
    linear_combination x*(h.eulerPow t n) - p.dval w.cc h
  rw [i'] at r
  apply r.trans
  · simp only [Cube.plus,Cube.pure,Cube.step,zero_add]
  simp only [e,map_neg,map_one,Cube.pure,map_natCast]
  ring

end CWindow

end

end QS.RankTransverse.V
