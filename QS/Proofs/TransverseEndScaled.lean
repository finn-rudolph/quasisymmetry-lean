module

public import QS.Proofs.TransverseEndSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Lift

/-! Normalize a quantity of weight n by multiplying it by the nth power of the reciprocal tilt. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {s : Scale o K E} {t : F} {j : ℚ} {Z : E} {p q : Series4}
variable {n m : ℤ}

namespace Window

variable (w : Window s t j Z)

def Scaled (w : Window s t j Z) (x : F) (n : ℤ) (p : Series4) (A : E) : Prop :=
  w.Fits (t^n*x) p A

theorem const (r : ℝ) : w.Scaled (algebraMap ℝ F r) 0 (.pure r) 0 := by
  simpa only [Scaled,zpow_zero,one_mul] using w.constant r

theorem number (i : ℕ) [i.AtLeastTwo] :
    w.Scaled (OfNat.ofNat i) 0 (.pure (OfNat.ofNat i)) 0 := by
  simpa only [map_ofNat] using w.const (OfNat.ofNat i)

theorem one : w.Scaled 1 0 (.pure 1) 0 := by simpa only [map_one] using w.const 1

theorem drop (h : s.Top x a A) (e : a < (n:ℚ)-j) (nn : 0 ≤ n) :
    w.Scaled x n (.pure 0) 0 := by
  lift n to ℕ using nn
  unfold Scaled Fits
  simp only [Series4.pure,Series4.val,map_zero,zero_mul,add_zero,sub_zero,zpow_natCast]
  exact ((w.param.pow n).mul h).raise (by push_cast at *;linarith)

namespace Scaled

variable {w : Window s t j Z}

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
    w.Scaled (x*y) (n+m) (p.prod q) (A*s.real q.a+s.real p.a*B) := by
  unfold Scaled at *
  rw [zpow_add₀ w.tn,mul_mul_mul_comm]
  exact f.mul g

theorem higher (f : w.Scaled x n p A) : w.Scaled x (n+1) (Series4.var.prod p) 0 := by
  unfold Scaled at *
  rw [zpow_add₀ w.tn,zpow_one,mul_comm (t^n),mul_assoc]
  simpa only [Series4.var,map_zero,zero_mul,add_zero] using w.point.mul f

theorem square (f : w.Scaled x n p A) :
    w.Scaled (x^2) (n+n) (p.prod p) (A*s.real p.a+s.real p.a*A) := by
  rw [sq];exact f.mul f

theorem more {l : ℕ} (f : w.Scaled (x^l) n p A) (g : w.Scaled x m q B) :
    w.Scaled (x^(l+1)) (n+m) (p.prod q) (A*s.real q.a+s.real p.a*B) := by
  rw [pow_succ];exact f.mul g

theorem congr (f : w.Scaled x n p A) (h : n=m) (i : p=q) (e : A=B) :
    w.Scaled x m q B := h ▸ i ▸ e ▸ f

theorem change (f : w.Scaled x n p A) (h : n=m) : w.Scaled x m p A := h ▸ f

theorem coeff (f : w.Scaled x n p A) (e : x = 0) (i : p = .pure 0) : A = 0 := by
  have d : s.Top (t^n*x-p.val t) (-j) A := f
  exact d.vanishes (by simp [e,i,Series4.pure,Series4.val])

end Scaled

end Window

end

end QS.RankTransverse.V
