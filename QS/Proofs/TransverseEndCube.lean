module

public import QS.Proofs.TransverseEndComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Degree-three expansions in reciprocal tilt with complex coefficients. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

structure Cube where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

namespace Cube

def pure (x : ℂ) : Cube := ⟨x,0,0,0⟩
def var : Cube := ⟨0,1,0,0⟩
def plus (p q : Cube) : Cube := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def neg (p : Cube) : Cube := ⟨-p.a,-p.b,-p.c,-p.d⟩
def prod (p q : Cube) : Cube :=
  ⟨p.a*q.a,p.a*q.b+p.b*q.a,p.a*q.c+p.b*q.b+p.c*q.a,
   p.a*q.d+p.b*q.c+p.c*q.b+p.d*q.a⟩
def euler (p : Cube) : Cube := ⟨0,p.b,2*p.c,3*p.d⟩
def val (p : Cube) (f : ℂ →+* F) (x : F) : F :=
  f p.a + f p.b*x + f p.c*x^2 + f p.d*x^3

variable {z : Jet F} {s : Scale o z.K E} {J t : F} {l : ℚ} {Z : E} {p q : Cube}
variable {n m : ℤ}

variable (w : ComplexChart z s J)

theorem top (p : Cube) (g : s.Top t (-1) Z) : s.Top (p.val w.coef t) 0 (w.res p.a) := by
  have r (j : ℕ) (p : 0 < j) (a : ℂ) : s.Top (w.coef a*t^j) 0 0 :=
    ((w.top a).mul (g.pow j)).raise (by
      have : (0:ℚ) < j := by exact_mod_cast p
      linarith)
  have h := (((w.top p.a).add (r 1 (by decide) p.b)).add (r 2 (by decide) p.c)).add
    (r 3 (by decide) p.d)
  simpa only [val,pow_one,add_zero] using h

set_option maxHeartbeats 800000 in -- the terms of degree at least four in a product of cubics
theorem tail (p q : Cube) (g : s.Top t (-1) Z) (u : l < 4) :
    s.Top (p.val w.coef t*q.val w.coef t-(p.prod q).val w.coef t) (-l) 0 := by
  let v : Cube := ⟨p.b*q.d+p.c*q.c+p.d*q.b,p.c*q.d+p.d*q.c,p.d*q.d,0⟩
  have e : p.val w.coef t*q.val w.coef t-(p.prod q).val w.coef t =
      t^4*v.val w.coef t := by
    simp only [val,v,prod,map_add,map_mul,map_zero]
    ring
  rw [e]
  exact ((g.pow 4).mul (v.top w g)).raise (by push_cast; linarith)

theorem mem (p : Cube) (g : t ∈ z.curve J) : p.val w.coef t ∈ z.curve J := by
  unfold val
  repeat' first | apply add_mem | apply mul_mem | apply pow_mem | exact w.mem _ | exact g

theorem dval (p : Cube) (h : Flow z) :
    t * z.D (p.val w.coef t) = z.D t * p.euler.val w.coef t := by
  simp only [val,euler,h.der.add,h.der.mul,w.diff,h.der.pow,Nat.cast_ofNat,
    Nat.cast_one,Nat.cast_zero,zero_add,zero_mul,map_mul,map_zero,map_ofNat]
  ring

def step (p q : Cube) (n : ℕ) :=
  q.prod (p.euler.plus ((Cube.pure n).prod p).neg)

end Cube

structure CWindow (z : Jet F) (s : Scale o z.K E) (J t : F) (l : ℚ) (Z : E) where
  cc : ComplexChart z s J
  param : s.Top t (-1) Z
  nz : Z ≠ 0
  pos : 0 < l
  lim : l < 4

variable {z : Jet F} {s : Scale o z.K E} {J t : F} {l : ℚ} {Z : E} {p q : Cube}
variable {n m : ℤ}

namespace CWindow
variable (w : CWindow z s J t l Z)

def Fits (w : CWindow z s J t l Z) (x : F) (p : Cube) (A : E) : Prop :=
  s.Top (x-p.val w.cc.coef t) (-l) A

theorem exactVal (p : Cube) : w.Fits (p.val w.cc.coef t) p 0 := by
  unfold Fits
  rw [sub_self]
  exact s.zero _

theorem constant (r : ℂ) : w.Fits (w.cc.coef r) (.pure r) 0 := by
  simpa only [Cube.val,Cube.pure,map_zero,zero_mul,add_zero] using w.exactVal (.pure r)

theorem point : w.Fits t .var 0 := by
  simpa only [Cube.val,Cube.var,map_zero,map_one,one_mul,zero_mul,add_zero,zero_add]
    using w.exactVal .var

include w in
theorem tn : t ≠ 0 := (w.param.exactOrder w.nz).1

namespace Fits
variable {w : CWindow z s J t l Z}

theorem head (f : w.Fits x p A) : s.Top x 0 (w.cc.res p.a) := by
  have d : s.Top (x-p.val w.cc.coef t) (-l) A := f
  simpa only [sub_add_cancel,zero_add] using
    (d.raise (b := 0) (neg_neg_of_pos w.pos)).add (p.top w.cc w.param)

theorem add (f : w.Fits x p A) (g : w.Fits y q B) : w.Fits (x+y) (p.plus q) (A+B) := by
  unfold Fits at *
  have e : x+y-(p.plus q).val w.cc.coef t =
      (x-p.val w.cc.coef t)+(y-q.val w.cc.coef t) := by
    simp only [Cube.val,Cube.plus,map_add];ring
  rw [e]
  exact f.add g

theorem neg (f : w.Fits x p A) : w.Fits (-x) p.neg (-A) := by
  unfold Fits at *
  have e : -x-p.neg.val w.cc.coef t = -(x-p.val w.cc.coef t) := by
    simp only [Cube.val,Cube.neg,map_neg];ring
  rw [e]
  exact f.neg

theorem mul (f : w.Fits x p A) (g : w.Fits y q B) :
    w.Fits (x*y) (p.prod q) (A*w.cc.res q.a+w.cc.res p.a*B) := by
  have y0 := g.head
  unfold Fits at *
  have e : x*y-(p.prod q).val w.cc.coef t =
      (x-p.val w.cc.coef t)*y+p.val w.cc.coef t*(y-q.val w.cc.coef t)+
      (p.val w.cc.coef t*q.val w.cc.coef t-(p.prod q).val w.cc.coef t) := by ring
  rw [e]
  have a := ((f.mul y0).change (add_zero _)).add (((p.top w.cc w.param).mul g).change (zero_add _))
  simpa only [add_zero] using a.add (p.tail w.cc q w.param w.lim)

theorem trans (f : w.Fits x p A) (i : p = q) (e : A = B) : w.Fits x q B :=
  i ▸ e ▸ f

theorem compare (f : w.Fits x p A) (g : w.Fits y p B) (e : x = y) : A = B := by
  subst y
  exact Scale.Top.unique f g

end Fits
end CWindow

end

end QS.RankTransverse.V
