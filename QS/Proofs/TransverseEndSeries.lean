module

public import QS.Proofs.TransverseEndChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Four Taylor coefficients after the constant term. A term with rational loss strictly between zero and five tracks the first possible discrepancy. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

/-- Coefficient list in increasing degree. -/
structure Series4 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Series4

def pure (x : ℝ) : Series4 := ⟨x,0,0,0,0⟩
def var : Series4 := ⟨0,1,0,0,0⟩
def plus (u v : Series4) : Series4 :=
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e⟩
def neg (u : Series4) : Series4 := ⟨-u.a,-u.b,-u.c,-u.d,-u.e⟩
def prod (u v : Series4) : Series4 :=
  ⟨u.a*v.a,u.a*v.b+u.b*v.a,u.a*v.c+u.b*v.b+u.c*v.a,
   u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a,u.a*v.e+u.b*v.d+u.c*v.c+u.d*v.b+u.e*v.a⟩
def euler (u : Series4) : Series4 := ⟨0,u.b,2*u.c,3*u.d,4*u.e⟩
def val (u : Series4) (x : F) : F :=
  algebraMap ℝ F u.a + algebraMap ℝ F u.b*x + algebraMap ℝ F u.c*x^2 +
    algebraMap ℝ F u.d*x^3 + algebraMap ℝ F u.e*x^4

variable {s : Scale o K E} {t : F} {Z : E}

theorem top (u : Series4) (g : s.Top t (-1) Z) : s.Top (u.val t) 0 (s.real u.a) := by
  have r (j : ℕ) (p : 0 < j) (a : ℝ) : s.Top (algebraMap ℝ F a*t^j) 0 0 :=
    ((s.const a).mul (g.pow j)).raise (by
      have : (0:ℚ) < j := by exact_mod_cast p
      linarith)
  have h := ((((s.const u.a).add (r 1 (by decide) u.b)).add (r 2 (by decide) u.c)).add
    (r 3 (by decide) u.d)).add (r 4 (by decide) u.e)
  simpa only [val,pow_one,add_zero] using h

set_option maxHeartbeats 900000 in -- collect the four terms discarded by truncated multiplication
theorem tail (u v : Series4) (g : s.Top t (-1) Z) (l : a < 5) :
    s.Top (u.val t*v.val t-(u.prod v).val t) (-a) 0 := by
  let w : Series4 :=
    ⟨u.b*v.e+u.c*v.d+u.d*v.c+u.e*v.b,u.c*v.e+u.d*v.d+u.e*v.c,u.d*v.e+u.e*v.d,u.e*v.e,0⟩
  have e : u.val t*v.val t-(u.prod v).val t = t^5*w.val t := by
    simp only [val,w,prod,map_add,map_mul,map_zero]
    ring
  rw [e]
  exact ((g.pow 5).mul (w.top g)).raise (by push_cast; linarith)

end Series4

/-- A choice of reciprocal tilt, and an exponent for a possible
difference from the prescribed expansion. -/
structure Window (s : Scale o K E) (t : F) (j : ℚ) (Z : E) : Prop where
  param : s.Top t (-1) Z
  nz : Z ≠ 0
  pos : 0 < j
  lim : j < 5

variable {s : Scale o K E} {t : F} {j : ℚ} {Z : E} {p q : Series4}

namespace Window
variable (w : Window s t j Z)

def Fits (_ : Window s t j Z) (x : F) (p : Series4) (A : E) : Prop :=
  s.Top (x-p.val t) (-j) A

theorem exactVal (p : Series4) : w.Fits (p.val t) p 0 := by
  unfold Fits
  rw [sub_self]
  exact s.zero _

theorem constant (r : ℝ) : w.Fits (algebraMap ℝ F r) (.pure r) 0 := by
  simpa only [Series4.val,Series4.pure,map_zero,zero_mul,add_zero] using w.exactVal (.pure r)

theorem point : w.Fits t .var 0 := by
  simpa only [Series4.val,Series4.var,map_zero,map_one,one_mul,zero_mul,add_zero,zero_add]
    using w.exactVal .var

include w in
theorem tn : t ≠ 0 := (w.param.exactOrder w.nz).1

namespace Fits
variable {w : Window s t j Z}

theorem head (f : w.Fits x p A) : s.Top x 0 (s.real p.a) := by
  have d : s.Top (x-p.val t) (-j) A := f
  simpa only [sub_add_cancel,zero_add] using (d.raise (b := 0) (neg_neg_of_pos w.pos)).add (p.top w.param)

theorem add (f : w.Fits x p A) (g : w.Fits y q B) : w.Fits (x+y) (p.plus q) (A+B) := by
  unfold Fits at *
  have e : x+y-(p.plus q).val t = (x-p.val t)+(y-q.val t) := by
    simp only [Series4.val,Series4.plus,map_add];ring
  rw [e]
  exact f.add g

theorem neg (f : w.Fits x p A) : w.Fits (-x) p.neg (-A) := by
  unfold Fits at *
  have e : -x-p.neg.val t = -(x-p.val t) := by simp only [Series4.val,Series4.neg,map_neg];ring
  rw [e]
  exact f.neg

theorem mul (f : w.Fits x p A) (g : w.Fits y q B) :
    w.Fits (x*y) (p.prod q) (A*s.real q.a+s.real p.a*B) := by
  have y0 := g.head
  unfold Fits at *
  have e : x*y-(p.prod q).val t = (x-p.val t)*y+p.val t*(y-q.val t)+
      (p.val t*q.val t-(p.prod q).val t) := by ring
  rw [e]
  have a := ((f.mul y0).change (add_zero _)).add (((p.top w.param).mul g).change (zero_add _))
  simpa only [add_zero] using a.add (p.tail q w.param w.lim)

theorem trans (f : w.Fits x p A) (i : p = q) (e : A = B) : w.Fits x q B :=
  i ▸ e ▸ f

theorem compare (f : w.Fits x p A) (g : w.Fits y p B) (e : x = y) : A = B := by
  subst y
  exact Scale.Top.unique f g

end Fits
end Window

end

end QS.RankTransverse.V
