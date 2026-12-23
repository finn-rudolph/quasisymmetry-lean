module

public import QS.Lib.ClockProfileRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Polynomial reconstruction with constant divisors in the two profiles.
At order three H replaces Q. At every other order the first row is U²Q. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

structure Pivot (s : Kind) where
  a : s.K
  b : s.K
  c : s.K
  d : s.K

def Kind.pivot (s : Kind) (m : ℕ) : Pivot s :=
  let n : s.K := m
  let g := s.g
  ⟨if m = 3 then -2*(g^2-s.a₀*g) else 2*g*(4*g+1)*(n-3)*n,
   if m = 3 then 2*g^2 else -4*g^2*(n-3)*(2*n-3),
   6*g^2*(16*g*n-74*g+7*n-23)*n,
   -6*g^2*(16*g*n^2-98*g*n+108*g-n^2+n)⟩

namespace Pivot

variable {s : Kind} (p : Pivot s)

def det := p.a*p.d-p.b*p.c
def dz (u v : QS.ClockProfile.P s) :=
  P.mul (P.sub (P.mul (P.con p.b) v) (P.mul (P.con p.d) u)) (P.con (s.recip p.det))
def dy (u v : QS.ClockProfile.P s) :=
  P.mul (P.sub (P.mul (P.con p.c) u) (P.mul (P.con p.a) v)) (P.con (s.recip p.det))

/-- The order bounds concern only the solve, never an input variable. -/
theorem units (s : Kind) {m : ℕ} (hm : 2 ≤ m) (hu : m ≤ 6) :
    (s.pivot m).det * s.recip (s.pivot m).det = 1 := by
  cases s <;> interval_cases m <;> decide +kernel

variable {z : ℂ} (hz : s.Root z) (x : Point) {m : ℕ}

theorem maps (m : ℕ) :
    let M := Jet.pivot (hz.input x) m
    hz.rat (s.pivot m).a = M.a ∧ hz.rat (s.pivot m).b = M.b ∧
    hz.rat (s.pivot m).c = M.c ∧ hz.rat (s.pivot m).d = M.d := by
  by_cases e : m = 3 <;> simp [Jet.pivot,Jet.qp,Jet.qy,Jet.cp,Jet.cy,Kind.pivot,
    Kind.Root.input, e, map_ofNat]

theorem solve (hm : 2 ≤ m) (hu : m ≤ 6) (u v : QS.ClockProfile.P s) :
    let M := Jet.pivot (hz.input x) m
    P.val hz x ((s.pivot m).dz u v) = M.dz (P.val hz x u) (P.val hz x v) ∧
    P.val hz x ((s.pivot m).dy u v) = M.dy (P.val hz x u) (P.val hz x v) := by
  obtain ⟨ha,hb,hc,hd⟩ := maps hz x m
  simp only [dz,dy,P.val_mul,P.val_sub,P.val_con,hz.inverse (units s hm hu)]
  simp only [det,
    map_sub,map_mul,ha,hb,hc,hd,Jet.Matrix2.dz,Jet.Matrix2.dy,
    Jet.Matrix2.determinant,div_eq_mul_inv,and_self]

end Pivot

namespace Kind

open J

variable (s : Kind)

def initial : State s :=
  let line := fun a => add (scalar (P.con (1 : s.K))) (mul (scalar a) indet)
  ⟨line (P.num 2),line s.D,line (P.sub (P.num 2) s.D),line s.D⟩

end Kind

namespace State
variable {s : Kind}

def tilt (t : State s) (m : ℕ) : State s :=
  {t with x := J.bump m t.x (if m = 2 then P.sub s.R (t.x 2) else
    P.mul (P.neg (t.ric m)) (P.con (⟨1/((m : ℚ)-2),0⟩ : s.K)))}

def phase (t : State s) (m : ℕ) : State s :=
  {t with P := J.bump m t.P (P.neg (t.link m))}

def complete (t : State s) (m : ℕ) (u v : QS.ClockProfile.P s) : State s :=
  {t with
    P := J.bump m t.P (P.mul (P.num ↑m) u),
    y := J.bump m t.y v, z := J.bump m t.z u}

def first (t : State s) (m : ℕ) (I : QS.ClockProfile.P s) : QS.ClockProfile.P s :=
  if m = 3 then P.sub (t.H 3) (P.mul s.next s.E)
  else J.mul (J.pow t.U 2) (t.quad I) m

def finish (t : State s) (m : ℕ) (I : QS.ClockProfile.P s) : State s :=
  let u := t.first m I
  let v := t.cub I m
  t.complete m ((s.pivot m).dz u v) ((s.pivot m).dy u v)

def step (t : State s) (m : ℕ) (I : QS.ClockProfile.P s) :=
  ((t.tilt m).phase m).finish m I

end State

namespace Tracks

open J

variable {s : Kind} {z : ℂ} {hz : s.Root z} {x : Point}

theorem initial (hz : s.Root z) (x : Point) :
    Tracks hz x s.initial (Jet.initial (hz.input x)) := by
  refine ⟨Rep.one.add ((Rep.scalar ?_).mul Rep.indet),
    Rep.one.add ((Rep.scalar ?_).mul Rep.indet),Rep.one.add ((Rep.scalar ?_).mul Rep.indet),
    Rep.one.add ((Rep.scalar ?_).mul Rep.indet)⟩
  all_goals simp [Kind.Root.input]

variable {r : State s} {t : Jet.State} (h : Tracks hz x r t) {m : ℕ}
include h

theorem tilt (m : ℕ) : Tracks hz x (r.tilt m) (Jet.tilt (hz.input x) m x.R t) := by
  refine ⟨h.x₁.bump m ?_,h.P,h.y,h.z₁⟩
  split
  · rw [P.val_sub,hz.R,h.x₁ 2]
  · rw [P.val_mul,P.val_neg,P.val_con,h.ric m,hz.scalar]
    push_cast
    ring

theorem phase (m : ℕ) : Tracks hz x (r.phase m) (Jet.phase m t) := by
  refine ⟨h.x₁,h.P.bump m ?_,h.y,h.z₁⟩
  rw [P.val_neg,h.link m]

theorem complete (m : ℕ) {u v : QS.ClockProfile.P s} {a b : ℂ} (ha : P.val hz x u = a)
    (hb : P.val hz x v = b) :
    Tracks hz x (r.complete m u v) (Jet.complete m t a b) := by
  refine ⟨h.x₁,h.P.bump m ?_,h.y.bump m hb,h.z₁.bump m ha⟩
  rw [P.val_mul,P.val_num,Int.cast_natCast,ha]

variable {I : QS.ClockProfile.P s} {a : ℂ} (hi : P.val hz x I = a)
include hi

theorem first (m : ℕ) :
    P.val hz x (r.first m I) = Jet.firstRow (hz.input x) m a t := by
  unfold State.first Jet.firstRow
  split
  · rw [P.val_sub,h.H 3,P.val_mul,hz.next,hz.E]; rfl
  · exact ((h.U.pow 2).mul (h.quad hi)) m

theorem finish (hm : 2 ≤ m) (hu : m ≤ 6) :
    Tracks hz x (r.finish m I) (Jet.finish (hz.input x) m a t) := by
  have he := Pivot.solve hz x hm hu (r.first m I) (r.cub I m)
  rw [h.first hi m,h.cub hi m] at he
  exact h.complete m he.1 he.2

theorem step (hm : 2 ≤ m) (hu : m ≤ 6) :
    Tracks hz x (r.step m I) (Jet.step (hz.input x) m x.R a t) :=
  ((h.tilt m).phase m).finish hi hm hu

end Tracks
end QS.ClockProfile
