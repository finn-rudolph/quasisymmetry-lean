module

public import QS.Lib.ClockProfileInput
import Mathlib.Tactic.Ring

/-! Lift the *same* packed rows as Jet.State to polynomial coefficients.
No table of expanded coefficients is used. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed RowLift
open Polynomial (C X)

structure State (s : Kind) where
  x : J s
  P : J s
  y : J s
  z : J s

namespace State
open J

variable {s : Kind} (r : State s)

def p := sub r.P r.x
def h := mul indet r.z
def dy (q : J s) := add (D q) (mul r.P q)

def ric := add (sub (add (sub (neg (D r.x)) (pow r.x 2)) (scalar (P.con 1)))
  (mul (scalar (P.mul s.F (P.con (s.recip s.g ^ 2)))) (pow r.h 4)))
  (mul (mul (scalar (P.num 2)) r.y) r.h)

def link := sub (add (D r.z) (mul r.P r.z)) r.z

def body := mul (scalar (P.con s.g))
  (sub (sub (add
    (mul (neg (scalar (P.mul s.F (P.con (s.recip s.g))))) (pow (mul r.p r.h) 2))
    (mul (scalar (P.con s.g)) (pow r.y 2)))
    (scalar (P.con s.a₀)))
    (mul (scalar (P.con (s.b₀ * (⟨1/2,0⟩ : s.K))))
      (add (sub (scalar (P.con 1)) (pow r.x 2))
        (mul (scalar (P.mul s.F (P.con (s.recip s.g ^ 2)))) (pow r.h 4)))))

def geom : ℕ → J s
  | 0 => scalar []
  | n+1 => add (geom n) (pow (sub (scalar (P.con 1)) r.z) n)

def U := r.geom 7
def H := mul (pow r.U 2) r.body

def cos (m : ℕ) (u : QS.ClockProfile.P s) := mul (mul (scalar u) (pow r.z m))
  (sub (scalar (P.con 1)) (mul (scalar (P.pow s.E m)) (pow indet (2*m))))

def sin (m : ℕ) (u : QS.ClockProfile.P s) := mul (mul (scalar u) (pow r.z m))
  (add (scalar (P.con 1)) (mul (scalar (P.pow s.E m)) (pow indet (2*m))))

def slot (I : QS.ClockProfile.P s) (i : ℕ) : J s :=
  if i < 4 then scalar (P.con 1) else if i = 4 then neg r.x else
  if i < 12 then D^[i-5] r.p else if i < 19 then r.dy^[i-12] r.y else
  if i = 19 then r.cos 1 s.A else if i = 20 then r.sin 1 s.A else
  if i = 21 then r.cos 2 (P.con s.B) else if i = 22 then r.sin 2 (P.con s.B) else
  if i = 24 then r.cos 3 (P.con s.G) else
  if i = 35 then scalar s.W else if i = 36 then scalar I else if i = 39 then r.h else
  if i = 40 then scalar s.F else if i = 41 then scalar (P.con s.g) else
  if i = 42 then scalar (P.con (s.recip s.g)) else
  scalar (if i = 25 then s.b₂₀ else if i = 27 then s.b₀₂ else
    if i = 28 then s.c₃₀ else if i = 30 then s.amp else if i = 37 then s.pp else [])

def quad (I : QS.ClockProfile.P s) := read (r.slot I) (Jet.codes 2 jet_Q2_0)
def cub (I : QS.ClockProfile.P s) := read (r.slot I) (Jet.codes 3 jet_C_0)
def mix (I : QS.ClockProfile.P s) := read (r.slot I) (Jet.codes 2 jet_M_0)

end State

variable {s : Kind} {z : ℂ} {hz : s.Root z} {x : Point}

structure Tracks (hz : s.Root z) (x : Point) (r : State s) (t : Jet.State) : Prop where
  x₁ : J.Rep hz x r.x t.x
  P : J.Rep hz x r.P t.P
  y : J.Rep hz x r.y t.y
  z₁ : J.Rep hz x r.z t.z

theorem J.Rep.two : J.Rep hz x (J.scalar (P.num 2)) 2 := by
  rw [← map_ofNat (C : ℂ →+* Polynomial ℂ)]
  apply J.Rep.scalar; simp

theorem J.Rep.branch {e : Prop} [Decidable e] {u v : J s} {p q : Polynomial ℂ}
    (yes : J.Rep hz x u p) (no : ¬e → J.Rep hz x v q) :
    J.Rep hz x (if e then u else v) (if e then p else q) := by
  by_cases he : e
  · rw [ite_eq_left he,ite_eq_left he]; exact yes
  rw [ite_eq_right he,ite_eq_right he]
  exact no he

namespace Tracks
open J

variable {r : State s} {t : Jet.State} (h : Tracks hz x r t)
include h

theorem p : Rep hz x r.p t.p := h.P.sub h.x₁
theorem hvar : Rep hz x r.h t.h := Rep.indet.mul h.z₁

theorem ric : Rep hz x r.ric (t.ric (hz.input x)) := by
  refine (((h.x₁.D.neg.sub (h.x₁.pow 2)).add Rep.one).sub
    ((Rep.scalar ?_).mul (h.hvar.pow 4))).add ((Rep.two.mul h.y).mul h.hvar)
  simp [Kind.Root.input]

theorem link : Rep hz x r.link t.link := (h.z₁.D.add (h.P.mul h.z₁)).sub h.z₁

theorem body : Rep hz x r.body (t.body (hz.input x)) := by
  refine (Rep.scalar ?_).mul (((((Rep.scalar ?_).neg.mul ((h.p.mul h.hvar).pow 2)).add
    ((Rep.scalar ?_).mul (h.y.pow 2))).sub (Rep.scalar ?_)).sub
    ((Rep.scalar ?_).mul ((Rep.one.sub (h.x₁.pow 2)).add
      ((Rep.scalar ?_).mul (h.hvar.pow 4)))))
  all_goals simp [Kind.Root.input,div_eq_mul_inv]

theorem geom (n : ℕ) :
    Rep hz x (r.geom n) (∑ i ∈ Finset.range n, (1-t.z)^i) := by
  induction n with
  | zero =>
    rw [State.geom,Finset.range_zero,Finset.sum_empty,← map_zero (C : ℂ →+* Polynomial ℂ)]
    exact Rep.scalar rfl
  | succ n ih =>
    rw [State.geom,Finset.sum_range_succ]
    exact ih.add ((Rep.one.sub h.z₁).pow n)

theorem U : Rep hz x r.U t.U := h.geom 7

theorem H : Rep hz x r.H (t.H (hz.input x)) := (h.U.pow 2).mul h.body

theorem cos (m : ℕ) {u : QS.ClockProfile.P s} {a : ℂ} (ha : P.val hz x u = a) :
    Rep hz x (r.cos m u) (t.cos (hz.input x) m a) := by
  refine ((Rep.scalar ha).mul (h.z₁.pow m)).mul
    (Rep.one.sub ((Rep.scalar ?_).mul (Rep.indet.pow (2*m))))
  simp [Kind.Root.input]

theorem sin (m : ℕ) {u : QS.ClockProfile.P s} {a : ℂ} (ha : P.val hz x u = a) :
    Rep hz x (r.sin m u) (t.sin (hz.input x) m a) := by
  refine ((Rep.scalar ha).mul (h.z₁.pow m)).mul
    (Rep.one.add ((Rep.scalar ?_).mul (Rep.indet.pow (2*m))))
  simp [Kind.Root.input]

theorem flow (i : ℕ) : Rep hz x (D^[i] r.p) (Jet.flow^[i] t.p) := by
  induction i with
  | zero => exact h.p
  | succ _ ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact ih.D

theorem dy (i : ℕ) : Rep hz x (r.dy^[i] r.y) (t.dy^[i] t.y) := by
  induction i with
  | zero => exact h.y
  | succ _ ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.D.add (h.P.mul ih)

variable {I : QS.ClockProfile.P s} {a : ℂ} (hi : P.val hz x I = a)
include hi

theorem slot (i : ℕ) : Rep hz x (r.slot I i) (t.slot (hz.input x) a i) := by
  unfold State.slot Jet.State.slot
  refine Rep.branch Rep.one fun _ => ?_
  refine Rep.branch h.x₁.neg fun _ => ?_
  refine Rep.branch (h.flow _) fun _ => ?_
  refine Rep.branch (h.dy _) fun _ => ?_
  refine Rep.branch (h.cos 1 (hz.A x)) fun _ => ?_
  refine Rep.branch (h.sin 1 (hz.A x)) fun _ => ?_
  refine Rep.branch (h.cos 2 ((P.val_con _ _ _).trans (hz.B x))) fun _ => ?_
  refine Rep.branch (h.sin 2 ((P.val_con _ _ _).trans (hz.B x))) fun _ => ?_
  refine Rep.branch (h.cos 3 ((P.val_con _ _ _).trans (hz.G x))) fun _ => ?_
  refine Rep.branch (Rep.scalar (hz.W x)) fun h35 => ?_
  refine Rep.branch (Rep.scalar hi) fun h36 => ?_
  refine Rep.branch h.hvar fun _ => ?_
  refine Rep.branch (Rep.scalar (hz.F x)) fun _ => ?_
  refine Rep.branch (Rep.scalar (P.val_con _ _ _)) fun _ => ?_
  refine Rep.branch (Rep.scalar ((P.val_con _ _ _).trans hz.ig)) fun _ => ?_
  apply Rep.scalar
  unfold Scaled.profile
  split
  · exact hz.b₂₀ x
  split
  · exact hz.b₀₂ x
  split
  · exact hz.c₃₀ x
  split
  · exact hz.amp x
  split
  · exact hz.pp x
  · rfl

theorem quad : Rep hz x (r.quad I) (t.quad (hz.input x) a) := Rep.read (h.slot hi) _
theorem cub : Rep hz x (r.cub I) (t.cub (hz.input x) a) := Rep.read (h.slot hi) _
theorem mix : Rep hz x (r.mix I) (t.mix (hz.input x) a) := Rep.read (h.slot hi) _

end Tracks
end QS.ClockProfile
