module

public import QS.Lib.LargeTiltRowsEvaluate
public import QS.Lib.LargeTiltRowsSupport
import QS.Lib.ActiveClockFieldDifferentials
import Mathlib.Tactic.Ring

/-! Evaluate the section, the pole multiplier and the three linear
corrections. No invertibility of a profile is used. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open Cert ActiveClock ActiveClock.Packed

noncomputable section

structure Constants where
  d : ℂ
  h16 : ℂ
  pole : ℂ
  e : ℂ
  f : ℂ
  g : ℂ
  n : ℂ
  shift : ℂ

def Profile.coeff (q : Profile) (u : ℕ → ℂ) : Constants :=
  ⟨val u q.d,val u q.h16,val u q.pole,val u q.e,val u q.f,val u q.g,val u q.n,val u q.shift⟩

namespace Constants

variable {A : Type} [CommRing A] [Algebra ℂ A] (k : Constants) (p : Frame A)

def rate := 1+2*algebraMap ℂ A k.n*p.c*p.v*p.l+
  p.c^2*(algebraMap ℂ A k.shift-(algebraMap ℂ A k.n*p.l)^2)
def t := p.l*p.y*(algebraMap ℂ A k.e*p.u+algebraMap ℂ A k.f*p.v)
def tilt := algebraMap ℂ A k.g*p.c*p.y
def errA := 4*k.t p+6*k.tilt p
def errM := 360*k.t p+108*k.tilt p+
  algebraMap ℂ A k.d*p.y*(4*k.t p+12*k.tilt p)

end Constants

variable {F : Type} [Field F] [Algebra ℂ F] {q : Profile} {u : ℕ → ℂ} {y : ℕ → F}

structure Linked (q : Profile) (u : ℕ → ℂ) (y : ℕ → F) : Prop where
  ok : q.ok = true
  fixed : ∀ i ∈ fixed, y i = algebraMap ℂ F (u i)
  d : y 50 = algebraMap ℂ F (q.coeff u).d

theorem fixed_val {p : Packed} (hy : ∀ i ∈ fixed, y i = algebraMap ℂ F (u i))
    (h : Polar.uses p fixed = true) : val y p = algebraMap ℂ F (val u p) := by
  rw [val,val,PressureRowModel.map_eval]
  exact eval_match (fun i hi => hy i (RowLift.suppOk_spec h _ hi))

namespace Linked

variable (h : Linked q u y)
include h

theorem entry (p : Packed) (hp : p ∈ [q.d,q.h16,q.pole,q.e,q.f,q.g,q.n,q.shift]) :
    Gives y p (algebraMap ℂ F (val u p)) := fun _ =>
  fixed_val h.fixed (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.ok p hp)).2

theorem slot : Gives y q.d (y 50) := by
  rw [h.d]
  exact h.entry _ (by simp)

theorem rate : Gives y q.rate ((q.coeff u).rate (point y)) := by
  have hn := h.entry q.n (by simp)
  have he := h.entry q.shift (by simp)
  intro ho
  refine ((one.add (((nat 2).mul (hn.mul ((var y 7).mul ((var y 12).mul (var y 9))))).add
    ((var y 7).square.mul (he.add (hn.mul (var y 9)).square.neg)))) ho).trans ?_
  simp only [Constants.rate,Profile.coeff,point]
  ring

theorem t : Gives y q.t ((q.coeff u).t (point y)) :=
  ((var y 9).mul (var y 6)).mul (((h.entry q.e (by simp)).mul (var y 5)).add
    ((h.entry q.f (by simp)).mul (var y 12)))

theorem tilt : Gives y q.k ((q.coeff u).tilt (point y)) := by
  intro ho
  refine (((h.entry q.g (by simp)).mul ((var y 7).mul (var y 6))) ho).trans ?_
  rw [← mul_assoc]
  rfl

theorem rad :
    let k := q.coeff u
    let p := point y
    Gives y q.rad (-(8*k.rate p*p.a) - p.radial (algebraMap ℂ F k.d) + k.errA p) := by
  dsimp only
  have hd : Gives y (radial.val.subst 50 q.d) ((point y).radial (y 50)) := by
    intro ho
    exact (subst_val _ h.slot ho).trans (radial.property y (by
      simp only [subst,Bool.and_eq_true] at ho; exact ho.1.1))
  intro ho
  refine (((((num y (-8)).mul (h.rate.mul (var y 40))).add hd.neg).add
    (((nat 4).mul h.t).add ((nat 6).mul h.tilt))) ho).trans ?_
  rw [h.d]
  push_cast
  unfold Constants.errA
  change _ = -(8*_ * y 40) - _ + _
  ring

theorem ang :
    let k := q.coeff u
    let p := point y
    Gives y q.ang (-(64*k.rate p*p.s) - p.spin (algebraMap ℂ F k.d)) := by
  dsimp only
  have hd : Gives y (spin.val.subst 50 q.d) ((point y).spin (y 50)) := by
    intro ho
    exact (subst_val _ h.slot ho).trans (spin.property y (by
      simp only [subst,Bool.and_eq_true] at ho; exact ho.1.1))
  intro ho
  refine ((((num y (-64)).mul (h.rate.mul (var y 42))).add hd.neg) ho).trans ?_
  rw [h.d]
  push_cast
  change _ = -(64*_ * y 42) - _
  ring

theorem row :
    let k := q.coeff u
    let p := point y
    Gives y q.row (-(p.pressure (algebraMap ℂ F k.d) 0 0 +
      algebraMap ℂ F k.h16*p.y^2*(p.u^2+p.v^2)) +
      12*algebraMap ℂ F k.pole*y 8 - k.errM p) := by
  dsimp only
  have hd : Gives y (pressure.val.subst 50 q.d) ((point y).pressure (y 50) 0 0) := by
    intro ho
    exact (subst_val _ h.slot ho).trans (pressure.property y (by
      simp only [subst,Bool.and_eq_true] at ho; exact ho.1.1))
  have base := hd.add ((h.entry q.h16 (by simp)).mul ((var y 6).square.mul
    ((var y 5).square.add (var y 12).square)))
  have pole := (nat 12).mul ((h.entry q.pole (by simp)).mul (var y 8))
  have linear := ((nat 360).mul h.t).add ((nat 108).mul h.tilt)
  have extra := (h.entry q.d (by simp)).mul ((var y 6).mul
    (((nat 4).mul h.t).add ((nat 12).mul h.tilt)))
  intro ho
  refine (((base.neg.add pole).add (linear.add extra).neg) ho).trans ?_
  rw [h.d]
  simp only [point,Constants.errM,Profile.coeff]
  ring

end Linked
end
end QS.LargeTilt.Rows
