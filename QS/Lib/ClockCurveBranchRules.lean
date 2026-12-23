module

public import QS.Lib.ClockCurveBranchGoals
public import QS.Lib.ClockCurveBranchJets
public import QS.Lib.ClockCurveExclusionReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The rewrite assumptions in the common log chart. -/

public section
namespace QS.ClockCurve.Curve.Branch.Check

open ActiveClock Packed Form Slice.Lift
open scoped ComplexConjugate

theorem packed_val (env : ℕ → ℂ) (f : Form) :
    Gives env (packed f) (f.val env) := fun h => by
  unfold packed at *
  split at *
  · rw [Slice.Pair.val_zero,Form.val,Int.cast_zero]
  · exact Form.eval_code _ _ h

theorem holds (env : ℕ → ℂ) (i : ℕ) (f : Form) (k : ℤ)
    (he : (k:ℂ)*env i = f.val env) : (subst i f k).Holds env := by
  change Gives env (packed f) ((k:ℂ)*(env i*1))
  rw [mul_one,he]
  exact packed_val _ _

@[expose] def Valid (z : Point) (rs : List Packed.Rule) := ∀ j ∈ rs, j.Holds z.env

theorem app {z : Point} {a b : List Packed.Rule} (ha : Valid z a) (hb : Valid z b) :
    Valid z (a++b) := fun j hj => (List.mem_append.mp hj).elim (ha j) (hb j)

theorem rep {z : Point} {r : Packed.Rule} (n : ℕ) (hr : r.Holds z.env) : Valid z (timesN r n) := by
  intro j hj
  rw [(List.mem_replicate.mp hj).2]
  exact hr

variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B} (h : Has z l)
variable (hr : conj z.u.g = z.u.g)

theorem prof_val (z : Point) (hr : conj z.u.g = z.u.g) : prof.val z.env = z.u.D₀ := by
  norm_num [prof,Slice.Lift.neg,Form.sum,Form.val,G,d₀,Point.env]
  rw [z.u.D₀_eq,z.u.Δ_eq,z.u.real_g.mp hr]
  ring

theorem first_val (z : Point) (hr : conj z.u.g = z.u.g) : first.val z.env = z.u.first z.L := by
  simp only [first,Form.sum,Form.val,prof_val z hr]
  norm_num [G,L,Point.env,Curve.first,Form.val]
  ring

theorem second_val (z : Point) (hr : conj z.u.g = z.u.g) : second.val z.env = z.u.second := by
  simp only [second,Form.sum,Form.sq,Form.val,prof_val z hr]
  norm_num [G,Point.env,Curve.second,Form.val]
  ring

include h hr in
theorem pp_val : 18*z.u.d.profiles.pp = pp.val z.env := by
  have hm := h.coeff.m
  unfold correction at hm
  simp only [pp,Form.sum,Form.prod,Form.sq,Form.val,prof_val z hr]
  norm_num [G,L,W,Point.env,Form.val]
  linear_combination hm

include h hr in
theorem fixed : Valid z common := by
  intro j hj
  simp only [common,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply holds
  · convert z.u.real_g.mp hr using 1 <;> norm_num [Form.val,Point.env,PressureRowModel.vars,Curve.B]
  · convert h.coeff.real_C hr using 1 <;> norm_num [Form.val,Point.env,PressureRowModel.vars,C₂₁]
  · norm_num [Form.val,Point.env,PressureRowModel.vars,W,Curve.W]
    have := z.u.nn
    field_simp
  · have hh := z.u.Δ_eq
    rw [z.u.real_g.mp hr] at hh
    unfold Δ at hh
    norm_num [Form.sum,Form.val,Point.env,PressureRowModel.vars,G]
    linear_combination -2*hh
  · have hh := h.coeff.profile
    rw [h.coeff.real_C hr] at hh
    unfold C₀ at hh
    norm_num [Form.sum,Form.sq,Form.val,Point.env,PressureRowModel.vars,G]
    linear_combination hh
  · simp only [Form.val,Slice.Lift.neg,prof_val z hr]
    rw [D₀,z.u.real_g.mp hr]
    norm_num [Point.env,PressureRowModel.vars,Form.val]
  · rw [← pp_val h hr]
    norm_num [Point.env,PressureRowModel.vars]
  · norm_num [Form.prod,Form.val,G,Point.env,Point.lead]
    have h₁ := h.coeff.nr
    field_simp
    linear_combination -h.coeff.f
  · simp only [Form.prod,Form.val,second_val z hr]
    norm_num [G,Slice.Lift.J,Point.env,Point.lead,Form.val]
    have h₁ := h.coeff.nr
    have := z.u.nn
    field_simp
    linear_combination h.coeff.b
  · simp only [Form.prod,Form.val,first_val z hr]
    norm_num [G,Slice.Lift.J,Point.env,Point.lead,Form.val]
    have h₁ := h.coeff.nr
    have := z.u.nn
    field_simp
    linear_combination -h.coeff.a

end QS.ClockCurve.Curve.Branch.Check
