module

public import QS.Proofs.CoreZeroGainCost
import QS.Proofs.CoreVariationRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Commuting transverse derivatives past an angular primitive.
Only a value bound on each bracket is required. When a derivative
hits a bracket, at most j−1 derivatives remain on the primitive. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

structure Below (r : Run) (A : Cylinder.Signal) (n : ℕ) (f : Field) : Prop where
  sm : r.Sm f
  jets : ∀ m, m < n → r.Jet A m f

variable {r : Run} {f g : Field} {A : Cylinder.Signal} {n : ℕ}

namespace Below

theorem add (h : r.Below A n f) (k : r.Below A n g) : r.Below A n (f+g) :=
  ⟨h.sm.add k.sm,fun _ e => (h.jets _ e).add (k.jets _ e)⟩

theorem mul (h : r.Below A n f) (s : r.Sm g) : r.Below A n (g*f) :=
  ⟨s.mul h.sm,fun _ e => (h.jets _ e).mul s⟩

theorem move (h : r.Below A (n+1) f) {X : Vector} (s : r.Sm X) :
    r.Below A n (Orbit.move X f) :=
  ⟨r.sm_move s h.sm,fun m e => (h.jets (m+1) (by omega)).move s⟩

theorem high (h : r.Below A n f) (s : r.Sm g) (a : r.Cost A g) :
    r.Jet A n (g*f) := by
  induction n generalizing f with
  | zero => exact Jet.start (s.mul h.sm) (a.right h.sm)
  | succ n ih =>
    refine Jet.of_step (s.mul h.sm) (a.right h.sm) fun i => ?_
    have d : r.Below A n (diff i f) :=
      ⟨r.sm_diff h.sm i,fun l e => (h.jets (l+1) (by omega)).step i⟩
    refine (((h.jets n (by omega)).mul (r.sm_diff s i)).add (ih d)).eq
      (r.sm_diff (f := g*f) (s.mul h.sm) i) ?_
    intro z hz x hx
    exact (pd_mul (r.frame.df (r.section_sm s hz) hx)
      (r.frame.df (r.section_sm h.sm hz) hx) i).symm

theorem act (h : r.Below A (n+1) f) {X : Vector} (s : r.Sm X)
    (a : ∀ i, r.Cost A (fun z x => X z x i)) : r.Jet A n (Orbit.move X f) := by
  have d (i) : r.Below A n (diff i f) :=
    ⟨r.sm_diff h.sm i,fun l e => (h.jets (l+1) (by omega)).step i⟩
  have b (i) := (d i).high (r.sm_coord s i) (a i)
  refine (((b 0).add (b 1)).add (b 2)).eq (r.sm_move s h.sm) ?_
  intro z _ x _
  simp only [Orbit.move,D,fderiv_eq_sum_pd,Fin.sum_univ_three,Pi.add_apply,Pi.mul_apply,diff]

end Below

structure Primitive (r : Run) (A : Cylinder.Signal) (n : ℕ) (f : Field) : Prop where
  sm : r.Sm f
  witness : ∃ u : Field, r.Below A n u ∧ r.Jet A n (move (fixed r.b.K) u - f)

structure Good (r : Run) (A : Cylinder.Signal) (X : VF) : Prop where
  sm : r.frame.Smooth X
  small : ∀ i, r.Cost A (fun _ x => bracket r.b.K X x i)

namespace Primitive

theorem add (h : r.Primitive A n f) (k : r.Primitive A n g) :
    r.Primitive A n (f+g) := by
  obtain ⟨u,hu,a⟩ := h.witness
  obtain ⟨v,hv,b⟩ := k.witness
  have s := hu.add hv
  have t : r.Sm (f+g) := h.sm.add k.sm
  refine ⟨t,u+v,s,(a.add b).eq ((r.sm_move (r.fixed_sm r.frame.sK) s.sm).sub t) ?_⟩
  intro z hz x hx
  have e := r.frame.d_add r.b.K (r.section_sm hu.sm hz) (r.section_sm hv.sm hz) hx
  simp only [Pi.add_apply,Pi.sub_apply,move,fixed] at *
  rw [e]
  ring

theorem step (h : r.Primitive A (n+1) f) {X} (s : r.Good A X) :
    r.Primitive A n (move (fixed X) f) := by
  obtain ⟨u,hu,a⟩ := h.witness
  have x := r.fixed_sm s.sm
  have b := hu.act (r.fixed_sm (r.frame.sBracket r.frame.sK s.sm)) s.small
  have t := r.sm_move x h.sm
  have d := hu.move x
  refine ⟨t,_,d,((a.move x).add b).eq
    ((r.sm_move (r.fixed_sm r.frame.sK) d.sm).sub t) ?_⟩
  intro z hz y hy
  have k := r.section_sm hu.sm hz
  have e := r.frame.commute r.frame.sK s.sm k hy
  have v := r.frame.d_sub X (r.frame.dir k r.frame.sK) (r.section_sm h.sm hz) hy
  change D X (D r.frame.b.K (u z) - f z) y + D (bracket r.frame.b.K X) (u z) y =
    D r.frame.b.K (D X (u z)) y - D X (f z) y
  rw [v,← e]
  ring

theorem iter (l : ℕ) (h : r.Primitive A (l+n) f) {X} (s : r.Good A X) :
    r.Primitive A n (fun z => (D X)^[l] (f z)) := by
  induction l generalizing f with
  | zero => rw [zero_add] at h; exact h
  | succ l ih =>
    rw [Nat.succ_add] at h
    simp only [Function.iterate_succ_apply]
    exact ih (h.step s)

theorem slot {m} (h : r.Primitive A n f) (x : r.Good A r.N) (y : r.Good A r.L)
    (l : m ≤ n) : r.Primitive A 0 (fun z => r.slot (f z) n m) := by
  have u : r.Primitive A (m+(n-m+0)) f := by rw [show m+(n-m+0) = n by omega]; exact h
  exact (u.iter m y).iter (n-m) x

end Primitive
end
end QS.CoreZero.Orbit.Run
