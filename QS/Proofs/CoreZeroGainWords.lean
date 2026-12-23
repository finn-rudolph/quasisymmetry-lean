module

public import QS.Proofs.CoreZeroGainScalar
public import QS.Proofs.CoreZeroGainModulo
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Differentiating a tested principal row. The innermost direction
is first in the list. At the top order any permutation is allowed. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def act (X : VF) := move (fixed X)

def word : List VF → Field → Field
  | [], f => f
  | X::l, f => word l (act X f)

theorem word_append (l k) (f) : word (l++k) f = word k (word l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons _ l ih => exact ih _

namespace Run

def test (r : Run) (l : List VF) (f : Field) := r.val (word l f)
def Works (r : Run) (l : List VF) := ∀ X ∈ l, r.frame.Smooth X

variable {r : Run} {a : Sig} {f g u : Field} {l k : List VF} {X Y : VF} {n m : ℕ}

theorem Works.cons (s : r.Works l) (t : r.frame.Smooth X) : r.Works (X::l) := by
  intro Y h
  rcases List.mem_cons.mp h with rfl|h
  · exact t
  · exact s _ h

theorem Works.tail (s : r.Works (X::l)) : r.Works l :=
  fun _ h => s _ (List.mem_cons_of_mem _ h)

theorem Works.head (s : r.Works (X::l)) : r.frame.Smooth X := s X (List.mem_cons_self ..)

theorem smAct (s : r.frame.Smooth X) (h : r.Sm f) : r.Sm (act X f) :=
  r.sm_move (r.fixed_sm s) h

theorem Order.act (h : r.Order n f) (s : r.frame.Smooth X) :
    r.Order (n+1) (Orbit.act X f) := h.move (r.fixed_sm s)

theorem Jet.act (h : r.Jet a (n+1) f) (s : r.frame.Smooth X) :
    r.Jet a n (Orbit.act X f) := h.move (r.fixed_sm s)

theorem Below.next (h : r.Below a (n+1) f) (s : r.frame.Smooth X) :
    r.Below a n (Orbit.act X f) := h.move (r.fixed_sm s)

theorem Order.test (h : r.Order n f) (s : r.Works l) :
    r.test l f =O[sweep] r.J (l.length+n) := by
  induction l generalizing n f with
  | nil => rw [List.length_nil,zero_add]; exact h.base
  | cons X l ih =>
    exact (ih (h.act s.head) s.tail).trans (r.monoJ (by simp; omega))

theorem Jet.test (h : r.Jet a l.length f) (s : r.Works l) : r.test l f =O[sweep] a := by
  induction l generalizing f with
  | nil => exact h.base
  | cons X l ih => exact ih (h.act s.head) s.tail

theorem same.word (h : r.same f g) (l) : r.same (Orbit.word l f) (Orbit.word l g) := by
  induction l generalizing f g with
  | nil => exact h
  | cons X l ih =>
    exact ih (f := act X f) (g := act X g) fun _ hz _ hx => r.frame.d_eq X (h _ hz) hx

theorem same.test (h : r.same f g) (l) : Modulo a (r.test l f) (r.test l g) :=
  (h.word l).modulo

theorem add_test (s : r.Works l) (h : r.Sm f) (k : r.Sm g) :
    Modulo a (r.test l (f+g)) (r.test l f+r.test l g) := by
  induction l generalizing f g with
  | nil => exact Modulo.refl _
  | cons X l ih =>
    have e : r.same (act X (f+g)) (act X f+act X g) :=
      fun _ hz _ hx => r.frame.d_add _ (r.section_sm h hz) (r.section_sm k hz) hx
    exact (e.test l).trans (ih s.tail (smAct s.head h) (smAct s.head k))

theorem sub_test (s : r.Works l) (h : r.Sm f) (k : r.Sm g) :
    Modulo a (r.test l (f-g)) (r.test l f-r.test l g) := by
  induction l generalizing f g with
  | nil => exact Modulo.refl _
  | cons X l ih =>
    have e : r.same (act X (f-g)) (act X f-act X g) :=
      fun _ hz _ hx => r.frame.d_sub _ (r.section_sm h hz) (r.section_sm k hz) hx
    exact (e.test l).trans (ih s.tail (smAct s.head h) (smAct s.head k))

theorem mul_test (s : r.Works l) (h : r.Below a l.length f) (k : r.Sm g) :
    Modulo a (r.test l (g*f)) (r.val g*r.test l f) := by
  induction l generalizing f with
  | nil => exact Modulo.refl _
  | cons X l ih =>
    have e : r.same (act X (g*f)) (g*act X f+act X g*f) :=
      fun _ hz _ hx => r.frame.d_mul X (r.section_sm k hz) (r.section_sm h.sm hz) hx
    have u := h.next s.head
    have v := (h.jets l.length (by simp)).mul (smAct s.head k)
    have t := (e.test l).trans (add_test (a := a) s.tail
      (f := g*act X f) (k.mul u.sm) v.sm)
    exact (t.trans ((ih s.tail u).add (Modulo.zero (v.test s.tail)))).eq (add_zero _)

theorem perm_test (p : l.Perm k) (s : r.Works l) (h : r.Below a l.length f) :
    Modulo a (r.test l f) (r.test k f) := by
  induction p generalizing f with
  | nil => exact Modulo.refl _
  | cons X _ ih => exact ih s.tail (h.next s.head)
  | swap X Y l =>
    have t := s.tail
    have u := h.next s.head
    have v := (h.jets (l.length+1) (by simp)).act (r.frame.sBracket t.head s.head)
    have e : r.same (act X (act Y f)-act Y (act X f)) (act (bracket X Y) f) :=
      fun _ hz _ hx => r.frame.commute t.head s.head (r.section_sm h.sm hz) hx
    exact ((sub_test (a := a) t.tail (smAct t.head u.sm)
      (smAct s.head (smAct t.head h.sm))).symm.trans (e.test l)).merge (v.test t.tail)
  | trans p _ ih ij =>
    exact (ih s h).trans (ij (fun _ hx => s _ (p.mem_iff.mpr hx)) (p.length_eq ▸ h))

end Run

end
end QS.CoreZero.Orbit
