module

public import QS.Proofs.CoreZeroGainWords
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Two ordered transverse directions. We use derivatives without
factorials and index an order j derivative by the number m of L slots. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

def indices (j m : ℕ) := List.replicate m r.L ++ List.replicate (j-m) r.N
def top (f : Field) (j m : ℕ) := r.test (r.indices j m) f
def x (f : Field) := act r.N f
def y (f : Field) := act r.L f
def d (f : Field) := act r.b.B f

theorem word_replicate (X : VF) (n) (f : Field) (z) :
    word (List.replicate n X) f z = (D X)^[n] (f z) := by
  induction n generalizing f with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ,word,ih,Function.iterate_succ_apply]; rfl

theorem slot_eq (f j m) : word (r.indices j m) f = fun z => r.slot (f z) j m := by
  funext z
  rw [indices,word_append,word_replicate,word_replicate]
  rfl

theorem top_eq (f j m) : r.top f j m = r.val (fun z => r.slot (f z) j m) := by
  unfold top test
  rw [slot_eq]

theorem indices_work (j m) : r.Works (r.indices j m) := by
  intro X h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact r.frame.sL
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact r.frame.sN

theorem index_length {j m} (e : m ≤ j) : (r.indices j m).length = j := by
  simp only [indices,List.length_append,List.length_replicate]
  omega

theorem indices_y {j m} : r.L :: r.indices j m = r.indices (j+1) (m+1) := by
  simp only [indices,List.replicate_succ,Nat.add_sub_add_right,List.cons_append]

theorem indices_x {j m} (e : m ≤ j) :
    (r.N :: r.indices j m).Perm (r.indices (j+1) m) := by
  unfold indices
  rw [show j+1-m = j-m+1 by omega,List.replicate_succ]
  exact List.perm_middle.symm

variable {r} {f g : Field} {a : Sig} {j m n : ℕ}

theorem top_y : r.top (r.y f) j m = r.top f (j+1) (m+1) := by
  unfold top
  rw [← r.indices_y]
  rfl

theorem top_x (e : m ≤ j) (h : r.Below a (j+1) f) :
    Modulo a (r.top (r.x f) j m) (r.top f (j+1) m) :=
  perm_test (r.indices_x e) ((r.indices_work _ _).cons r.frame.sN)
    (by rwa [List.length_cons,r.index_length e])

theorem Order.top (h : r.Order n f) (e : m ≤ j) :
    r.top f j m =O[sweep] r.J (j+n) := by
  have a := h.test (r.indices_work j m)
  rwa [r.index_length e] at a

theorem Order.at_top (h : r.Order 0 f) (e : m ≤ j) :
    r.top f j m =O[sweep] r.J j := h.top e

theorem top_mul (e : m ≤ j) (h : r.Below a j f) (k : r.Sm g) :
    Modulo a (r.top (g*f) j m) (r.val g*r.top f j m) :=
  mul_test (r.indices_work _ _) (by rwa [r.index_length e]) k

theorem top_add (h : r.Sm f) (k : r.Sm g) :
    Modulo a (r.top (f+g) j m) (r.top f j m+r.top g j m) :=
  add_test (r.indices_work _ _) h k

theorem top_sub (h : r.Sm f) (k : r.Sm g) :
    Modulo a (r.top (f-g) j m) (r.top f j m-r.top g j m) :=
  sub_test (r.indices_work _ _) h k

theorem test_below (h : r.Order n f) (e : m ≤ j) {t} (l : j+n < t) :
    r.top f j m =O[sweep] r.I t :=
  (h.top e).trans ((r.monoJ (show j+n ≤ t-1 by omega)).trans (left (r.pJ _) r.pM))

theorem traceZ (r : Run) (j) : r.Z j = r.top r.psi j 0 + r.top r.psi j 2 := by
  rw [r.top_eq,r.top_eq]
  rfl

def raw (r : Run) (j) := r.top r.eta j 0 + r.top r.eta j 2
def Q (r : Run) := seq (r.q ∘ r.z)

theorem traceW (r : Run) (j) : r.Wt j = r.Q * r.raw j := by
  rw [raw,r.top_eq,r.top_eq]
  rfl

end Run

end
end QS.CoreZero.Orbit
