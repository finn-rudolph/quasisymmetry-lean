module

public import QS.Proofs.CoreZeroGainWeakTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Pairing opposite contributions to the highest derivative.
The sum is controlled with a constant independent of the tolerance. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

def Opp (r : Run) (n : ℕ) (f g : Field) := r.Weak n (f+g)

variable {r : Run} {n : ℕ} {f g h k : Field} {X : VF}

namespace Opp

theorem eq (p : r.Opp n f g) (s : r.Sm h) (t : r.Sm k) (e : r.same f h) (v : r.same g k) :
    r.Opp n h k := Weak.eq p (s.add t) (e.plus v)

theorem add (p : r.Opp n f g) (q : r.Opp n h k) : r.Opp n (f+h) (g+k) := by
  rw [Opp,add_add_add_comm]
  exact Weak.add p q

theorem mul (p : r.Opp n f g) (s : r.Sm h) : r.Opp n (h*f) (h*g) := by
  rw [Opp,← mul_add]
  exact Weak.mul p s

theorem neg (p : r.Opp n f g) : r.Weak n (f - -g) := by rw [sub_neg_eq_add]; exact p

theorem dir (p : r.Opp n f g) (s : r.Sm f) (t : r.Sm g) (u : r.frame.Smooth X) :
    r.Opp (n+1) (act X f) (act X g) :=
  (Weak.dir p u).eq ((smAct u s).add (smAct u t)) (r.act_add X s t)

theorem left (p : r.Opp n f g) (h₁ : r.Weak n h) : r.Opp n (f+h) g := by
  unfold Opp
  rw [add_right_comm]
  exact Weak.add p h₁

theorem right (p : r.Opp n f g) (h₁ : r.Weak n h) : r.Opp n f (g+h) := by
  unfold Opp
  rw [← add_assoc]
  exact Weak.add p h₁

theorem dsum (p : r.Opp n (r.d f) g) (q : r.Opp n (r.d h) k)
    (s : r.Sm f) (t : r.Sm h) (u : r.Sm g) (v : r.Sm k) :
    r.Opp n (r.d (f+h)) (g+k) :=
  (p.add q).eq (smAct r.frame.sB (s.add t)) (u.add v) (r.act_add _ s t).flip (same.self _ _)

theorem combine {X₁ : Field} (p : r.Opp n (r.d f) (g*r.x h)) (q : r.Opp n (r.d k) (g*r.x X₁))
    (s : r.Sm f) (t : r.Sm k) (u : r.Sm h) (v : r.Sm X₁) (w : r.Sm g) :
    r.Opp n (r.d (f+k)) (g*r.x (h+X₁)) := by
  refine (p.add q).eq (smAct r.frame.sB (s.add t))
    (w.mul (smAct r.frame.sN (u.add v))) (r.act_add _ s t).flip ?_
  rw [← mul_add]
  exact (r.act_add _ u v).flip.times _

end Opp

end Run


end
end QS.CoreZero.Orbit
