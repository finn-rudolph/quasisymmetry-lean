module

public import QS.Proofs.CoreZeroGainOrdered
import QS.Proofs.CoreVariationBound
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Recover the ambient jet from the transverse derivatives at that
order, a jet of the B derivative, and all shorter derivatives. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {a : Sig} {X : VF} {j : ℕ}

theorem frame_deriv {x} (hx : x ∈ r.frame.patch) (f : RF) (v : E3) :
    fderiv ℝ f x v =
      (inner ℝ v (r.frame.T x)/r.frame.speed x)*D r.b.B f x +
      inner ℝ v (r.N x)*D r.N f x + inner ℝ v (r.L x)*D r.L f x := by
  conv_lhs => rw [r.frame.resolve hx v]
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  have e : D r.b.B f x = r.frame.speed x * D r.frame.T f x := by
    change fderiv ℝ f x (r.frame.b.B x) = _
    rw [← r.frame.speed_smul hx,map_smul]
    rfl
  rw [e,← mul_assoc,div_mul_cancel₀ _ (r.frame.speed_ne hx)]
  rfl

theorem Jet.frame (s : r.Sm f) (q : r.Cost a f)
    (u : r.Jet a j (r.x f)) (v : r.Jet a j (r.y f)) (w : r.Jet a j (r.d f)) :
    r.Jet a (j+1) f := by
  apply of_step s q
  intro i
  let e : VF := fun _ => EuclideanSpace.single i 1
  have k : r.frame.Smooth e := contDiffOn_const
  have m := (r.frame.prod k r.frame.sT).div r.frame.sSpeed fun _ hx => r.frame.speed_ne hx
  have c := w.mul (r.fixed_sm m)
  have b := u.mul (r.fixed_sm (r.frame.prod k r.frame.sN))
  have d := v.mul (r.fixed_sm (r.frame.prod k r.frame.sL))
  exact ((c.add b).add d).eq (r.sm_diff s i) fun _ _ _ hx =>
    (frame_deriv (r := r) hx _ _).symm

theorem Below.commuted (h : r.Below a (j+1) f) (s : r.frame.Smooth X)
    (d : ∀ n, n+1 ≤ j+1 → r.Jet a n (r.d f)) :
    ∀ n, n+1 ≤ j → r.Jet a n (r.d (Orbit.act X f)) := by
  intro n e
  have b := (d (n+1) (by omega)).act s
  have v := (h.jets (n+1) (by omega)).act (r.frame.sBracket r.frame.sB s)
  refine (b.add v).eq (smAct r.frame.sB (smAct s h.sm)) ?_
  intro z hz x hx
  exact (sub_eq_iff_eq_add'.mp
    (r.frame.commute r.frame.sB s (r.section_sm h.sm hz) hx)).symm

theorem Below.ambient (h : r.Below a j f)
    (u : ∀ m, m ≤ j → r.top f j m =O[sweep] a)
    (d : ∀ n, n+1 ≤ j → r.Jet a n (r.d f)) : r.Jet a j f := by
  induction j generalizing f with
  | zero => exact Jet.start h.sm (u 0 le_rfl)
  | succ j ih =>
    apply Jet.frame h.sm (h.jets 0 (by omega)).base _ _ (d j le_rfl)
    · exact ih (h.next r.frame.sN) (fun m e =>
        (top_x e h).merge (u m (by omega))) (h.commuted r.frame.sN d)
    · exact ih (h.next r.frame.sL) (fun m e => by rw [top_y]; exact u _ (by omega))
        (h.commuted r.frame.sL d)

theorem Order.ambient (h : r.Order 0 f) (k : r.I j =O[sweep] a)
    (u : ∀ m, m ≤ j → r.top f j m =O[sweep] a)
    (d : r.Order 0 (r.d f)) : r.Jet a j f := by
  have t (n) (l : n < j) := ((r.monoJ (show n ≤ j-1 by omega)).trans
    (left (r.pJ _) r.pM)).trans k
  exact Below.ambient ⟨h.sm,fun n l => (h n).scale (t n l)⟩ u fun n l => (d n).scale (t n l)

theorem Order.ambient₂ (h : r.Order 0 f) (k : r.I j =O[sweep] a)
    (u : ∀ m, m ≤ j → r.top f j m =O[sweep] a)
    (s : r.frame.Smooth X) (d : r.Order 0 (r.d f+Orbit.act X g))
    (q : r.Jet a j g) : r.Jet a j f := by
  have t (n) (l : n < j) := ((r.monoJ (show n ≤ j-1 by omega)).trans
    (left (r.pJ _) r.pM)).trans k
  apply Below.ambient ⟨h.sm,fun n l => (h n).scale (t n l)⟩ u
  intro n l
  have v := ((d n).scale (t n l)).sub ((q.trim l).act s)
  rwa [add_sub_cancel_right] at v

theorem finite_sum {α : Type} (s : Finset α) (f : α → Sig)
    (h : ∀ i ∈ s, f i =O[sweep] a) : (fun x => ∑ i ∈ s, f i x) =O[sweep] a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isBigO_zero _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ k => h _ (Finset.mem_insert_of_mem k))

theorem jets_all (r : Run) (h : ∀ i, r.Jet a j (r.vec i)) : r.J j =O[sweep] a := by
  let q (n) (l : Fin n → Fin 3) i : Sig := fun v =>
    |r.val (partials (List.ofFn l) (r.vec i)) v|
  refine finite_sum (Finset.range (j+1))
    (fun n v => ∑ l : Fin n → Fin 3, ∑ i, q n l i v) ?_
  intro n hn
  refine finite_sum Finset.univ (fun l v => ∑ i, q n l i v) fun l _ =>
    finite_sum Finset.univ (q n l) fun i _ => ?_
  have e := (h i).all (List.ofFn l) (by simpa using hn)
  exact IsBigO.norm_left e

end Run

end
end QS.CoreZero.Orbit
