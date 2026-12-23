module

public import QS.Proofs.CoreZeroGainFields
import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform same-order bounds in the presence of a parameter. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

variable {r : Run} {f g : Field} {A B : Cylinder.Signal}

namespace Cost

theorem change (h : r.Cost A f) (e : r.same f g) : r.Cost A g := by
  refine IsBigO.congr' h ?_ (EventuallyEq.refl _ _)
  filter_upwards [r.location] with v hv
  exact e _ hv.1 hv.2

theorem scale (h : r.Cost A f) (b : A =O[Cylinder.sweep] B) : r.Cost B f :=
  IsBigO.trans h b

theorem add (h : r.Cost A f) (k : r.Cost A g) : r.Cost A (f+g) :=
  IsBigO.add h k

theorem sub (h : r.Cost A f) (k : r.Cost A g) : r.Cost A (f-g) :=
  IsBigO.sub h k

theorem prod (h : r.Cost A f) (s : r.Cost 1 g) : r.Cost A (g*f) := by
  have u := IsBigO.mul s h
  simp only [Pi.one_apply, one_mul] at u
  exact u

theorem mul (h : r.Cost A f) (s : r.Sm g) : r.Cost A (g*f) := h.prod (r.bounded s)

theorem right (h : r.Cost A f) (s : r.Sm g) : r.Cost A (f*g) := by
  rw [mul_comm]
  exact h.mul s

theorem uniform (h : r.Cost A f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ t ∈ time,
      |f (r.z i) (r.sample i t)| ≤ C*|A (i,t)| := by
  obtain ⟨C,a,b⟩ := IsBigO.exists_pos h
  exact ⟨C,a,Cylinder.whole_period.mp b.bound⟩

end Cost

structure Jet (r : Run) (A : Cylinder.Signal) (n : ℕ) (f : Field) : Prop where
  sm : r.Sm f
  all : ∀ l : List (Fin 3), l.length ≤ n → r.Cost A (partials l f)

namespace Jet

variable {n m : ℕ}

theorem base (h : r.Jet A n f) : r.Cost A f := h.all [] (Nat.zero_le _)
theorem trim (h : r.Jet A n f) (e : m ≤ n) : r.Jet A m f :=
  ⟨h.sm,fun _ p => h.all _ (p.trans e)⟩

theorem scale (h : r.Jet A n f) (a : A =O[Cylinder.sweep] B) : r.Jet B n f :=
  ⟨h.sm,fun _ p => (h.all _ p).scale a⟩

theorem eq (h : r.Jet A n f) (s : r.Sm g) (e : r.same f g) : r.Jet A n g :=
  ⟨s,fun l p => (h.all _ p).change (fun _ hz => pds_congr r.frame.op (e _ hz) l)⟩

theorem start (s : r.Sm f) (a : r.Cost A f) : r.Jet A 0 f := by
  refine ⟨s,fun l hl => ?_⟩
  obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  exact a

theorem append (l : List (Fin 3)) (i : Fin 3) :
    partials (l++[i]) f = partials l (diff i f) := by
  funext z
  change pds (l++[i]) (f z) = pds l (pd i (f z))
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,pds_cons,ih]

theorem step (h : r.Jet A (n+1) f) (i) : r.Jet A n (diff i f) := by
  refine ⟨r.sm_diff h.sm i,fun l hl => ?_⟩
  rw [← append]
  exact h.all _ (by simpa)

theorem of_step (s : r.Sm f) (a : r.Cost A f) (h : ∀ i, r.Jet A n (diff i f)) :
    r.Jet A (n+1) f := by
  refine ⟨s,fun l hl => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact a
  | append_singleton l i _ =>
    rw [append]
    exact (h i).all l (by simpa using hl)

theorem add (h : r.Jet A n f) (k : r.Jet A n g) : r.Jet A n (f+g) := by
  induction n generalizing f g with
  | zero => exact start (h.sm.add k.sm) (h.base.add k.base)
  | succ n ih =>
    refine of_step (h.sm.add k.sm) (h.base.add k.base) fun i =>
      (ih (h.step i) (k.step i)).eq (r.sm_diff (f := f+g) (h.sm.add k.sm) i) ?_
    intro z hz x hx
    exact (pd_add (r.frame.df (r.section_sm h.sm hz) hx)
      (r.frame.df (r.section_sm k.sm hz) hx) i).symm

theorem mul (h : r.Jet A n f) (s : r.Sm g) : r.Jet A n (g*f) := by
  induction n generalizing f g with
  | zero => exact start (s.mul h.sm) (h.base.mul s)
  | succ n ih =>
    refine of_step (s.mul h.sm) (h.base.mul s) fun i =>
      ((ih (h.trim (Nat.le_succ _)) (r.sm_diff s i)).add (ih (h.step i) s)).eq
        (r.sm_diff (f := g*f) (s.mul h.sm) i) ?_
    intro z hz x hx
    exact (pd_mul (r.frame.df (r.section_sm s hz) hx)
      (r.frame.df (r.section_sm h.sm hz) hx) i).symm

theorem sub (h : r.Jet A n f) (k : r.Jet A n g) : r.Jet A n (f-g) := by
  have d : r.Sm (fun _ _ => (-1:ℝ)) := contDiffOn_const
  exact (h.add (k.mul d)).eq (h.sm.sub k.sm) (fun _ _ _ _ => by simp [sub_eq_add_neg])

theorem move (h : r.Jet A (n+1) f) {X : Vector} (s : r.Sm X) :
    r.Jet A n (Orbit.move X f) := by
  have a (i) := (h.step i).mul (r.sm_coord s i)
  refine (((a 0).add (a 1)).add (a 2)).eq (r.sm_move s h.sm) ?_
  intro z _ x _
  simp only [Orbit.move,D,fderiv_eq_sum_pd,Fin.sum_univ_three,Pi.add_apply,Pi.mul_apply,diff]

end Jet

end
end QS.CoreZero.Orbit.Run
