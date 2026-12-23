module

public import QS.Proofs.CoreZeroOperators
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Move one derivative into a fixed ordering, including the lower term in each vertical commutation. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Basis

variable (q : Basis) {f g : Field} {p : Pair} {X : Vec}

theorem jet_eq (h : EqOn f g q.U) (i j k) : EqOn (q.jet f i j k) (q.jet g i j k) q.U :=
  q.run_eq h _

theorem jet_add (hf : q.Smooth f) (hg : q.Smooth g) (i j k) (hp : p ∈ q.U) :
    q.jet (f+g) i j k p = q.jet f i j k p + q.jet g i j k p :=
  q.run_add (q.word_ok _ _ _) hf hg hp

theorem jet_zero (i j k) : q.jet (0 : Field) i j k = 0 := by
  unfold jet
  induction q.word i j k with
  | nil => rfl
  | cons z l ih =>
    change dir z (run l (0 : Field)) = 0
    rw [ih]
    ext
    simp [dir]

theorem jet_sub (hf : q.Smooth f) (hg : q.Smooth g) (i j k) (hp : p ∈ q.U) :
    q.jet (f-g) i j k p = q.jet f i j k p - q.jet g i j k p := by
  rw [eq_sub_iff_add_eq,← q.jet_add (f := f-g) (hf.sub hg) hg _ _ _ hp,sub_add_cancel]

theorem cd (sx : q.Smooth X) (e : EqOn (bracket X q.D) 0 q.U)
    (hf : q.Smooth f) : EqOn (dir q.D (dir X f)) (dir X (dir q.D f)) q.U := by
  intro p hp
  have h := q.commute sx q.sd hf hp
  unfold dir at h
  rw [e hp,Pi.zero_apply,map_zero] at h
  exact (sub_eq_zero.mp h).symm

theorem djet (hf : q.Smooth f) (i j k) :
    EqOn (dir q.D (q.jet f i j k)) (q.jet f i j (k+1)) q.U := by
  rw [← q.innerD]
  suffices h : ∀ l : List Vec, (∀ z ∈ l, z = q.X ∨ z = q.Y ∨ z = q.D) →
      EqOn (dir q.D (run l f)) (run l (dir q.D f)) q.U by
    apply h
    simp only [word,List.mem_append,List.mem_replicate]
    grind
  intro l
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons z l ih =>
    intro a
    have b : ∀ z ∈ l, z = q.X ∨ z = q.Y ∨ z = q.D :=
      fun _ he => a _ (List.mem_cons_of_mem _ he)
    have s : q.Smooth (run l f) := by
      refine q.run_smooth hf ?_
      intro v hv
      rcases b v hv with rfl | rfl | rfl
      · exact q.sx
      · exact q.sy
      · exact q.sd
    refine EqOn.trans ?_ (q.dir_eq (ih b) z)
    rcases a z (by simp) with rfl | rfl | rfl
    · exact q.cd q.sx q.xd s
    · exact q.cd q.sy q.yd s
    · exact fun _ _ => rfl

theorem jetY (hf : q.Smooth f) (i j k) :
    EqOn (q.jet (dir q.Y f) i j k) (q.jet f i (j+1) k) q.U := by
  induction k generalizing f with
  | zero => rw [q.innerY]; exact fun _ _ => rfl
  | succ k ih =>
    rw [← q.innerD,← q.innerD f]
    exact (q.jet_eq (q.cd q.sy q.yd hf) _ _ _).trans (ih (q.dir_smooth hf q.sd))

theorem jetX0 (hf : q.Smooth f) (i j) (hp : p ∈ q.U) :
    q.jet (dir q.X f) i j 0 p = q.jet f (i+1) j 0 p - j * q.jet f i j 0 p := by
  induction j generalizing f with
  | zero => simp [q.innerX]
  | succ j ih =>
    have e : EqOn (dir q.Y (dir q.X f)) (dir q.X (dir q.Y f) - dir q.Y f) q.U := by
      intro y hy
      have h := q.commute q.sx q.sy hf hy
      unfold dir at h
      rw [q.xy hy] at h
      rw [Pi.sub_apply]
      unfold dir
      linear_combination -h
    have sy := q.dir_smooth hf q.sy
    rw [← q.innerY,q.jet_eq e _ _ _ hp,q.jet_sub (q.dir_smooth sy q.sx) sy _ _ _ hp,
      ih sy,q.innerY,q.innerY,Nat.cast_add,Nat.cast_one]
    ring

theorem jetX (hf : q.Smooth f) (i j k) (hp : p ∈ q.U) :
    q.jet (dir q.X f) i j k p = q.jet f (i+1) j k p - j * q.jet f i j k p := by
  induction k generalizing f with
  | zero => exact q.jetX0 hf _ _ hp
  | succ k ih =>
    rw [← q.innerD,← q.innerD f,← q.innerD f,q.jet_eq (q.cd q.sx q.xd hf) _ _ _ hp]
    exact ih (q.dir_smooth hf q.sd)

end Basis

end

end QS.CoreZero.Cylinder
