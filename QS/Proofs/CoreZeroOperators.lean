module

public import QS.Proofs.CoreZeroStrain
public import QS.Proofs.CoreZeroOrbit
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

/-! Differential operators on pairs consisting of the fit point and the moving point. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


abbrev Pair := E3 × E3
abbrev Field := Pair → ℝ
abbrev Vec := Pair → Pair

def dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : Vec) (f : Pair → E) (p : Pair) :=
  fderiv ℝ f p (Z p)

def bracket (X Y : Vec) := dir X Y - dir Y X

structure Basis where
  U : Set Pair
  op : IsOpen U
  X : Vec
  Y : Vec
  D : Vec
  sx : ContDiffOn ℝ ∞ X U
  sy : ContDiffOn ℝ ∞ Y U
  sd : ContDiffOn ℝ ∞ D U
  xy : EqOn (bracket X Y) Y U
  xd : EqOn (bracket X D) 0 U
  yd : EqOn (bracket Y D) 0 U

namespace Basis

variable (q : Basis) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Smooth (u : Pair → E) := ContDiffOn ℝ ∞ u q.U

def run (l : List Vec) (f : Pair → E) := l.foldr dir f

def word (i j k : ℕ) := List.replicate i q.X ++ List.replicate j q.Y ++ List.replicate k q.D

def jet (f : Pair → E) (i j k : ℕ) := run (q.word i j k) f

variable {X Y : Vec} {f g : Field} {p : Pair}

theorem df {u : Pair → E} (h : q.Smooth u) (hp : p ∈ q.U) : DifferentiableAt ℝ u p :=
  (h.contDiffAt (q.op.mem_nhds hp)).differentiableAt (by simp)

theorem dir_smooth {u : Pair → E} (h : q.Smooth u) (s : q.Smooth X) :
    q.Smooth (dir X u) :=
  (h.fderiv_of_isOpen q.op (by simp)).clm_apply s

theorem dir_eq {u v : Pair → E} (h : EqOn u v q.U) (X : Vec) : EqOn (dir X u) (dir X v) q.U :=
  fun _ hp => DFunLike.congr_fun (h.eventuallyEq_of_mem (q.op.mem_nhds hp)).fderiv_eq _

theorem dir_add (hf : q.Smooth f) (hg : q.Smooth g) (X : Vec) (hp : p ∈ q.U) :
    dir X (f+g) p = dir X f p + dir X g p := by
  rw [dir,fderiv_add (q.df hf hp) (q.df hg hp)]
  rfl

theorem dir_mul (hf : q.Smooth f) (hg : q.Smooth g) (X : Vec) (hp : p ∈ q.U) :
    dir X (f*g) p = dir X f p * g p + f p * dir X g p := by
  unfold dir
  rw [fderiv_mul (q.df hf hp) (q.df hg hp)]
  simp only [add_apply, smul_apply,smul_eq_mul]
  ring

theorem dir_twice {u : Pair → E} (X : Vec) (sy : q.Smooth Y) (h : q.Smooth u) (hp : p ∈ q.U) :
    dir X (dir Y u) p = fderiv ℝ (fderiv ℝ u) p (X p) (Y p) + dir (dir X Y) u p := by
  unfold dir
  rw [fderiv_clm_apply (q.df (h.fderiv_of_isOpen q.op (by simp)) hp) (q.df sy hp)]
  simp [add_comm]

theorem commute (sx : q.Smooth X) (sy : q.Smooth Y) (hf : q.Smooth f) (hp : p ∈ q.U) :
    dir X (dir Y f) p - dir Y (dir X f) p = dir (bracket X Y) f p := by
  rw [q.dir_twice X sy hf hp,q.dir_twice Y sx hf hp,
    (hf.contDiffAt (q.op.mem_nhds hp)).isSymmSndFDerivAt (by simp) (X p) (Y p)]
  simp [dir,bracket]

def Allowed (l : List Vec) : Prop := ∀ z ∈ l, q.Smooth z

theorem word_ok (i j k : ℕ) : q.Allowed (q.word i j k) := by
  intro z h
  simp only [word,List.mem_append,List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
  · exact q.sx
  · exact q.sy
  · exact q.sd

theorem run_smooth {l : List Vec} {u : Pair → E} (h : q.Smooth u) (a : q.Allowed l) :
    q.Smooth (run l u) := by
  induction l with
  | nil => exact h
  | cons z l ih =>
    exact q.dir_smooth (ih (fun _ e => a _ (List.mem_cons_of_mem _ e))) (a z (by simp))

theorem smooth {u : Pair → E} (h : q.Smooth u) (i j k : ℕ) : q.Smooth (q.jet u i j k) :=
  q.run_smooth h (q.word_ok _ _ _)

theorem run_eq {u v : Pair → E} (h : EqOn u v q.U) (l : List Vec) :
    EqOn (run l u) (run l v) q.U := by
  induction l with
  | nil => exact h
  | cons z l ih => exact q.dir_eq ih _

theorem run_add {l : List Vec} (a : q.Allowed l) (hf : q.Smooth f) (hg : q.Smooth g) :
    EqOn (run l (f+g)) (run l f + run l g) q.U := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons z l ih =>
    have ok : q.Allowed l := fun _ e => a _ (List.mem_cons_of_mem _ e)
    exact (q.dir_eq (ih ok) z).trans fun _ hp =>
      q.dir_add (q.run_smooth hf ok) (q.run_smooth hg ok) _ hp

theorem run_append (l m : List Vec) (u : Pair → E) :
    run (l++m) u = run l (run m u) := by simp only [run,List.foldr_append]

theorem innerD (f : Field) (i j k : ℕ) :
    q.jet (dir q.D f) i j k = q.jet f i j (k+1) := by
  rw [jet,jet,word,word,show List.replicate (k+1) q.D =
    List.replicate k q.D ++ [q.D] from List.replicate_succ',← List.append_assoc,run_append _ [_]]
  rfl

theorem innerY (f : Field) (i j : ℕ) :
    q.jet (dir q.Y f) i j 0 = q.jet f i (j+1) 0 := by
  simp only [jet,word,List.replicate_zero,List.append_nil]
  rw [List.replicate_succ',← List.append_assoc,run_append _ [_]]
  rfl

theorem innerX (f : Field) (i : ℕ) :
    q.jet (dir q.X f) i 0 0 = q.jet f (i+1) 0 0 := by
  simp only [jet,word,List.replicate_zero,List.append_nil]
  rw [List.replicate_succ',run_append]
  rfl

end Basis

end

end QS.CoreZero.Cylinder
