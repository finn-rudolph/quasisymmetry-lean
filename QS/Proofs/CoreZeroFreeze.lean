module

public import QS.Proofs.CoreZeroPatch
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

/-! Spatial directional derivatives coincide with the derivatives after fixing the fit point. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pair → E} {p : Pair}

theorem frozen (h : DifferentiableAt ℝ f p) (v : E3) :
    fderiv ℝ f p (0,v) = fderiv ℝ (fun x => f (p.1,x)) p.2 v := by
  have a : HasFDerivAt (fun y => (p.1,y)) ((0 : E3 →L[ℝ] E3).prod
      (ContinuousLinearMap.id ℝ E3)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (DFunLike.congr_fun (h.hasFDerivAt.comp p.2 a).fderiv v).symm

theorem dLift {v : Spatial} (u : Spatial) (h : DifferentiableAt ℝ v p) :
    dir (lift u) (lift v) p = (0,dir (lift u) v p) := by
  exact DFunLike.congr_fun ((hasFDerivAt_const (0:E3) p).prodMk h.hasFDerivAt).fderiv _

theorem dDot {u v : Spatial} (z : Vec) (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    dir z (dot u v) p = inner ℝ (u p) (dir z v p) + inner ℝ (dir z u p) (v p) :=
  fderiv_inner_apply ℝ hu hv _

theorem dSmul {a : Field} {v : Spatial} (z : Vec) (ha : DifferentiableAt ℝ a p)
    (hv : DifferentiableAt ℝ v p) :
    dir z (a • v) p = (a p) • dir z v p + (dir z a p) • v p := by
  unfold dir
  rw [fderiv_smul ha hv]
  simp [add_comm]

theorem dPlus {g : Pair → E} (z : Vec) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) : dir z (f+g) p = dir z f p + dir z g p := by
  unfold dir
  rw [fderiv_add hf hg]
  rfl

end

end QS.CoreZero.Cylinder
