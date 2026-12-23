module

public import QS.Proofs.CoreZeroComponents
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
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Identify the six scalar strains with the symmetric differential of the generator, using the
skewness of the comparison rotation. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

theorem split_deriv (v : Spatial) (hp : p ∈ c.U) :
    dir (lift v) (delta c.b) p =
      (c.m.u p • dir (lift v) c.X p + dir (lift v) c.m.u p • c.X p) +
      (c.m.w p • dir (lift v) c.Y p + dir (lift v) c.m.w p • c.Y p) +
      (c.m.h p • dir (lift v) c.D p + dir (lift v) c.m.h p • c.D p) := by
  have u : c.Sm (c.m.u • c.X) := (c.scomp c.sX).smul c.sX
  have w : c.Sm (c.m.w • c.Y) := (c.scomp c.sY).smul c.sY
  have h : c.Sm (c.m.h • c.D) := (c.scomp c.sD).smul c.sD
  have uw : c.Sm (c.m.u • c.X + c.m.w • c.Y) := u.add w
  have e := c.basis.dir_eq c.departure_eq (lift v) hp
  rw [e,dPlus _ (c.df uw hp) (c.df h hp),dPlus _ (c.df u hp) (c.df w hp),
    dSmul _ (c.df (f := c.m.u) c.m.su hp) (c.df c.sX hp),
    dSmul _ (c.df (f := c.m.w) c.m.sw hp) (c.df c.sY hp),
    dSmul _ (c.df (f := c.m.h) c.m.sh hp) (c.df c.sD hp)]

def mat (p : Pair) (x y : E3) := inner ℝ (fderiv ℝ c.b.K p.2 x) y
def sym (p : Pair) (x y : E3) := c.mat p x y + c.mat p y x

theorem sym_deriv (v w : Spatial) (hp : p ∈ c.U) :
    c.sym p (v p) (w p) =
      inner ℝ (dir (lift v) (delta c.b) p) (w p) + inner ℝ (dir (lift w) (delta c.b) p) (v p) := by
  rw [c.derivDelta v hp,c.derivDelta w hp,inner_sub_left,inner_sub_left,
    real_inner_comm (w p) (cross _ _),real_inner_comm (v p) (cross _ _),inner_cross_skew]
  unfold sym mat
  ring

theorem symA (hp : p ∈ c.U) :
    c.sym p (c.X p) (c.X p) = 2 * c.N p * c.m.A p := by
  rw [c.sym_deriv _ _ hp,c.split_deriv c.X hp,
    c.DXX hp,c.DXY hp,c.DXD hp]
  simp only [Motion.A,Pi.add_apply,inner_add_left,real_inner_smul_left,
    c.XX hp,c.YX,c.DX]
  change _ = 2 * c.N p * (dir (lift c.X) c.m.u p + c.m.u p)
  ring

theorem symB (hp : p ∈ c.U) :
    c.sym p (c.X p) (c.Y p) = c.N p * c.m.B p := by
  rw [c.sym_deriv _ _ hp,c.split_deriv c.X hp,c.split_deriv c.Y hp,
    c.DXX hp,c.DXY hp,c.DXD hp,c.DYX hp,c.DYY hp,c.DYD hp]
  simp only [Motion.B,Pi.add_apply,inner_add_left,real_inner_smul_left,
    inner_zero_left,c.XX hp,c.YY hp,c.XY,c.YX,c.DX,c.DY]
  change _ = c.N p * (dir (lift c.Y) c.m.u p + (dir (lift c.X) c.m.w p + c.m.w p))
  ring

theorem symC (hp : p ∈ c.U) :
    c.sym p (c.Y p) (c.Y p) = 2 * c.N p * c.m.C p := by
  rw [c.sym_deriv _ _ hp,c.split_deriv c.Y hp,
    c.DYX hp,c.DYY hp,c.DYD hp]
  simp only [Motion.C,inner_add_left,real_inner_smul_left,
    inner_zero_left,c.YY hp,c.XY,c.DY]
  change _ = 2 * c.N p * (dir (lift c.Y) c.m.w p)
  ring

theorem symE (hp : p ∈ c.U) :
    c.sym p (c.D p) (c.D p) = 2 * c.N p * c.m.E p := by
  rw [c.sym_deriv _ _ hp,c.split_deriv c.D hp,
    c.DDX hp,c.DDY hp,c.DDD hp]
  simp only [Motion.E,Pi.add_apply,inner_add_left,real_inner_smul_left,
    inner_neg_left,inner_zero_left,c.DD,c.XD,c.YD]
  change _ = 2 * c.N p * (c.m.u p + dir (lift c.D) c.m.h p)
  ring

theorem symF (hp : p ∈ c.U) :
    c.sym p (c.X p) (c.D p) = c.N p * c.m.F p := by
  rw [c.sym_deriv _ _ hp,c.split_deriv c.X hp,c.split_deriv c.D hp,
    c.DXX hp,c.DXY hp,c.DXD hp,c.DDX hp,c.DDY hp,c.DDD hp]
  simp only [Motion.F,Pi.add_apply,inner_add_left,real_inner_smul_left,
    inner_neg_left,inner_zero_left,c.XX hp,c.DD,c.XD,c.YX,c.DX,c.YD]
  change _ = c.N p * (dir (lift c.X) c.m.h p + dir (lift c.D) c.m.u p)
  ring

theorem symG (hp : p ∈ c.U) :
    c.sym p (c.Y p) (c.D p) = c.N p * c.m.G p := by
  rw [c.sym_deriv _ _ hp,c.split_deriv c.Y hp,c.split_deriv c.D hp,
    c.DYX hp,c.DYY hp,c.DYD hp,c.DDX hp,c.DDY hp,c.DDD hp]
  simp only [Motion.G,Pi.add_apply,inner_add_left,real_inner_smul_left,
    inner_neg_left,inner_zero_left,c.YY hp,c.DD,c.XD,c.XY,c.YD,c.DY]
  change _ = c.N p * (dir (lift c.Y) c.m.h p + dir (lift c.D) c.m.w p)
  ring

end Patch
end

end QS.CoreZero.Cylinder
