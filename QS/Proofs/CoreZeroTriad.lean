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

/-! The three orthogonal directions have common length equal to cylindrical radius. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

theorem De (p) : inner ℝ (c.D p) (c.e p) = 0 := inner_cross_self_left _ _
theorem Xe (p) : inner ℝ (c.X p) (c.e p) = 0 := inner_cross_self_right _ _
theorem XD (p) : inner ℝ (c.X p) (c.D p) = 0 := inner_cross_self_left _ _
theorem XY (p) : inner ℝ (c.X p) (c.Y p) = 0 := by
  rw [Y,real_inner_smul_right,c.Xe,mul_zero]
theorem DY (p) : inner ℝ (c.D p) (c.Y p) = 0 := by
  rw [Y,real_inner_smul_right,c.De,mul_zero]
theorem YX (p) : inner ℝ (c.Y p) (c.X p) = 0 := (real_inner_comm _ _).trans (c.XY p)
theorem YD (p) : inner ℝ (c.Y p) (c.D p) = 0 := (real_inner_comm _ _).trans (c.DY p)
theorem DX (p) : inner ℝ (c.D p) (c.X p) = 0 := (real_inner_comm _ _).trans (c.XD p)

theorem XX (hp : p ∈ c.U) : inner ℝ (c.X p) (c.X p) = c.N p := by
  rw [real_inner_self_eq_norm_sq,X,norm_cross_sq_eq,c.unit hp,c.De,c.radius]
  simp [ρ]

theorem YY (hp : p ∈ c.U) : inner ℝ (c.Y p) (c.Y p) = c.N p := by
  rw [Y,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,c.unit hp,c.radius]
  ring

theorem DD (p) : inner ℝ (c.D p) (c.D p) = c.N p := rfl

theorem xD (p) : cross (c.X p) (c.D p) = c.N p • c.e p := by
  rw [X,cross_cross_eq_left,real_inner_comm (c.D p) (c.e p),c.De,zero_smul,sub_zero]
  rfl

theorem xe (hp : p ∈ c.U) : cross (c.X p) (c.e p) = -c.D p := by
  rw [X,cross_cross_eq_left,c.De,real_inner_self_eq_norm_sq,c.unit hp]
  simp

theorem dY (p) : cross (c.D p) (c.Y p) = c.ρ p • c.X p := by rw [Y,cross_smul_right]; rfl

theorem yX (hp : p ∈ c.U) : cross (c.Y p) (c.X p) = c.ρ p • c.D p := by
  rw [Y,cross_smul_left,cross_swap,c.xe hp,neg_neg]

theorem resolve_scaled (hp : p ∈ c.U) (v : E3) :
    c.N p • v = inner ℝ v (c.X p) • c.X p + inner ℝ v (c.Y p) • c.Y p +
      inner ℝ v (c.D p) • c.D p := by
  have a := cross_cross_eq (c.X p) v (c.X p)
  have b : cross v (c.X p) = inner ℝ v (c.e p) • c.D p - inner ℝ v (c.D p) • c.e p :=
    cross_cross_eq _ _ _
  rw [b,cross_sub_right',cross_smul_right,c.xD,cross_smul_right,c.xe hp,c.XX hp,
    real_inner_comm v (c.X p)] at a
  rw [(eq_sub_iff_add_eq.mp a).symm,Y,real_inner_smul_right,c.radius]
  module

theorem resolve (hp : p ∈ c.U) (v : E3) :
    v = (inner ℝ v (c.X p) / c.N p) • c.X p + (inner ℝ v (c.Y p) / c.N p) • c.Y p +
      (inner ℝ v (c.D p) / c.N p) • c.D p := by
  have h := congrArg ((c.N p)⁻¹ • ·) (c.resolve_scaled hp v)
  rw [inv_smul_smul₀ (c.nn hp)] at h
  simpa only [smul_add,smul_smul,div_eq_inv_mul] using h

def coeff (V : Spatial) (v : E3) : Field := fun p => inner ℝ v (V p) / c.N p

theorem scoeff {V : Spatial} (s : c.Sm V) (v : E3) : c.Sm (c.coeff V v) :=
  (contDiffOn_const.inner ℝ s).div c.sN (fun _ h => c.nn h)

end Patch

end

end QS.CoreZero.Cylinder
