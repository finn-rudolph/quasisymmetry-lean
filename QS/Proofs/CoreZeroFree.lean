module

public import QS.Proofs.CoreZeroConnection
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

/-! Take the Euclidean trace in the moving frame to obtain the exact incompressibility equation. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

theorem trace (hp : p ∈ c.U) :
    c.mat p (c.X p) (c.X p) + c.mat p (c.Y p) (c.Y p) + c.mat p (c.D p) (c.D p) = 0 := by
  let A := fderiv ℝ c.b.K p.2
  have h (i : Fin 3) :
      c.N p * partialDeriv c.b.K p.2 i i = c.X p i * A (c.X p) i +
      c.Y p i * A (c.Y p) i + c.D p i * A (c.D p) i := by
    have a := congrArg A (c.resolve_scaled hp (EuclideanSpace.single i 1))
    simp only [map_smul,map_add,EuclideanSpace.inner_single_left] at a
    have e := congrArg (fun v : E3 => v i) a
    simpa [partialDeriv,A,smul_eq_mul] using e
  have z := congrArg (c.N p * ·) (c.hw.setting.generator_solenoidal p.2 hp.1.2)
  rw [divergence_eq_sum3,mul_add,mul_add,h,h,h,mul_zero] at z
  change inner ℝ (A (c.X p)) (c.X p) + inner ℝ (A (c.Y p)) (c.Y p) +
    inner ℝ (A (c.D p)) (c.D p) = 0
  simp only [inner_eq_coords]
  linear_combination z

theorem free : c.m.Free := by
  intro p hp
  have z := c.trace hp
  have a := c.symA hp
  have d := c.symC hp
  have e := c.symE hp
  unfold sym at a d e
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (c.nn hp))
  simp only [Pi.add_apply,Pi.zero_apply]
  linear_combination 2*z - a - d - e

def chart : Chart c.b where
  q := c.basis
  m := c.m
  g := c.g
  k := c.k
  coords := c.coords
  free := c.free
  sg := c.sg
  sk := c.sk
  generator _ hp := c.generator hp
  fitted _ hp := c.initial hp

end Patch

end

end QS.CoreZero.Cylinder
