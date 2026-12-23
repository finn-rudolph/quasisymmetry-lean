module

public import QS.Proofs.CoreZeroTriad
public import QS.Proofs.CoreZeroFreeze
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

/-! The connection coefficients in the nonunit cylindrical frame. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

theorem dD (v : Spatial) (hp : p ∈ c.U) :
    dir (lift v) c.D p = cross (c.e p) (v p) := by
  change fderiv ℝ c.D p (0,v p) = _
  rw [frozen (c.df c.sD hp)]
  exact fderiv_rot_apply (c.o p) (c.e p) p.2 (v p)

theorem dX (v : Spatial) (hp : p ∈ c.U) :
    dir (lift v) c.X p = cross (cross (c.e p) (v p)) (c.e p) := by
  change fderiv ℝ c.X p (0,v p) = _
  let L := -crossLeftCLM (c.e p)
  have e : (fun y => c.X (p.1,y)) = L ∘ fit c.b.K p.1 := by
    ext1 y
    exact (cross_swap _ _).trans (by simp [L,crossLeftCLM_apply,D,e])
  rw [frozen (c.df c.sX hp),e,fderiv_comp _ L.differentiableAt
    (show DifferentiableAt ℝ (fit c.b.K p.1) p.2 from differentiableAt_rot _ _ _)]
  rw [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,fit,fderiv_rot_apply]
  exact (show L _ = -cross (c.e p) (cross (c.e p) (v p)) by
    simp [L,Patch.e,crossLeftCLM_apply]).trans (cross_swap _ _).symm

theorem de (v : Spatial) (hp : p ∈ c.U) : dir (lift v) c.e p = 0 := by
  change fderiv ℝ c.e p (0,v p) = _
  rw [frozen (c.df c.se hp)]
  exact DFunLike.congr_fun (hasFDerivAt_const (c.e p) p.2).fderiv _

theorem dr (v : Spatial) (hp : p ∈ c.U) :
    2*c.ρ p * dir (lift v) c.ρ p =
      inner ℝ (c.D p) (dir (lift v) c.D p) + inner ℝ (dir (lift v) c.D p) (c.D p) := by
  have h : c.N = c.ρ * c.ρ := funext fun x => (c.radius x).trans (sq _)
  have a := dDot (lift v) (c.df c.sD hp) (c.df c.sD hp)
  rw [← a,show dot c.D c.D = c.N from rfl,h]
  unfold dir
  rw [fderiv_mul (c.df c.sr hp) (c.df c.sr hp)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem dY' (v : Spatial) (hp : p ∈ c.U) :
    dir (lift v) c.Y p = dir (lift v) c.ρ p • c.e p := by
  change dir _ (c.ρ • c.e) _ = _
  rw [dSmul _ (c.df c.sr hp) (c.df c.se hp),c.de v hp,smul_zero,zero_add]

theorem DXD (hp : p ∈ c.U) : dir (lift c.X) c.D p = c.D p := by
  rw [c.dD _ hp,cross_swap,c.xe hp,neg_neg]

theorem DDD (hp : p ∈ c.U) : dir (lift c.D) c.D p = -c.X p := by
  rw [c.dD _ hp,cross_swap]; rfl

theorem DYD (hp : p ∈ c.U) : dir (lift c.Y) c.D p = 0 := by
  rw [c.dD _ hp,Y,cross_smul_right,cross_self_eq_zero,smul_zero]

theorem DXX (hp : p ∈ c.U) : dir (lift c.X) c.X p = c.X p := by
  rw [c.dX _ hp,← c.dD _ hp,c.DXD hp]; rfl

theorem DDX (hp : p ∈ c.U) : dir (lift c.D) c.X p = c.D p := by
  rw [c.dX _ hp,← c.dD _ hp,c.DDD hp,cross_neg_left',c.xe hp,neg_neg]

theorem DYX (hp : p ∈ c.U) : dir (lift c.Y) c.X p = 0 := by
  rw [c.dX _ hp,← c.dD _ hp,c.DYD hp,cross_zero_left]

theorem DXr (hp : p ∈ c.U) : dir (lift c.X) c.ρ p = c.ρ p := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (c.rn hp))
  rw [c.dr _ hp,c.DXD hp,c.DD,c.radius]
  ring

theorem DDr (hp : p ∈ c.U) : dir (lift c.D) c.ρ p = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (c.rn hp))
  rw [c.dr _ hp,c.DDD hp,inner_neg_left,inner_neg_right,c.DX,c.XD]
  ring

theorem DYr (hp : p ∈ c.U) : dir (lift c.Y) c.ρ p = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (c.rn hp))
  rw [c.dr _ hp,c.DYD hp,inner_zero_left,inner_zero_right]
  ring

theorem DXY (hp : p ∈ c.U) : dir (lift c.X) c.Y p = c.Y p := by
  rw [c.dY' _ hp,c.DXr hp]; rfl

theorem DDY (hp : p ∈ c.U) : dir (lift c.D) c.Y p = 0 := by
  rw [c.dY' _ hp,c.DDr hp,zero_smul]

theorem DYY (hp : p ∈ c.U) : dir (lift c.Y) c.Y p = 0 := by
  rw [c.dY' _ hp,c.DYr hp,zero_smul]

def basis : Basis where
  U := c.U
  op := c.op
  X := lift c.X
  Y := lift c.Y
  D := lift c.D
  sx := c.slift c.sX
  sy := c.slift c.sY
  sd := c.slift c.sD
  xy := by
    intro p hp
    rw [bracket,Pi.sub_apply,dLift _ (c.df c.sY hp),dLift _ (c.df c.sX hp),
      c.DXY hp,c.DYX hp]
    exact sub_zero (lift c.Y p)
  xd := by
    intro p hp
    rw [bracket,Pi.sub_apply,dLift _ (c.df c.sD hp),dLift _ (c.df c.sX hp),
      c.DXD hp,c.DDX hp,sub_self]
    rfl
  yd := by
    intro p hp
    rw [bracket,Pi.sub_apply,dLift _ (c.df c.sD hp),dLift _ (c.df c.sY hp),
      c.DYD hp,c.DDY hp,sub_self]
    rfl

end Patch

end

end QS.CoreZero.Cylinder
