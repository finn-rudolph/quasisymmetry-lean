module

public import QS.Proofs.CoreZeroFree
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

/-! The three angular strain rows are smooth multiples of the scalar current defect. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

def defect : Field := fun p => currentDefect c.b.B c.b.Φ p.2

def ψ : Field := fun p => c.b.Ψ p.2

theorem sψ : c.Sm c.ψ := c.b.core.extended.primitive.smooth.comp contDiffOn_snd
  fun _ hp => hp.1.2.1

theorem sdefect : c.Sm c.defect := c.hw.identity.defect_smooth.comp contDiffOn_snd
  fun _ hp => hp.1.2.1

theorem diffψ (v : Spatial) (hp : p ∈ c.U) :
    dir (lift v) c.ψ p = fderiv ℝ c.b.Ψ p.2 (v p) := frozen (c.df c.sψ hp) _

theorem resolveB (hp : p ∈ c.U) : c.N p • c.B p = c.d p •
    (c.g p • c.X p + c.k p • c.Y p + c.D p) := by
  rw [c.resolve_scaled hp (c.B p),smul_add,smul_add,smul_smul,smul_smul,
    g,k,Pi.div_apply,Pi.div_apply,mul_div_cancel₀ _ (c.dn hp),mul_div_cancel₀ _ (c.dn hp)]
  rfl

theorem pair (v : Spatial) (hp : p ∈ c.U) :
    c.sym p (c.B p) (v p) = -c.defect p * dir (lift v) c.ψ p := by
  have e : fderiv ℝ c.b.B p.2 (c.b.K p.2) = fderiv ℝ c.b.K p.2 (c.b.B p.2) :=
    sub_eq_zero.mp (c.hw.setting.commute _ hp.1.2)
  have r := c.hw.identity.lie_eq _ hp.1.2.1 (v p)
  rw [lieMagneticForm,e,real_inner_comm (fderiv ℝ c.b.K p.2 (v p))] at r
  rw [c.diffψ v hp]
  exact r

theorem contract (v : Spatial) (hp : p ∈ c.U) :
    c.N p * (-c.defect p * dir (lift v) c.ψ p) =
    c.d p * (c.g p * c.sym p (c.X p) (v p) + c.k p * c.sym p (c.Y p) (v p) +
      c.sym p (c.D p) (v p)) := by
  rw [← c.pair v hp]
  have s : c.sym p (c.N p • c.B p) (v p) = c.N p * c.sym p (c.B p) (v p) := by
    simp only [sym,mat,map_smul,real_inner_smul_left,real_inner_smul_right,mul_add]
  rw [← s,c.resolveB hp]
  simp only [sym,mat,map_smul,map_add,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem swap (p : Pair) (x y : E3) : c.sym p x y = c.sym p y x := add_comm _ _

def multiplier (v : Spatial) := (-dir (lift v) c.ψ) / c.d

theorem smultr {v : Spatial} (sv : c.Sm v) : c.Sm (c.multiplier v) :=
  (c.basis.dir_smooth c.sψ (c.slift sv)).neg.div c.sd fun _ hp => c.dn hp

theorem rowF : EqOn (c.m.rowF c.g c.k) (c.multiplier c.X * c.defect) c.U := by
  intro p hp
  have h := c.contract c.X hp
  rw [c.swap _ (c.Y p) _,c.swap _ (c.D p) _,c.symA hp,c.symB hp,c.symF hp] at h
  simp only [Motion.rowF,multiplier,Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.neg_apply]
  rw [div_mul_eq_mul_div,eq_div_iff (c.dn hp)]
  apply mul_left_cancel₀ (c.nn hp)
  linear_combination -h

theorem rowG : EqOn (c.m.rowG c.g c.k) (c.multiplier c.Y * c.defect) c.U := by
  intro p hp
  have h := c.contract c.Y hp
  rw [c.swap _ (c.D p) _,c.symB hp,c.symC hp,c.symG hp] at h
  simp only [Motion.rowG,multiplier,Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.neg_apply]
  rw [div_mul_eq_mul_div,eq_div_iff (c.dn hp)]
  apply mul_left_cancel₀ (c.nn hp)
  linear_combination -h

theorem rowE : EqOn (c.m.rowE c.g c.k) (c.multiplier c.D * c.defect) c.U := by
  intro p hp
  have h := c.contract c.D hp
  rw [c.symF hp,c.symG hp,c.symE hp] at h
  simp only [Motion.rowE,multiplier,Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.neg_apply]
  rw [div_mul_eq_mul_div,eq_div_iff (c.dn hp)]
  apply mul_left_cancel₀ (c.nn hp)
  linear_combination -h

end Patch
end

end QS.CoreZero.Cylinder
