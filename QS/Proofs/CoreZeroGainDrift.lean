module

public import QS.Proofs.CoreZeroGainVector
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! The one-form α = n dΨ, where n is the angular current defect,
obeys L_H α = |B|² (K n) dΨ with H = |B|² K − (K·B) B. Both H
and its first derivatives vanish at the core. This allows induction
in the ordinary Taylor order without an estimate on n / M₁₄. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

variable (c : Patch)

def fieldSq := dot c.B c.B
def H : Spatial := c.fieldSq • c.K - dot c.K c.B • c.B
def axisVec (i : Fin 3) : Spatial := fun _ => EuclideanSpace.single i 1
def alpha (i : Fin 3) := c.defect * cart i c.ψ
def rate := dir (lift c.K) c.defect
def source (i : Fin 3) := c.rate * cart i c.ψ

theorem sSq : c.Sm c.fieldSq := c.sdot c.sB c.sB

theorem sq_ne {p : Pair} (hp : p ∈ c.U) : c.fieldSq p ≠ 0 :=
  (real_inner_self_pos.mpr (c.b.fill.equilibrium.nonzero _ hp.1.2.1)).ne'

theorem sH : c.Sm c.H := (c.sSq.smul c.sK).sub ((c.sdot c.sK c.sB).smul c.sB)
theorem sAlpha (i) : c.Sm (c.alpha i) := c.sdefect.mul (c.scart c.sψ i)
theorem sRate : c.Sm c.rate := c.basis.dir_smooth c.sdefect (c.slift c.sK)
theorem sSource (i) : c.Sm (c.source i) := c.sRate.mul (c.scart c.sψ i)

theorem H_short (i) : c.Short 1 (fun p => c.H p i) := by
  let v := fun p => cross (c.B p) (axisVec i p)
  have s : c.Sm v := contDiffOn_cross c.sB contDiffOn_const
  refine (Short.grad s).eq (c.scoord c.sH i) ?_
  intro p hp
  rw [c.diffψ v hp, fderiv_eq_inner_gradient, c.b.core.extended.primitive.gradient_eq _ hp.1.2.1]
  change inner ℝ (cross (c.B p) (c.K p)) (cross (c.B p) (axisVec i p)) = _
  rw [← inner_cross_eq,cross_cross_eq_left]
  change inner ℝ (c.H p) (EuclideanSpace.single i 1) = c.H p i
  rw [EuclideanSpace.inner_single_right]
  simp

theorem H_invariant : EqOn (dir (lift c.H) c.ψ) (fun _ => 0) c.U := by
  intro p hp
  rw [c.diffψ c.H hp,fderiv_eq_inner_gradient,c.b.core.extended.primitive.gradient_eq _ hp.1.2.1]
  change inner ℝ (cross (c.B p) (c.K p))
    (c.fieldSq p • c.K p - dot c.K c.B p • c.B p) = 0
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_cross_self_left,
    inner_cross_self_right,mul_zero,mul_zero,sub_zero]

theorem H_rate {p : Pair} (hp : p ∈ c.U) :
    dir (lift c.H) c.defect p = c.fieldSq p * c.rate p := by
  unfold rate dir lift
  rw [frozen (c.df c.sdefect hp),frozen (c.df c.sdefect hp)]
  change fderiv ℝ (currentDefect c.b.B c.b.Φ) p.2
    (c.fieldSq p • c.K p - dot c.K c.B p • c.b.B p.2) = _
  rw [map_sub,map_smul,map_smul,c.hw.identity.defect_transport _ hp.1.2.1,smul_zero,sub_zero]
  rfl

theorem H_commute (i) {p : Pair} (hp : p ∈ c.U) :
    dir (lift c.H) (cart i c.ψ) p = -dir (lift (dir (lift (axisVec i)) c.H)) c.ψ p := by
  let X : Vec := fun _ => (0,EuclideanSpace.single i 1)
  have k : c.Sm X := contDiffOn_const
  have e := c.basis.commute (c.slift c.sH) k c.sψ hp
  rw [c.basis.dir_eq c.H_invariant X hp,show dir X (fun _ => (0:ℝ)) p = 0 by simp [dir],
    sub_zero] at e
  change dir (lift c.H) (dir X c.ψ) p = _
  rw [e]
  have w : dir (lift c.H) X p = 0 := by simp [X,dir]
  simp only [bracket,dir,Pi.sub_apply,
    show fderiv ℝ X p (lift c.H p) = 0 from w,zero_sub,map_neg]
  rw [show fderiv ℝ (lift c.H) p (X p) = (0,dir X c.H p) from dLift (axisVec i) (c.df c.sH hp)]
  rfl

def Hder (i j : Fin 3) := cart i (fun p => c.H p j)

theorem rate_row (i) :
    EqOn (dir (lift c.H) (c.alpha i) +
      (c.Hder i 0 * c.alpha 0 + c.Hder i 1 * c.alpha 1 + c.Hder i 2 * c.alpha 2))
      (c.fieldSq * c.source i) c.U := by
  intro p hp
  let v := dir (lift (axisVec i)) c.H
  have t (j : Fin 3) : c.Hder i j p = v p j := fderiv_component (c.df c.sH hp) _ _
  simp only [Pi.add_apply,Pi.mul_apply,alpha,source,t,
    c.basis.dir_mul c.sdefect (c.scart c.sψ i) (lift c.H) hp,c.H_rate hp,c.H_commute i hp]
  change _ = c.fieldSq p * (c.rate p * cart i c.ψ p)
  have e : dir (lift v) c.ψ p = v p 0 * cart 0 c.ψ p +
      v p 1 * cart 1 c.ψ p + v p 2 * cart 2 c.ψ p := by
    simp only [cart,dir,lift_split v p,map_add,map_smul,smul_eq_mul]
  rw [show dir (lift (dir (lift (axisVec i)) c.H)) c.ψ p = _ from e]
  ring

end
end QS.CoreZero.Cylinder.Patch
