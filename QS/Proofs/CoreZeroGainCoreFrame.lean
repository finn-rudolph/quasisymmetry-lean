module

public import QS.Proofs.CoreZeroGainGenerator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Evaluate the force derivatives and the transverse connection
without extending circular agreement to higher field derivatives. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {x : E3} {X Y : VF}

theorem dotConstAt (X : VF) (s : r.frame.Smooth Y)
    (k : ∀ x ∈ r.frame.patch, dot Y Y x = 1) (h : x ∈ r.frame.patch) :
    dot Y (D X Y) x = 0 := by
  have e := r.frame.d_eq X (u := dot Y Y) (v := fun _ => (1:ℝ)) (fun _ h => k _ h) h
  rw [r.frame.d_dot X s s h,show D X (fun _ => (1:ℝ)) x = 0 by simp [D]] at e
  unfold dot at e ⊢
  rw [real_inner_comm (Y x)] at e
  linarith only [e]

theorem coreC (s : r.frame.Smooth X) (p : r.Parallel (D X r.b.B)) (h : x ∈ r.b.Γ) :
    D X r.c x = 3*(D X r.frame.pressure x/r.sqSpeed x)*r.c x := by
  have hx := r.frame.core h
  have n : r.frame.Smooth r.N := r.frame.sN
  have d := r.frame.d_dot X r.sGrad n hx
  have e : dot r.grad r.N = r.c := funext (r.grad_dot r.N)
  have u : dot r.grad (D X r.N) x = 0 := by
    have k := r.dotConstAt X n (fun _ v => r.frame.NN v) hx
    unfold dot at k ⊢
    rw [r.coreGrad h,real_inner_smul_left,k,mul_zero]
  rw [e,u,zero_add] at d
  unfold dot at d
  rw [r.coreHessian s p h,real_inner_smul_left] at d
  exact d.trans (congrArg (_ * ·) (r.grad_dot r.N x))

theorem gradNormal : r.Vanish (D r.N r.c-3*r.pivot) := by
  have s : r.frame.Smooth (3:RF) := contDiffOn_const (c := (3:ℝ))
  apply Vanish.of_core ((r.frame.dir r.sC r.frame.sN).sub (s.mul r.sPivot))
  intro y h
  have a : D r.N r.c y = 3*r.bend y*r.c y := r.coreC r.frame.sN r.dbN h
  change D r.N r.c y - 3*(r.c y*r.bend y) = 0
  rw [a]; ring

theorem gradVertical : r.Vanish (D r.L r.c) := by
  apply Vanish.of_core (r.frame.dir r.sC r.frame.sL)
  intro y h
  have k := r.coreC r.frame.sL r.dbL h
  rw [r.frame.no_vertical (r.frame.core h),zero_div,mul_zero,zero_mul] at k
  exact k

theorem turnZero (s : r.frame.Smooth X) (p : r.Parallel (D X r.b.B)) (h : x ∈ r.b.Γ) :
    dot r.N (D X r.L) x = 0 := by
  have hx := r.frame.core h
  have l : r.frame.Smooth r.L := r.frame.sL
  have k : EqOn (dot r.grad r.L) (fun _ => 0) r.frame.patch :=
    fun _ h => (r.grad_dot _ _).trans (r.frame.no_vertical h)
  have a := r.frame.d_eq X k hx
  rw [r.frame.d_dot X r.sGrad l hx,
    show D X (fun _ => (0:ℝ)) x = 0 by simp [D]] at a
  have u : dot r.grad r.L x = 0 := k hx
  unfold dot at a u ⊢
  rw [r.coreHessian s p h,real_inner_smul_left,u,mul_zero,add_zero,r.coreGrad h,real_inner_smul_left] at a
  exact (mul_eq_zero.mp a).resolve_left (r.frame.force_ne hx)

theorem axisCross : r.Parallel (bracket r.L r.N) := by
  have n : r.frame.Smooth r.N := r.frame.sN
  have l : r.frame.Smooth r.L := r.frame.sL
  have t := r.frame.sBracket l n
  refine ⟨t,Vanish.of_core (r.frame.prod t n) ?_,Vanish.of_core (r.frame.prod t l) ?_⟩
  · intro y h
    have a := r.dotConstAt r.L n (fun _ v => r.frame.NN v) (r.frame.core h)
    have b := r.turnZero n r.dbN h
    simp only [horizontal,bracket,dot,Pi.sub_apply,inner_sub_left] at a b ⊢
    rw [real_inner_comm (r.N y),real_inner_comm (r.N y) (D r.N r.L y),a,b,sub_zero]
  intro y h
  have hx := r.frame.core h
  have a := r.dotConstAt r.N l (fun _ v => r.frame.unitL v) hx
  have b := r.turnZero l r.dbL h
  have e := r.frame.d_eq r.L (u := dot r.L r.N) (v := fun _ => (0:ℝ))
    (fun _ _ => r.frame.orth _) hx
  rw [r.frame.d_dot r.L l n hx,show D r.L (fun _ => (0:ℝ)) y = 0 by simp [D]] at e
  simp only [verticalPart,bracket,dot,Pi.sub_apply,inner_sub_left] at a b e ⊢
  rw [real_inner_comm (r.N y),b,add_zero] at e
  rw [real_inner_comm (r.L y),real_inner_comm (r.L y) (D r.N r.L y),a,e,sub_zero]

theorem axisTerms : r.AxisTerms :=
  ⟨r.gradNormal,r.gradVertical,r.axisNormal,r.axisSide,r.axisCross⟩

end Run


end
end QS.CoreZero.Orbit
