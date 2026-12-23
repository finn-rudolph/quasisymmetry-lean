module

public import QS.Proofs.CoreZeroGainAcceleration
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The three real coefficients evaluated on a critical orbit. In particular the coefficient of
the normal velocity trace is twice Dc. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run)

theorem timeZero : r.here r.timeForce =ᶠ[sweep] 0 := by
  apply Cylinder.whole_period.mpr
  refine Eventually.of_forall fun i t ht => ?_
  let a := r.alt (fun _ => t) (fun _ => ht)
  have h : D a.T a.pressure (a.p i) = 0 := by
    change fderiv ℝ a.pressure (a.p i) (‖a.b.B (a.p i)‖⁻¹ • a.b.B (a.p i)) = 0
    rw [map_smul,show fderiv ℝ a.pressure (a.p i) (a.b.B (a.p i)) = 0 from a.hc.action i,
      smul_zero]
  exact div_eq_zero_iff.mpr (Or.inl h)

theorem gradHere : ∀ᶠ v in sweep, r.grad (r.sample v.1 v.2) =
    r.C v • r.N (r.sample v.1 v.2) := by
  filter_upwards [r.timeZero,r.location] with v e h
  let x := r.sample v.1 v.2
  have k := r.frame.resolve h.2 (r.grad x)
  have a : inner ℝ (r.grad x) (r.frame.T x) = 0 :=
    (r.grad_dot _ x).trans ((div_eq_zero_iff.mp e).resolve_right (r.frame.speed_ne h.2))
  have b : inner ℝ (r.grad x) (r.frame.L x) = 0 :=
    (r.grad_dot _ x).trans (r.frame.no_vertical h.2)
  have c : inner ℝ (r.grad x) (r.frame.N x) = r.C v := r.grad_dot _ x
  rw [a,b,c,zero_smul,zero_smul,zero_add,add_zero] at k
  exact k

theorem hereZ : r.here r.axZ =ᶠ[sweep] r.here r.frame.line₂ := by
  filter_upwards [r.timeZero,r.p₂_zero] with v h k
  change r.here r.frame.line₂ v + _*r.here r.p₂ v-r.here r.timeForce v*_ = _
  rw [h,k,Pi.zero_apply,mul_zero,zero_mul,sub_zero,add_zero]

theorem hereV : r.here r.axV =ᶠ[sweep] 2*r.here (D r.b.B r.c) := by
  filter_upwards [r.gradHere,r.timeZero,r.location] with v h e u
  let x := r.sample v.1 v.2
  have m : dot r.grad r.N = r.c := funext (r.grad_dot r.N)
  have k := r.frame.d_dot r.b.B r.sGrad r.frame.sN u.2
  have w : dot r.grad (D r.b.B r.frame.N) x = 0 := by
    unfold dot
    rw [show r.grad x = r.C v • r.N x from h,real_inner_smul_left]
    exact mul_eq_zero_of_right _ (r.frame.constant_self r.frame.sN (fun _ hx => r.frame.NN hx) u.2)
  change D r.b.B (dot r.grad r.N) x = dot r.grad (D r.b.B r.frame.N) x +
    dot r.changeGrad r.N x at k
  rw [m,w,zero_add] at k
  change 2*dot r.changeGrad r.N x - r.here r.timeForce v*r.c x = 2*D r.b.B r.c x
  rw [k,e,Pi.zero_apply,zero_mul,sub_zero]

theorem hereW : r.here r.axW =ᶠ[sweep] 2*r.Rw := by
  filter_upwards [r.gradHere,r.location] with v h u
  let x := r.sample v.1 v.2
  have k := r.frame.d_dot r.b.B r.sGrad r.frame.sL u.2
  have m : EqOn (dot r.grad r.frame.L) (fun _ => 0) r.frame.patch :=
    fun _ hx => (r.grad_dot _ _).trans (r.frame.no_vertical hx)
  rw [r.frame.d_eq _ m u.2] at k
  change D r.b.B (fun _ => (0:ℝ)) x = dot r.grad (D r.b.B r.L) x +
    dot r.changeGrad r.L x at k
  rw [show D r.b.B (fun _ => (0:ℝ)) x = 0 by simp [D],eq_comm] at k
  change 2*dot r.changeGrad r.L x = 2*(r.C v*(dot r.N (bracket r.L r.b.B) x-r.β x))
  rw [eq_neg_of_add_eq_zero_right k]
  simp only [dot,bracket,β,Pi.sub_apply,inner_sub_right]
  rw [show r.grad x = r.C v • r.N x from h,real_inner_smul_left]
  ring

end Run


end
end QS.CoreZero.Orbit
