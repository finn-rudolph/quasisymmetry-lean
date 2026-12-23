module

public import QS.Proofs.CoreZeroGainCoreJets
public import QS.Proofs.CoreZeroGainVanishingTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Normal and binormal derivatives of B at the core. Both are
longitudinal and their longitudinal parts are determined by dH. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {x : E3} {X : VF}

theorem dbN : r.Parallel (D r.N r.b.B) :=
  Side.parallel ⟨r.frame.dir r.frame.sB r.frame.sN,r.smallNN,r.smallLN⟩

theorem dbL : r.Parallel (D r.L r.b.B) :=
  Side.parallel ⟨r.frame.dir r.frame.sB r.frame.sL,r.smallNL,r.smallLL⟩

theorem timePair (Y : VF) (h : x ∈ r.b.Γ) :
    r.timePart Y x*r.sqSpeed x = dot r.b.B Y x := by
  have hx := r.frame.core h
  change (inner ℝ (Y x) (r.frame.T x)/r.frame.speed x)*r.frame.speed x^2 =
    inner ℝ (r.frame.b.B x) (Y x)
  rw [pow_two,← mul_assoc,div_mul_cancel₀ _ (r.frame.speed_ne hx),← r.frame.speed_smul hx,
    real_inner_smul_left,real_inner_comm (Y x),mul_comm]

theorem dbAt (p : r.Parallel (D X r.b.B)) (h : x ∈ r.b.Γ) :
    D X r.b.B x = (D X r.frame.pressure x / r.sqSpeed x) • r.b.B x := by
  have e := r.timePair (D X r.b.B) h
  rw [← r.pressureAt X h] at e
  exact (p.at_core h).trans (congrArg (· • r.b.B x) ((eq_div_iff (r.coreSpeed h)).mpr e))

theorem coreGrad (h : x ∈ r.b.Γ) : r.grad x = r.c x • r.N x := by
  have hx := r.frame.core h
  have v := r.frame.resolve hx (r.grad x)
  have t : inner ℝ (r.grad x) (r.frame.T x) = 0 :=
    (r.grad_dot _ x).trans ((div_eq_zero_iff.mp (r.vanTime.onCore h)).resolve_right
      (r.frame.speed_ne hx))
  have l : inner ℝ (r.grad x) (r.frame.L x) = 0 :=
    (r.grad_dot _ x).trans (r.frame.no_vertical hx)
  have n : inner ℝ (r.grad x) (r.frame.N x) = r.c x := r.grad_dot _ x
  rw [t,l,n,zero_smul,zero_smul,zero_add,add_zero] at v
  exact v

theorem timeBracket (s : r.frame.Smooth X) (e : ∀ y ∈ r.frame.patch, dot r.b.B X y = 0)
    (h : x ∈ r.b.Γ) :
    r.timePart (bracket r.b.B X) x = -2*(D X r.frame.pressure x/r.sqSpeed x) := by
  have hx := r.frame.core h
  have u : dot r.b.B (D r.b.B X) x + dot (D r.b.B r.b.B) X x = 0 :=
    r.frame.constant_dot r.frame.sB s e hx
  have a : D r.b.B r.b.B x = r.grad x :=
    r.hw.setting.field_accel (r.hw.within hx.1)
  have g : dot (D r.b.B r.b.B) X x = D X r.frame.pressure x := by
    refine Eq.trans ?_ (r.grad_dot X x)
    unfold dot
    rw [a]
  rw [g] at u
  apply mul_right_cancel₀ (r.coreSpeed h)
  rw [r.timePair _ h,mul_assoc,div_mul_cancel₀ _ (r.coreSpeed h)]
  have w : dot r.b.B (bracket r.b.B X) x =
      dot r.b.B (D r.b.B X) x - dot r.b.B (D X r.b.B) x := inner_sub_right _ _ _
  rw [w,← r.pressureAt X h]
  linarith only [u]

theorem axisNormal : r.Vanish (r.timePart r.BN-(-2*r.bend)) := by
  refine Vanish.of_core ((r.sTime r.sBN).sub
    ((show r.frame.Smooth (-2:RF) from contDiffOn_const (c := (-2:ℝ))).mul r.sBend))
    fun _ h => sub_eq_zero.mpr ?_
  exact r.timeBracket r.frame.sN (fun _ k => r.frame.normal_orth k) h

theorem axisSide : r.Vanish (r.timePart r.BL) := by
  apply Vanish.of_core (r.sTime r.sBL)
  intro y h
  have a := r.timeBracket r.frame.sL (fun _ k => r.frame.binormal_orth k) h
  rw [r.frame.no_vertical (r.frame.core h),zero_div,mul_zero] at a
  exact a

end Run


end
end QS.CoreZero.Orbit
