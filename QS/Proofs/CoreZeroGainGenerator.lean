module

public import QS.Proofs.CoreZeroGainCoreDirection
import QS.Proofs.CoreVariationSecond
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Differentiate the commutation of K and B in a transverse
direction. The derivatives of both transverse coefficients of K
vanish at the core. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {x : E3} {Y Z X : VF} {a : RF}

theorem dScale (X : VF) (s : r.frame.Smooth a) (t : r.frame.Smooth Y) (h : x ∈ r.frame.patch) :
    D X (a • Y) x = a x • D X Y x + D X a x • Y x := by
  unfold D
  rw [fderiv_smul (r.frame.df s h) (r.frame.df t h)]
  simp [add_comm]

theorem dPlus (X : VF) (s : r.frame.Smooth Y) (t : r.frame.Smooth Z) (h : x ∈ r.frame.patch) :
    D X (Y+Z) x = D X Y x + D X Z x := by
  unfold D
  rw [fderiv_add (r.frame.df s h) (r.frame.df t h)]
  rfl

theorem turnGrad : EqOn (D r.b.B r.b.K)
    (r.q • r.grad + r.g • D r.N r.b.B + r.h • D r.L r.b.B) r.frame.patch := by
  intro x h
  have t := r.frame.resolve h (r.b.K x)
  have d : r.b.K x = r.q x • r.b.B x + r.g x • r.N x + r.h x • r.L x := by
    refine t.trans ?_
    have k : r.q x • r.b.B x = inner ℝ (r.b.K x) (r.frame.T x) • r.frame.T x := by
      change r.q x • r.frame.b.B x = _
      rw [r.q_eq h,← r.frame.speed_smul h,smul_smul,div_mul_cancel₀ _ (r.frame.speed_ne h)]
      exact congrArg (· • r.frame.T x) (real_inner_comm (r.b.K x) (r.frame.T x))
    rw [k]
    rfl
  have u : D r.b.B r.b.K x = fderiv ℝ r.b.B x (r.b.K x) := (r.frame.B_exact h).symm
  rw [u,d,map_add,map_add,map_smul,map_smul,map_smul,r.hw.setting.field_accel
    (r.hw.within h.1)]
  rfl

theorem coreTurn (h : x ∈ r.b.Γ) :
    D r.b.B r.b.K x = r.q x • r.grad x := by
  have a := r.turnGrad (r.frame.core h)
  change D r.b.B r.b.K x = r.q x • r.grad x + r.g x • D r.N r.b.B x + r.h x • D r.L r.b.B x at a
  simpa only [r.vanishG.onCore h,r.vanishH.onCore h,zero_smul,add_zero] using a

theorem coreTurnDiff (s : r.frame.Smooth X) (h : x ∈ r.b.Γ) :
    D X (D r.b.B r.b.K) x = r.q x • D X r.grad x + D X r.q x • r.grad x := by
  have hx := r.frame.core h
  have n : r.frame.Smooth (D r.N r.b.B) := r.frame.dir r.frame.sB r.frame.sN
  have l : r.frame.Smooth (D r.L r.b.B) := r.frame.dir r.frame.sB r.frame.sL
  have p : r.frame.Smooth (r.q • r.grad) := r.sQ.smul r.sGrad
  have a : r.frame.Smooth (r.g • D r.N r.b.B) := r.sg.smul n
  have b : r.frame.Smooth (r.h • D r.L r.b.B) := r.sh.smul l
  have g := (Vanish.small (r.frame.dir r.sg s) (r.dg_small s)).onCore h
  have k := (Vanish.small (r.frame.dir r.sh s) (r.dh_small s)).onCore h
  have w : r.frame.Smooth (r.q • r.grad + r.g • D r.N r.b.B) := p.add a
  rw [r.frame.d_eq X r.turnGrad hx,r.dPlus X w b hx,r.dPlus X p a hx,
    r.dScale X r.sQ r.sGrad hx,r.dScale X r.sg n hx,r.dScale X r.sh l hx,
    g,k,r.vanishG.onCore h,r.vanishH.onCore h]
  simp only [zero_smul,
    add_zero]

theorem coreHessian (s : r.frame.Smooth X) (p : r.Parallel (D X r.b.B)) (h : x ∈ r.b.Γ) :
    D X r.grad x = (3*(D X r.frame.pressure x/r.sqSpeed x)) • r.grad x := by
  have hx := r.frame.core h
  have a : r.frame.Smooth r.b.B := r.frame.sB
  have k : r.frame.Smooth r.b.K := r.frame.sK
  have e := r.frame.d_D X a k hx
  have w : D (D X r.b.B) r.b.K x =
      (D X r.frame.pressure x/r.sqSpeed x) • D r.b.B r.b.K x := by
    change fderiv ℝ r.b.K x (D X r.b.B x) = _
    rw [r.dbAt p h,map_smul]; rfl
  rw [r.flat2 h,zero_apply,zero_apply,zero_add,w,r.coreTurn h,
    r.coreTurnDiff s h,r.quotientAt X h] at e
  apply (smul_right_injective E3 (r.q_ne hx))
  dsimp only
  rw [eq_sub_of_add_eq e]
  module

end Run


end
end QS.CoreZero.Orbit
