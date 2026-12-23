module

public import QS.Proofs.CoreZeroGainForceRate
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.CoreVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Two jets on the core. The rank-zero estimates supply dp = dA = 0.
Flatness of the circle generator is needed only to second order here. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable (r : Run) {x : E3}

theorem stationary (h : x ∈ r.b.Γ) :
    fderiv ℝ r.b.p x = 0 ∧ fderiv ℝ r.frame.A x = 0 := by
  obtain ⟨U,_,inc,_,C,_,e⟩ := r.hw.zero.estimates
  have m := (e x (inc h)).2
  rw [Metric.infDist_zero_of_mem h,zero_pow (by decide : 3 ≠ 0),mul_zero] at m
  have t : ‖fderiv ℝ r.b.p x‖ + ‖fderiv ℝ (angularPairing r.b.B r.b.K) x‖ ≤ 0 := by
    refine le_trans ?_ m
    apply le_trans _ (le_add_of_nonneg_right (norm_nonneg _))
    apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
    apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
    exact add_le_add (le_add_of_nonneg_left (norm_nonneg _)) le_rfl
  exact ⟨norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans t),
    norm_le_zero_iff.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans t)⟩

theorem flat2 (h : x ∈ r.b.Γ) : fderiv ℝ (fderiv ℝ r.b.K) x = 0 := by
  let R := rotationField r.b.o r.b.e
  have e : fderiv ℝ (r.b.K-R) =ᶠ[𝓝 x]
      fun y => fderiv ℝ r.b.K y - fderiv ℝ R x := by
    filter_upwards [r.frame.op.mem_nhds (r.frame.core h)] with y hy
    have m : DifferentiableAt ℝ r.b.K y := r.frame.df r.frame.sK hy
    have n : DifferentiableAt ℝ R y := differentiableAt_rot _ _ y
    rw [fderiv_sub m n]
    have u : fderiv ℝ R y = fderiv ℝ R x := by
      ext1 w
      unfold R
      rw [fderiv_rot_apply,fderiv_rot_apply]
    rw [u]
  have k := congrArg norm (r.b.flat x h (1+1))
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one,norm_zero,norm_eq_zero] at k
  change fderiv ℝ (fderiv ℝ (r.b.K-R)) x = 0 at k
  rw [e.fderiv_eq,fderiv_sub_const] at k
  exact k

theorem coreSpeed (h : x ∈ r.b.Γ) : r.sqSpeed x ≠ 0 :=
  (r.b.fill.equilibrium.strengthSq_pos (r.b.fill.axis.1 h)).ne'

theorem pressureAt (X : VF) (h : x ∈ r.b.Γ) :
    D X r.frame.pressure x = dot r.b.B (D X r.b.B) x := by
  have e := r.hw.setting.fderiv_H (r.hw.within (r.hw.around h)) (X x)
  rw [(r.stationary h).1,zero_apply,zero_add] at e
  exact e

theorem speedAt (X : VF) (h : x ∈ r.b.Γ) :
    D X r.sqSpeed x = 2*D X r.frame.pressure x := by
  rw [r.pressureAt X h]
  exact fderiv_strengthSq_apply' (r.frame.df r.frame.sB (r.frame.core h)) _

theorem quotientAt (X : VF) (h : x ∈ r.b.Γ) :
    D X r.q x = -2*(D X r.frame.pressure x/r.sqSpeed x)*r.q x := by
  have hx := r.frame.core h
  have m : EqOn (r.q*r.sqSpeed) r.frame.A r.frame.patch :=
    fun y hy => div_mul_cancel₀ _ (r.b.fill.equilibrium.strengthSq_pos (r.frame.sub hy)).ne'
  have k := r.frame.d_eq X m hx
  rw [r.frame.d_mul X r.sQ r.sSq hx,show D X r.frame.A x = 0 from
    DFunLike.congr_fun (r.stationary h).2 _,r.speedAt X h] at k
  apply mul_right_cancel₀ (r.coreSpeed h)
  rw [mul_right_comm _ (r.q x), mul_assoc (-2:ℝ),div_mul_cancel₀ _ (r.coreSpeed h)]
  linarith only [k]

end Run


end
end QS.CoreZero.Orbit
