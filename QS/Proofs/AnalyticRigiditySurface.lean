module

public import QS.Proofs.AnalyticRigidityChart
public import QS.Proofs.AnalyticRigidityDefect
import QS.Lib.ConstantDirection
import QS.Lib.PeriodicProfile
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Quasisymmetry on a single surface (step A12)

On one compact connected level of a regular label: if the current is
tangent, the level has Boozer angles (steps A6 to A9). If moreover all
ratio defects vanish, then `|B|²` in angles is constant in a fixed
direction (step A10), so the strength is a periodic function of one integer
combination of the angles (step A11): the field is quasisymmetric there.
The hypotheses are imposed on the level itself, for any regular label near
it. This is used again for the levels of other analytic functions.
-/

public section

namespace QS.Analytic

open JointBoozer
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ}

/-- If `|B|²` in a joint chart is constant in a fixed nonzero direction,
the field is quasisymmetric on the surface. -/
theorem quasisymmetricOn_of_chart_null (hF : FrameHyp V B s)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t) B s X) {k : ℝ × ℝ} (hk : k ≠ 0)
    (hdir : ∀ u, fderiv ℝ (fun z => ‖B (X z)‖ ^ 2) u k = 0) :
    IsQuasisymmetricOn (leaf V s t) B s := by
  have hm (u) := (chart_mem hX u).1
  have hB := hF.field.comp_contDiff (chart_contDiff hF hX) hm
  let g (u : ℝ × ℝ) := ‖B (X u)‖
  have hg : ContDiff ℝ ∞ g := hB.norm ℝ fun u => hF.nonzero _ (hm u)
  have hdir' (u) : fderiv ℝ g u k = 0 := by
    have hd := (hg.differentiable (by simp) u).hasFDerivAt
    have he : fderiv ℝ (fun z => g z ^ 2) u k = 0 := hdir u
    rw [show (fun u => g u ^ 2) = g * g from funext (fun z => sq (g z)), (hd.mul hd).fderiv] at he
    simp only [add_apply, smul_apply, smul_eq_mul] at he
    have hp : g u ≠ 0 := norm_ne_zero_iff.mpr (hF.nonzero _ (hm u))
    exact (mul_eq_zero.mp (show g u * fderiv ℝ g u k = 0 by linarith)).resolve_left hp
  have hper : ∀ u v : ℝ × ℝ, SameAngle u.1 v.1 → SameAngle u.2 v.2 → g u = g v :=
    fun u v h₁ h₂ => congrArg (fun y => ‖B y‖) ((hX.fibers u v).mpr ⟨h₁, h₂⟩)
  obtain ⟨M, N, b, hc, hb, hp, he⟩ := exists_periodic_profile hg hper hk hdir'
  exact ⟨X, M, N, b, hX, hc, hb, hp, he⟩

/-- On a surface with a joint chart, quasisymmetry is equivalent to the
vanishing of one fixed nonzero combination `W_v(|B|²)` of the two slopes. -/
theorem quasisymmetricOn_iff_slope (hF : FrameHyp V B s)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t) B s X) :
    IsQuasisymmetricOn (leaf V s t) B s ↔
      ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∀ x ∈ leaf V s t, slope B s v x = 0 := by
  constructor
  · intro h
    obtain ⟨Z, k, hZ, hk, hdir⟩ := exists_chart_null hF h
    obtain ⟨A, hA⟩ := chart_basis hF hZ
    refine ⟨A k, (map_ne_zero_iff A A.injective).mpr hk, ?_⟩
    rw [← hZ.range_eq]
    rintro _ ⟨u, rfl⟩
    rw [← chart_slope hF hZ hA, hdir]
  · rintro ⟨v, hv, hdir⟩
    obtain ⟨A, hA⟩ := chart_basis hF hX
    refine quasisymmetricOn_of_chart_null hF hX ((map_ne_zero_iff A.symm A.symm.injective).mpr hv) ?_
    intro u
    rw [chart_slope hF hX hA, A.apply_symm_apply]
    exact hdir _ (chart_mem hX u)

/-- Vanishing ratio defects give a common null direction in the angle plane
(step A10) and hence a periodic profile in a primitive phase (step A11). -/
theorem quasisymmetricOn_of_ratioDefect (hF : FrameHyp V B s)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t) B s X)
    (h : ∀ v, ∀ x ∈ leaf V s t, ratioDefect B s v x = 0) :
    IsQuasisymmetricOn (leaf V s t) B s := by
  obtain ⟨A, hA⟩ := chart_basis hF hX
  have hm (u) := (chart_mem hX u).1
  have hB := hF.field.comp_contDiff (chart_contDiff hF hX) hm
  have hf : ContDiff ℝ 2 (fun u => ‖B (X u)‖ ^ 2) := (hB.norm_sq ℝ).of_le (by simp)
  obtain ⟨k, hk, hdir⟩ := exists_constant_direction hf (fun u v a b => by
    have H := chart_defect hF hX hA u v a b
    rw [h _ _ (chart_mem hX u), mul_zero] at H
    exact sub_eq_zero.mp H)
  exact quasisymmetricOn_of_chart_null hF hX hk hdir

/-- Steps A6 to A9 on one surface. A compact connected level on which the
field is divergence-free and the current tangent has Boozer angles. -/
theorem exists_jointChart_of_current (hF : FrameHyp V B s)
    (hdiv : ∀ x ∈ leaf V s t, divergence B x = 0)
    (hJ : ∀ x ∈ leaf V s t, inner ℝ (curl B x) (gradient s x) = 0)
    (hc : IsCompact (leaf V s t)) (hconn : IsConnected (leaf V s t)) :
    ∃ X, IsJointChart (leaf V s t) B s X := by
  have hex := fun x (hx : x ∈ leaf V s t) =>
    exists_frameMap_on hF (fun z hz => frame_comm_at hF hz.1 (hdiv z hz) (hJ z hz)) hc hx
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨Y, hY, -⟩ := hex x hx
  exact exists_jointChart hF hc hY (range_frameMap hF hc hconn hex hY)

/-- Step A12. A compact connected level on which the current is tangent and
all ratio defects vanish is quasisymmetric. -/
theorem quasisymmetricOn_of_current_ratio (hF : FrameHyp V B s)
    (hdiv : ∀ x ∈ V, divergence B x = 0)
    (hJ : ∀ x ∈ V, inner ℝ (curl B x) (gradient s x) = 0)
    (hc : IsCompact (leaf V s t)) (hconn : IsConnected (leaf V s t))
    (hE : ∀ v, ∀ x ∈ leaf V s t, ratioDefect B s v x = 0) :
    IsQuasisymmetricOn (leaf V s t) B s := by
  obtain ⟨X, hX⟩ := exists_jointChart_of_current hF (fun z hz => hdiv z hz.1)
    (fun z hz => hJ z hz.1) hc hconn
  exact quasisymmetricOn_of_ratioDefect hF hX hE

end QS.Analytic
