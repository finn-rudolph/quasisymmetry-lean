module

public import QS.Defs.Frenet
public import QS.Defs.FillingExamples
public import QS.Defs.PhysicalMoments
import QS.Lib.FrenetCross
import QS.Lib.FrenetVec3
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Frenet data of the unit-speed unit circle `η(l) = (cos l, sin l, 0)` of the signed
witness of `ZeroHessianMoments`: curvature one, normal `-η`, binormal `e_z`, torsion zero, period
`2π`, image `Γ`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample Real
open scoped ContDiff

/-- The axis parametrization of the witness. -/
noncomputable def ηc : ℝ → E3 := fun l => !₂[cos l, sin l, 0]

theorem hasDerivAt_ηc (l : ℝ) : HasDerivAt ηc (!₂[-sin l, cos l, 0] : E3) l :=
  hasDerivAt_vec3 (hasDerivAt_cos l) (hasDerivAt_sin l) (hasDerivAt_const l 0)

theorem deriv_ηc : deriv ηc = fun l => (!₂[-sin l, cos l, 0] : E3) :=
  funext fun l => (hasDerivAt_ηc l).deriv

theorem hasDerivAt_deriv_ηc (l : ℝ) :
    HasDerivAt (deriv ηc) (!₂[-cos l, -sin l, 0] : E3) l := by
  rw [deriv_ηc]
  exact hasDerivAt_vec3 (hasDerivAt_sin l).neg (hasDerivAt_cos l) (hasDerivAt_const l 0)

theorem deriv_deriv_ηc : deriv (deriv ηc) = fun l => (!₂[-cos l, -sin l, 0] : E3) :=
  funext fun l => (hasDerivAt_deriv_ηc l).deriv

theorem curvature_ηc (l : ℝ) : Frenet.curvature ηc l = 1 := by
  unfold Frenet.curvature
  rw [deriv_deriv_ηc]
  apply norm_vec3_eq zero_le_one
  nlinarith [sin_sq_add_cos_sq l]

theorem curvature_ηc_fun : Frenet.curvature ηc = fun _ => 1 := funext curvature_ηc

theorem normal_ηc : Frenet.normal ηc = fun l => (!₂[-cos l, -sin l, 0] : E3) := by
  funext l
  unfold Frenet.normal
  rw [curvature_ηc, deriv_deriv_ηc, inv_one, one_smul]

theorem binormal_ηc (l : ℝ) : Frenet.binormal ηc l = (!₂[0, 0, 1] : E3) := by
  unfold Frenet.binormal
  rw [deriv_ηc, normal_ηc]
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2]
  nlinarith [sin_sq_add_cos_sq l]

theorem torsion_ηc (l : ℝ) : Frenet.torsion ηc l = 0 := by
  unfold Frenet.torsion
  have h : HasDerivAt (Frenet.normal ηc) (!₂[sin l, -cos l, 0] : E3) l := by
    rw [normal_ηc]
    have h0 : HasDerivAt (fun l => -cos l) (sin l) l := by
      convert (hasDerivAt_cos l).fun_neg using 1
      ring
    exact hasDerivAt_vec3 h0 (hasDerivAt_sin l).neg (hasDerivAt_const l 0)
  rw [binormal_ηc, h.deriv, inner_eq_coords]
  simp

theorem contDiff_ηc : ContDiff ℝ ∞ ηc :=
  contDiff_vec3 contDiff_cos contDiff_sin contDiff_const

theorem norm_deriv_ηc (l : ℝ) : ‖deriv ηc l‖ = 1 := by
  rw [deriv_ηc]
  apply norm_vec3_eq zero_le_one
  nlinarith [sin_sq_add_cos_sq l]

theorem W_ηc (l : ℝ) : Moments.W ηc l = (!₂[-cos l, -sin l, 0] : E3) := by
  unfold Moments.W
  rw [curvature_ηc, normal_ηc, inv_one, one_smul]

/-- Equal cosine and sine on `[0, 2π)` force equal angles. -/
theorem eq_of_cos_sin_eq {a b : ℝ} (ha : a ∈ Set.Ico 0 (2 * π))
    (hb : b ∈ Set.Ico 0 (2 * π)) (hc : cos a = cos b) (hs : sin a = sin b) : a = b := by
  have h : cos (a - b) = 1 := by
    rw [cos_sub, ← hc, ← hs]
    nlinarith [sin_sq_add_cos_sq a]
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [ha.1, hb.2]) (by linarith [ha.2, hb.1])).mp h
  linarith

theorem isClosedCurve_ηc : IsClosedCurve ηc (2 * π) where
  period_pos := by positivity
  periodic := fun l => by simp only [ηc, cos_add_two_pi, sin_add_two_pi]
  contDiff := contDiff_ηc.of_le (by simp)
  injOn := fun a ha b hb hab => by
    have h0 := congrArg (fun x : E3 => x 0) hab
    have h1 := congrArg (fun x : E3 => x 1) hab
    simp only [ηc] at h0 h1
    simp at h0 h1
    exact eq_of_cos_sin_eq ha hb h0 h1
  deriv_ne_zero := fun l h => by
    have := norm_deriv_ηc l
    rw [h, norm_zero] at this
    exact zero_ne_one this

theorem ηc_mem_Γ (l : ℝ) : ηc l ∈ Γ := by
  refine ⟨?_, by simp [ηc]⟩
  simp only [q, ηc]
  simp

theorem range_ηc : Set.range ηc = Γ := by
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    exact ηc_mem_Γ l
  · rintro ⟨hq, hz⟩
    have hq' : x 0 ^ 2 + x 1 ^ 2 = 1 := hq
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, cos θ = x 0 ∧ sin θ = x 1 := by
      have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + 1), sq_nonneg (x 0 - 1)]
      by_cases h1 : 0 ≤ x 1
      · refine ⟨arccos (x 0), cos_arccos hx0.1 hx0.2, ?_⟩
        rw [sin_arccos]
        have : 1 - x 0 ^ 2 = x 1 ^ 2 := by linarith
        rw [this, Real.sqrt_sq h1]
      · refine ⟨-arccos (x 0), by rw [cos_neg, cos_arccos hx0.1 hx0.2], ?_⟩
        rw [sin_neg, sin_arccos]
        have : 1 - x 0 ^ 2 = (-x 1) ^ 2 := by ring_nf; linarith
        rw [this, Real.sqrt_sq (by linarith)]
        ring
    refine ⟨θ, eq_of_coords ?_ ?_ ?_⟩
    · simp [ηc, hθ.1]
    · simp [ηc, hθ.2]
    · simp [ηc, hz]

end QS.ZeroMomentExample
