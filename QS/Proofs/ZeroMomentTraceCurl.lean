module

public import QS.Proofs.ZeroMomentTraceCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.LinearCombination

/-! Curl calculus for the current identities. General, no field.

* `curl_congr`, `curl_add`, `curl_smul` (`curl (f X) = f curl X + ∇f × X`).
* `sum_frame_bilin`: `Σ_u M(u, u)` over an oriented orthonormal frame does not depend on the
  frame, for a bilinear `M : E3 → E3 → E3`; `sum_frame_bilin_std` compares with the standard
  basis.
* `curlCLM_comp_curlCLM`: for a symmetric `M` with `tr M(v, ·) = 0` (`M = D²X`, `div X = 0`),
  `curl curl X = -Σ_j M(e_j, e_j)`, i.e. `ΔX = -curl curl X`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

theorem curl_congr {X Y : E3 → E3} {z : E3} (h : X =ᶠ[𝓝 z] Y) : curl X z = curl Y z := by
  rw [curl_eq_curlCLM, curl_eq_curlCLM]
  simp only
  rw [h.fderiv_eq]

theorem curl_add {X Y : E3 → E3} {z : E3} (hX : DifferentiableAt ℝ X z)
    (hY : DifferentiableAt ℝ Y z) : curl (fun y => X y + Y y) z = curl X z + curl Y z := by
  rw [curl_eq_curlCLM, curl_eq_curlCLM, curl_eq_curlCLM]
  simp only
  rw [fderiv_fun_add hX hY, map_add]

theorem curl_smul {f : E3 → ℝ} {X : E3 → E3} {z : E3} (hf : DifferentiableAt ℝ f z)
    (hX : DifferentiableAt ℝ X z) :
    curl (fun y => f y • X y) z = f z • curl X z + cross (gradient f z) (X z) := by
  rw [curl_eq_curlCLM, curl_eq_curlCLM]
  simp only
  rw [fderiv_fun_smul hf hX, map_add, map_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp [curlCLM_apply, cross_apply_zero, cross_apply_one, cross_apply_two, gradient_apply]

/-- The standard basis is an oriented orthonormal frame. -/
theorem cross_single_zero_one :
    cross (EuclideanSpace.single 0 (1 : ℝ) : E3) (EuclideanSpace.single 1 1) =
      EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two]

/-- `Σ_u M(u, u)` is the same in any two oriented orthonormal frames. -/
theorem sum_frame_bilin (M : E3 →L[ℝ] E3 →L[ℝ] E3) {t n t' n' : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (ht' : ‖t'‖ = 1) (hn' : ‖n'‖ = 1)
    (htn' : inner ℝ t' n' = 0) :
    M t t + M n n + M (cross t n) (cross t n) =
      M t' t' + M n' n' + M (cross t' n') (cross t' n') := by
  ext i
  let J : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A : E3 →L[ℝ] E3 :=
    J.comp ((ContinuousLinearMap.compL ℝ E3 E3 ℝ (EuclideanSpace.proj i)).comp M)
  have key : ∀ u v : E3, inner ℝ (A u) v = M u v i := by
    intro u v
    show inner ℝ ((InnerProductSpace.toDual ℝ E3).symm _) v = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have h1 := traceCLM_frame ht hn htn A
  have h2 := traceCLM_frame ht' hn' htn' A
  rw [key, key, key] at h1 h2
  simp only [PiLp.add_apply]
  rw [← h1, ← h2]

/-- `Σ_u M(u, u)` in a frame is the sum over the standard basis. -/
theorem sum_frame_bilin_std (M : E3 →L[ℝ] E3 →L[ℝ] E3) {t n : E3} (ht : ‖t‖ = 1)
    (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    M t t + M n n + M (cross t n) (cross t n) =
      M (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        M (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
        M (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
  rw [sum_frame_bilin M ht hn htn (t' := EuclideanSpace.single 0 1)
    (n' := EuclideanSpace.single 1 1) (by simp) (by simp)
    (by rw [EuclideanSpace.inner_single_left]; simp), cross_single_zero_one]

/-- `curl curl X = -ΔX` for `M = D²X` symmetric with `tr M(v, ·) = 0`. -/
theorem curlCLM_comp_curlCLM (M : E3 →L[ℝ] E3 →L[ℝ] E3) (hs : ∀ u v, M u v = M v u)
    (htr : ∀ v, traceCLM (M v) = 0) :
    curlCLM (curlCLM.comp M) =
      -(M (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        M (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
        M (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)) := by
  have t0 := htr (EuclideanSpace.single 0 1)
  have t1 := htr (EuclideanSpace.single 1 1)
  have t2 := htr (EuclideanSpace.single 2 1)
  rw [traceCLM_apply] at t0 t1 t2
  have s01 := congrArg (fun w : E3 => w 1)
    (hs (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1))
  have s02 := congrArg (fun w : E3 => w 2)
    (hs (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1))
  have s10 := congrArg (fun w : E3 => w 0)
    (hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
  have s12 := congrArg (fun w : E3 => w 2)
    (hs (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1))
  have s20 := congrArg (fun w : E3 => w 0)
    (hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1))
  have s21 := congrArg (fun w : E3 => w 1)
    (hs (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1))
  simp only at s01 s02 s10 s12 s20 s21
  ext i
  fin_cases i <;> simp [curlCLM_apply] <;> linarith

end QS.ZeroMoment
