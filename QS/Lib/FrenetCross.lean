module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-! Cross-product algebra and calculus on `E3`, for the Frenet frame of `ClosedFrenetCircle`
(`statements/ClosedFrenetCircle.md`). Everything is proved in coordinates. -/

public section

namespace QS

theorem inner_eq_coords (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_sq_eq_coords (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

theorem cross_coord0 (v w : E3) : cross v w 0 = v 1 * w 2 - v 2 * w 1 := by
  simp [cross, cross_apply]

theorem cross_coord1 (v w : E3) : cross v w 1 = v 2 * w 0 - v 0 * w 2 := by
  simp [cross, cross_apply]

theorem cross_coord2 (v w : E3) : cross v w 2 = v 0 * w 1 - v 1 * w 0 := by
  simp [cross, cross_apply]

theorem eq_of_coords {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i <;> assumption

theorem cross_add_left' (u v w : E3) : cross (u + v) w = cross u w + cross v w := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_add_right' (u v w : E3) : cross u (v + w) = cross u v + cross u w := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_smul_left' (a : ℝ) (u v : E3) : cross (a • u) v = a • cross u v := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_smul_right' (a : ℝ) (u v : E3) : cross u (a • v) = a • cross u v := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_sub_left' (u v w : E3) : cross (u - v) w = cross u w - cross v w := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_sub_right' (u v w : E3) : cross u (v - w) = cross u v - cross u w := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_neg_left' (u v : E3) : cross (-u) v = -cross u v := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_swap (u v : E3) : cross u v = -cross v u := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

theorem cross_self_eq_zero (u : E3) : cross u u = 0 := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2] <;> ring

/-- The vector triple product `u × (v × w) = ⟨u, w⟩ v - ⟨u, v⟩ w`. -/
theorem cross_cross_eq (u v w : E3) :
    cross u (cross v w) = inner ℝ u w • v - inner ℝ u v • w := by
  apply eq_of_coords <;> simp [cross_coord0, cross_coord1, cross_coord2, inner_eq_coords] <;> ring

theorem inner_cross_self_left (u v : E3) : inner ℝ (cross u v) u = 0 := by
  simp [cross_coord0, cross_coord1, cross_coord2, inner_eq_coords]
  ring

theorem inner_cross_self_right (u v : E3) : inner ℝ (cross u v) v = 0 := by
  simp [cross_coord0, cross_coord1, cross_coord2, inner_eq_coords]
  ring

/-- Lagrange's identity. -/
theorem norm_cross_sq_eq (u v : E3) :
    ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  simp only [norm_sq_eq_coords, inner_eq_coords, cross_coord0, cross_coord1, cross_coord2]
  ring

/-- An orthonormal pair `T, N` and `T × N` span `E3`. -/
theorem eq_frame_sum {T N : E3} (hT : ‖T‖ = 1) (hN : ‖N‖ = 1) (hTN : inner ℝ T N = 0) (v : E3) :
    v = inner ℝ v T • T + inner ℝ v N • N + inner ℝ v (cross T N) • cross T N := by
  have ha := norm_sq_eq_coords T
  have hb := norm_sq_eq_coords N
  rw [hT] at ha
  rw [hN] at hb
  rw [inner_eq_coords] at hTN
  apply eq_of_coords <;>
    simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  · linear_combination
      (-v 0 + (v 0 * N 0 + v 1 * N 1 + v 2 * N 2) * N 0) * ha.symm +
      (-(T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2) * v 0 + (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * T 0) * hb.symm +
      ((T 0 * N 0 + T 1 * N 1 + T 2 * N 2) * v 0 - (v 0 * N 0 + v 1 * N 1 + v 2 * N 2) * T 0 -
        (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * N 0) * hTN
  · linear_combination
      (-v 1 + (v 0 * N 0 + v 1 * N 1 + v 2 * N 2) * N 1) * ha.symm +
      (-(T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2) * v 1 + (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * T 1) * hb.symm +
      ((T 0 * N 0 + T 1 * N 1 + T 2 * N 2) * v 1 - (v 0 * N 0 + v 1 * N 1 + v 2 * N 2) * T 1 -
        (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * N 1) * hTN
  · linear_combination
      (-v 2 + (v 0 * N 0 + v 1 * N 1 + v 2 * N 2) * N 2) * ha.symm +
      (-(T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2) * v 2 + (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * T 2) * hb.symm +
      ((T 0 * N 0 + T 1 * N 1 + T 2 * N 2) * v 2 - (v 0 * N 0 + v 1 * N 1 + v 2 * N 2) * T 2 -
        (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * N 2) * hTN

/-- The cross product as a continuous bilinear map. -/
private noncomputable def crossCLM : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ cross cross_add_left' cross_smul_left' cross_add_right' cross_smul_right')

private theorem crossCLM_apply (u v : E3) : crossCLM u v = cross u v := by
  simp [crossCLM]

/-- Leibniz rule for the cross product of two curves. -/
theorem hasDerivAt_cross {u v : ℝ → E3} {u' v' : E3} {x : ℝ} (hu : HasDerivAt u u' x)
    (hv : HasDerivAt v v' x) :
    HasDerivAt (fun s => cross (u s) (v s)) (cross (u x) v' + cross u' (v x)) x := by
  have h := crossCLM.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hv)
  simpa only [crossCLM_apply] using h

theorem continuous_cross {u v : ℝ → E3} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun s => cross (u s) (v s) := by
  refine (crossCLM.continuous₂.comp (hu.prodMk hv)).congr fun s => ?_
  simp [crossCLM_apply]

end QS
