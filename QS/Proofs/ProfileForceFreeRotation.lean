module

public import QS.Defs.Rotation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! Rodrigues rotations for the force-free conclusion of `QS.Rigidity`.
For a unit axis the rotation `rotateVector e v` preserves the inner product and the cross
product; the affine rotation `rotatePoint o e v` has derivative `rotateVector e v`, and its
velocity at angle zero is the generator `e × (x - o)`. -/

public section

namespace QS
namespace ProfileForceFree

theorem rotateVector_apply (e : E3) (v : ℝ) (y : E3) (i : Fin 3) :
    rotateVector e v y i =
      Real.cos v * y i + Real.sin v * cross e y i + (1 - Real.cos v) * inner ℝ y e * e i := by
  simp [rotateVector]

theorem unit_sum3 {e : E3} (he : ‖e‖ = 1) : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
  rw [← norm_sq_eq_sum3, he]; norm_num

/-- The rotation about a unit axis is orthogonal. -/
theorem inner_rotateVector {e : E3} (he : ‖e‖ = 1) (v : ℝ) (a b : E3) :
    inner ℝ (rotateVector e v a) (rotateVector e v b) = inner ℝ a b := by
  have he' := unit_sum3 he
  have hcs := Real.sin_sq_add_cos_sq v
  simp only [inner_eq_sum3, rotateVector_apply, cross_apply_zero, cross_apply_one, cross_apply_two]
  linear_combination
    ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2) -
        (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * (b 0 * e 0 + b 1 * e 1 + b 2 * e 2)) * hcs +
      ((1 - Real.cos v) ^ 2 * (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) *
          (b 0 * e 0 + b 1 * e 1 + b 2 * e 2) +
        Real.sin v ^ 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)) * he'

/-- The rotation about a unit axis preserves the cross product. -/
theorem rotateVector_cross {e : E3} (he : ‖e‖ = 1) (v : ℝ) (a b : E3) :
    rotateVector e v (cross a b) = cross (rotateVector e v a) (rotateVector e v b) := by
  have he' := unit_sum3 he
  have hcs := Real.sin_sq_add_cos_sq v
  apply E3.ext3 <;>
    simp only [rotateVector_apply, inner_eq_sum3, cross_apply_zero, cross_apply_one,
      cross_apply_two]
  · linear_combination
      (-(Real.cos v * (1 - Real.cos v)) * (a 1 * b 2 - a 2 * b 1) -
        Real.sin v * (1 - Real.cos v) * ((b 0 * e 0 + b 1 * e 1 + b 2 * e 2) * a 0 -
          (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * b 0)) * he' +
        (-((e 0 * (a 1 * b 2 - a 2 * b 1) + e 1 * (a 2 * b 0 - a 0 * b 2) +
          e 2 * (a 0 * b 1 - a 1 * b 0)) * e 0)) * hcs
  · linear_combination
      (-(Real.cos v * (1 - Real.cos v)) * (a 2 * b 0 - a 0 * b 2) -
        Real.sin v * (1 - Real.cos v) * ((b 0 * e 0 + b 1 * e 1 + b 2 * e 2) * a 1 -
          (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * b 1)) * he' +
        (-((e 0 * (a 1 * b 2 - a 2 * b 1) + e 1 * (a 2 * b 0 - a 0 * b 2) +
          e 2 * (a 0 * b 1 - a 1 * b 0)) * e 1)) * hcs
  · linear_combination
      (-(Real.cos v * (1 - Real.cos v)) * (a 0 * b 1 - a 1 * b 0) -
        Real.sin v * (1 - Real.cos v) * ((b 0 * e 0 + b 1 * e 1 + b 2 * e 2) * a 2 -
          (a 0 * e 0 + a 1 * e 1 + a 2 * e 2) * b 2)) * he' +
        (-((e 0 * (a 1 * b 2 - a 2 * b 1) + e 1 * (a 2 * b 0 - a 0 * b 2) +
          e 2 * (a 0 * b 1 - a 1 * b 0)) * e 2)) * hcs

theorem rotateVector_add (e : E3) (v : ℝ) (a b : E3) :
    rotateVector e v (a + b) = rotateVector e v a + rotateVector e v b := by
  simp only [rotateVector, cross_add_right', inner_add_left]
  module

theorem rotateVector_smul (e : E3) (v c : ℝ) (y : E3) :
    rotateVector e v (c • y) = c • rotateVector e v y := by
  simp only [rotateVector, cross_smul_right', real_inner_smul_left]
  module

theorem norm_sq_rotateVector {e : E3} (he : ‖e‖ = 1) (v : ℝ) (y : E3) :
    ‖rotateVector e v y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rotateVector he]

/-- The Rodrigues rotation as a continuous linear map. -/
noncomputable def rotL (e : E3) (v : ℝ) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotateVector e v
      map_add' := rotateVector_add e v
      map_smul' := fun c y => rotateVector_smul e v c y }

@[simp] theorem rotL_apply (e : E3) (v : ℝ) (y : E3) : rotL e v y = rotateVector e v y := by
  simp [rotL]

/-- The affine rotation has derivative `rotateVector e v` everywhere. -/
theorem hasFDerivAt_rotatePoint (o e : E3) (v : ℝ) (x : E3) :
    HasFDerivAt (rotatePoint o e v) (rotL e v) x := by
  have h : rotatePoint o e v = fun x => o + rotL e v (x - o) := by
    funext x; simp [rotatePoint]
  rw [h]
  have := ((rotL e v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).const_add o
  simpa using this

theorem rotatePoint_zero (o e x : E3) : rotatePoint o e 0 x = x := by
  simp [rotatePoint, rotateVector]

/-- The velocity of the rotation at angle zero is the generator `e × (x - o)`. -/
theorem hasDerivAt_rotatePoint_zero (o e x : E3) :
    HasDerivAt (fun w => rotatePoint o e w x) (cross e (x - o)) 0 := by
  set y := x - o
  have h1 := (Real.hasDerivAt_cos 0).smul_const y
  have h2 := (Real.hasDerivAt_sin 0).smul_const (cross e y)
  have h3 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).mul_const
    (inner ℝ y e)).smul_const e
  have hd := ((h1.add h2).add h3).const_add o
  refine hd.congr_deriv ?_
  simp

/-- A function invariant under all rotations about the line has zero derivative along the
generator. -/
theorem fderiv_generator_eq_zero {f : E3 → ℝ} {o e x : E3} (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ v : ℝ, f (rotatePoint o e v x) = f x) : fderiv ℝ f x (cross e (x - o)) = 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) ((fun w => rotatePoint o e w x) 0) := by
    simp only [rotatePoint_zero]; exact hf.hasFDerivAt
  have h1 := hf'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rotatePoint_zero o e x)
  have h2 : HasDerivAt (f ∘ fun w => rotatePoint o e w x) 0 0 := by
    have : (f ∘ fun w => rotatePoint o e w x) = fun _ => f x := funext fun w => hinv w
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

end ProfileForceFree
end QS
