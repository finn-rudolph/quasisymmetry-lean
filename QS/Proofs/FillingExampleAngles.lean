module

public import QS.Defs.LeafAngles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Planar angles for the explicit fillings: polar form, `SameAngle` from equal
cosine and sine, and a continuous argument of a positive multiple of a rotated vector. -/

@[expose] public section

namespace QS.FillingExample

open Real

/-- Polar form of a nonzero planar vector. -/
theorem exists_polar {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    ∃ φ : ℝ, a = √(a ^ 2 + b ^ 2) * cos φ ∧ b = √(a ^ 2 + b ^ 2) * sin φ := by
  set z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := by
    intro h0
    apply h
    have ha : a = 0 := congrArg Complex.re h0
    have hb : b = 0 := congrArg Complex.im h0
    simp [ha, hb]
  have hn : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz, ← hn]; field_simp; rfl
  · rw [Complex.sin_arg, ← hn]; field_simp; rfl

theorem sameAngle_of_cos_sin {a b : ℝ} (hc : cos a = cos b) (hs : sin a = sin b) :
    SameAngle a b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by rw [hk]; ring⟩

theorem cos_eq_of_sameAngle {a b : ℝ} (h : SameAngle a b) : cos a = cos b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + (k : ℝ) * (2 * π) by linarith]
  exact (Real.cos_periodic.int_mul k) b

theorem sin_eq_of_sameAngle {a b : ℝ} (h : SameAngle a b) : sin a = sin b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + (k : ℝ) * (2 * π) by linarith]
  exact (Real.sin_periodic.int_mul k) b

theorem sameAngle_iff {a b : ℝ} : SameAngle a b ↔ cos a = cos b ∧ sin a = sin b :=
  ⟨fun h => ⟨cos_eq_of_sameAngle h, sin_eq_of_sameAngle h⟩,
    fun h => sameAngle_of_cos_sin h.1 h.2⟩

theorem sameAngle_refl (a : ℝ) : SameAngle a a := ⟨0, by simp⟩

theorem sameAngle_symm {a b : ℝ} (h : SameAngle a b) : SameAngle b a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by push_cast; linarith⟩

/-- Two lifts of one angle in `[0, 2π)` are equal. -/
theorem eq_of_sameAngle_Ico {a b : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) (hb : b ∈ Set.Ico 0 (2 * π))
    (h : SameAngle a b) : a = b := by
  obtain ⟨k, hk⟩ := h
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [ha.2, hb.1]
  have h2 : (-1 : ℝ) * (2 * π) < (k : ℝ) * (2 * π) := by linarith [ha.1, hb.2]
  have h1' : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h2' : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast h1'
    have : -1 < k := by exact_mod_cast h2'
    omega
  rw [hk0] at hk; simp at hk; linarith

/-- A continuous argument for `(x cos A - y sin A, x sin A + y cos A)` with `x > 0`. -/
theorem rotate_polar {x y A : ℝ} (hx : 0 < x) :
    x * cos A - y * sin A = √(x ^ 2 + y ^ 2) * cos (A + arctan (y / x)) ∧
      x * sin A + y * cos A = √(x ^ 2 + y ^ 2) * sin (A + arctan (y / x)) := by
  have hs : √(x ^ 2 + y ^ 2) = x * √(1 + (y / x) ^ 2) := by
    rw [show x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hx.le]
  have hpos : 0 < √(1 + (y / x) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [cos_add, sin_add, cos_arctan, sin_arctan, hs]
  constructor <;> field_simp

end QS.FillingExample
