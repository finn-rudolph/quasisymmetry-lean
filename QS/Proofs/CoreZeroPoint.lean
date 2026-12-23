module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selection of an observation point. Include the positive constant M² to force χ ≠ 0 and control
M/|χ| at the same point as the three jet bounds. -/

@[expose] public section

namespace QS.CoreZero

open Set MeasureTheory
noncomputable section

def period := 2 * Real.pi

theorem period_pos : 0 < period := by
  unfold period
  positivity

/-- Integral of the squared norm over one primitive period. -/
def energy (f : ℝ → ℝ) := ∫ t in (0 : ℝ)..period, (f t) ^ 2

private theorem scaled_energy (f : ℝ → ℝ) (d : ℝ) :
    energy (fun t => f t / d) = energy f / d ^ 2 := by
  simp only [energy, div_pow, intervalIntegral.integral_div]

/-- Four positive tests and one comparison integral, with a common
constant. No point of a zero set of χ can be returned. -/
private theorem pick_four {M C : ℝ} {f g h k : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C)
    (cf : ContinuousOn f (Icc 0 period)) (cg : ContinuousOn g (Icc 0 period))
    (ch : ContinuousOn h (Icc 0 period)) (ck : ContinuousOn k (Icc 0 period))
    (hbound : period * M ^ 2 + energy f + energy g + energy h ≤ C ^ 2 * energy k) :
    ∃ t ∈ Icc 0 period, k t ≠ 0 ∧ M ≤ C * |k t| ∧ |f t| ≤ C * |k t| ∧
      |g t| ≤ C * |k t| ∧ |h t| ≤ C * |k t| := by
  let u := fun t => M ^ 2 + f t ^ 2 + g t ^ 2 + h t ^ 2
  let v := fun t => C ^ 2 * k t ^ 2
  have c₁ : ContinuousOn (fun t => M ^ 2 + f t ^ 2) (Icc 0 period) :=
    continuousOn_const.add (cf.pow 2)
  have c₂ := c₁.add (cg.pow 2)
  have cu : ContinuousOn u (Icc 0 period) := c₂.add (ch.pow 2)
  have cv : ContinuousOn v (Icc 0 period) := continuousOn_const.mul (ck.pow 2)
  have ie : (∫ t in (0 : ℝ)..period, u t) = period * M ^ 2 + energy f + energy g + energy h := by
    have I {a : ℝ → ℝ} (c : ContinuousOn a (Icc 0 period)) :
        IntervalIntegrable a volume 0 period := c.intervalIntegrable_of_Icc period_pos.le
    unfold u energy
    erw [intervalIntegral.integral_add (I c₂) (I (ch.pow 2)),
      intervalIntegral.integral_add (I c₁) (I (cg.pow 2)),
      intervalIntegral.integral_add (I continuousOn_const) (I (cf.pow 2)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rfl
  have je : (∫ t in (0 : ℝ)..period, v t) = C ^ 2 * energy k :=
    intervalIntegral.integral_const_mul _ _
  have ex : ∃ t ∈ Icc 0 period, u t ≤ v t := by
    by_contra! h
    have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      period_pos cv cu (fun t ht => (h t (Ioc_subset_Icc_self ht)).le)
      ⟨0, left_mem_Icc.mpr period_pos.le, h _ (left_mem_Icc.mpr period_pos.le)⟩
    rw [je, ie] at lt
    exact lt.not_ge hbound
  obtain ⟨t, ht, e⟩ := ex
  change M ^ 2 + f t ^ 2 + g t ^ 2 + h t ^ 2 ≤ C ^ 2 * k t ^ 2 at e
  have sq : C ^ 2 * k t ^ 2 = (C * |k t|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [sq] at e
  have eM : M ≤ C * |k t| := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (f t), sq_nonneg (g t), sq_nonneg (h t)]
  have ne : k t ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at eM
    exact hM.not_ge eM
  refine ⟨t, ht, ne, eM, ?_, ?_, ?_⟩ <;>
    apply le_of_sq_le_sq _ (by positivity) <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg M, sq_nonneg (f t), sq_nonneg (g t), sq_nonneg (h t)]

/-- Squared versions of the gain estimates and harmonic dominance give the three
bounds at one base point. The δ here is the maximum shear modulus. -/
theorem pick_point {M C δ : ℝ} {f g h : ℝ → ℝ} {χ : ℝ → ℂ}
    (hM : 0 < M) (hC : 0 < C) (hδ : 0 < δ)
    (cf : ContinuousOn f (Icc 0 period)) (cg : ContinuousOn g (Icc 0 period))
    (ch : ContinuousOn h (Icc 0 period)) (ck : ContinuousOn χ (Icc 0 period))
    (hbound : period * M ^ 2 + energy f + energy g / (δ ^ 2) ^ 2 + energy h / (δ ^ 4) ^ 2 ≤
      C ^ 2 * energy (fun t => ‖χ t‖)) :
    ∃ t ∈ Icc 0 period, χ t ≠ 0 ∧ M ≤ C * ‖χ t‖ ∧ |f t| ≤ C * ‖χ t‖ ∧
      |g t| ≤ C * ‖χ t‖ * δ ^ 2 ∧ |h t| ≤ C * ‖χ t‖ * δ ^ 4 := by
  rw [← scaled_energy, ← scaled_energy] at hbound
  obtain ⟨t, ht, ne, a, b, c, d⟩ := pick_four hM hC cf (cg.div_const (δ ^ 2))
    (ch.div_const (δ ^ 4)) ck.norm hbound
  simp only [abs_norm, abs_div, abs_pow, abs_of_pos hδ] at a b c d
  exact ⟨t, ht, norm_ne_zero_iff.mp ne, a, b, (div_le_iff₀ (by positivity)).mp c,
    (div_le_iff₀ (by positivity)).mp d⟩

end

end QS.CoreZero
