module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Algebra.Order.Floor

/-! Periodic reparametrizations.

For a positive continuous `2π`-periodic weight `w`, `thetaOf w` is its primitive from `0`,
normalized to gain `2π` per period, and `reparam w` is the inverse. The joint charts of both
fillings run the meridian with this inverse, since the angular coefficient `c` must be
constant. -/

@[expose] public section

namespace QS.FillingExample

open Real

noncomputable section

/-- The primitive of `w` from `0`. -/
def prim (w : ℝ → ℝ) (α : ℝ) : ℝ := ∫ β in (0 : ℝ)..α, w β

/-- The primitive normalized to gain `2π` over one period. -/
def thetaOf (w : ℝ → ℝ) (α : ℝ) : ℝ := 2 * π / prim w (2 * π) * prim w α

/-- The inverse of `thetaOf w`. -/
def reparam (w : ℝ → ℝ) : ℝ → ℝ := Function.invFun (thetaOf w)

variable {w : ℝ → ℝ}

theorem hasDerivAt_prim (hw : Continuous w) (α : ℝ) : HasDerivAt (prim w) (w α) α :=
  (hw.integral_hasStrictDerivAt 0 α).hasDerivAt

theorem prim_zero : prim w 0 = 0 := by simp [prim]

theorem prim_add_period (hw : Continuous w) (hp : Function.Periodic w (2 * π)) (α : ℝ) :
    prim w (α + 2 * π) = prim w α + prim w (2 * π) := by
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable 0 α)
    (hw.intervalIntegrable α (α + 2 * π)), hp.intervalIntegral_add_eq α 0, zero_add]

theorem prim_strictMono (hw : Continuous w) (hpos : ∀ x, 0 < w x) : StrictMono (prim w) :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_prim hw x).deriv]; exact hpos x

theorem prim_period_pos (hw : Continuous w) (hpos : ∀ x, 0 < w x) : 0 < prim w (2 * π) := by
  have := prim_strictMono hw hpos (show (0 : ℝ) < 2 * π by positivity)
  rwa [prim_zero] at this

section

set_option linter.unusedSectionVars false

variable (hw : Continuous w) (hp : Function.Periodic w (2 * π)) (hpos : ∀ x, 0 < w x)
include hw hp hpos

theorem thetaOf_zero : thetaOf w 0 = 0 := by simp [thetaOf, prim_zero]

theorem hasDerivAt_thetaOf (α : ℝ) :
    HasDerivAt (thetaOf w) (2 * π / prim w (2 * π) * w α) α :=
  (hasDerivAt_prim hw α).const_mul _

theorem continuous_thetaOf : Continuous (thetaOf w) :=
  continuous_iff_continuousAt.2 fun α => (hasDerivAt_thetaOf hw hp hpos α).continuousAt

theorem thetaOf_add_period (α : ℝ) : thetaOf w (α + 2 * π) = thetaOf w α + 2 * π := by
  have hP := (prim_period_pos hw hpos).ne'
  unfold thetaOf
  rw [prim_add_period hw hp]
  field_simp

theorem thetaOf_strictMono : StrictMono (thetaOf w) := by
  intro a b hab
  have hP := prim_period_pos hw hpos
  unfold thetaOf
  exact mul_lt_mul_of_pos_left (prim_strictMono hw hpos hab) (by positivity)

theorem thetaOf_int_mul (k : ℤ) : thetaOf w (k * (2 * π)) = k * (2 * π) := by
  have hper : Function.Periodic (fun α => thetaOf w α - α) (2 * π) := fun α => by
    simp only [thetaOf_add_period hw hp hpos]; ring
  have := hper.int_mul_eq k
  simp only [thetaOf_zero hw hp hpos, sub_zero] at this
  linarith

theorem thetaOf_surjective : Function.Surjective (thetaOf w) := by
  intro y
  have hpi : 0 < 2 * π := by positivity
  set k := ⌊y / (2 * π)⌋
  have h1 : (k : ℝ) * (2 * π) ≤ y := by
    have := Int.floor_le (y / (2 * π)); rw [le_div_iff₀ hpi] at this; exact this
  have h2 : y ≤ ((k + 1 : ℤ) : ℝ) * (2 * π) := by
    have := Int.lt_floor_add_one (y / (2 * π)); rw [div_lt_iff₀ hpi] at this; push_cast; linarith
  have hle : (k : ℝ) * (2 * π) ≤ ((k + 1 : ℤ) : ℝ) * (2 * π) := le_trans h1 h2
  obtain ⟨α, -, hα⟩ := intermediate_value_Icc hle (continuous_thetaOf hw hp hpos).continuousOn
    (show y ∈ Set.Icc (thetaOf w (k * (2 * π))) (thetaOf w (((k + 1 : ℤ) : ℝ) * (2 * π))) by
      rw [thetaOf_int_mul hw hp hpos, thetaOf_int_mul hw hp hpos]; exact ⟨h1, h2⟩)
  exact ⟨α, hα⟩

theorem thetaOf_reparam (y : ℝ) : thetaOf w (reparam w y) = y :=
  Function.invFun_eq (thetaOf_surjective hw hp hpos y)

theorem reparam_thetaOf (α : ℝ) : reparam w (thetaOf w α) = α :=
  Function.leftInverse_invFun (thetaOf_strictMono hw hp hpos).injective α

theorem reparam_eq_symm :
    reparam w = ((thetaOf_strictMono hw hp hpos).orderIsoOfSurjective _
      (thetaOf_surjective hw hp hpos)).symm := by
  funext y
  apply (thetaOf_strictMono hw hp hpos).injective
  rw [thetaOf_reparam hw hp hpos]
  exact (((thetaOf_strictMono hw hp hpos).orderIsoOfSurjective _
    (thetaOf_surjective hw hp hpos)).apply_symm_apply y).symm

theorem continuous_reparam : Continuous (reparam w) := by
  rw [reparam_eq_symm hw hp hpos]; exact OrderIso.continuous _

theorem reparam_strictMono : StrictMono (reparam w) := by
  rw [reparam_eq_symm hw hp hpos]; exact OrderIso.strictMono _

theorem reparam_zero : reparam w 0 = 0 := by
  conv_lhs => rw [← thetaOf_zero hw hp hpos]
  exact reparam_thetaOf hw hp hpos 0

theorem reparam_add_period (y : ℝ) : reparam w (y + 2 * π) = reparam w y + 2 * π := by
  apply (thetaOf_strictMono hw hp hpos).injective
  rw [thetaOf_reparam hw hp hpos, thetaOf_add_period hw hp hpos, thetaOf_reparam hw hp hpos]

theorem reparam_add_int_mul (y : ℝ) (k : ℤ) :
    reparam w (y + k * (2 * π)) = reparam w y + k * (2 * π) := by
  have hper : Function.Periodic (fun y => reparam w y - y) (2 * π) := fun y => by
    simp only [reparam_add_period hw hp hpos]; ring
  have := (hper.int_mul k) y
  linarith

/-- The derivative of the inverse. -/
def reparamDeriv (w : ℝ → ℝ) (y : ℝ) : ℝ := (2 * π / prim w (2 * π) * w (reparam w y))⁻¹

theorem hasDerivAt_reparam (y : ℝ) : HasDerivAt (reparam w) (reparamDeriv w y) y := by
  have hP := prim_period_pos hw hpos
  apply HasDerivAt.of_local_left_inverse (continuous_reparam hw hp hpos).continuousAt
    (hasDerivAt_thetaOf hw hp hpos _)
  · have := hpos (reparam w y); positivity
  · exact Filter.Eventually.of_forall fun z => thetaOf_reparam hw hp hpos z

theorem continuous_reparamDeriv : Continuous (reparamDeriv w) := by
  have hP := prim_period_pos hw hpos
  unfold reparamDeriv
  refine Continuous.inv₀ (continuous_const.mul (hw.comp (continuous_reparam hw hp hpos))) ?_
  intro y; have := hpos (reparam w y); positivity

theorem contDiff_reparam : ContDiff ℝ 1 (reparam w) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_reparam hw hp hpos y).differentiableAt, ?_⟩
  have : deriv (reparam w) = reparamDeriv w :=
    funext fun y => (hasDerivAt_reparam hw hp hpos y).deriv
  rw [this]; exact continuous_reparamDeriv hw hp hpos

/-- The weight times the speed of the inverse is the normalizing constant. -/
theorem reparamDeriv_mul (y : ℝ) :
    reparamDeriv w y * w (reparam w y) = prim w (2 * π) / (2 * π) := by
  have hP := (prim_period_pos hw hpos).ne'
  have := (hpos (reparam w y)).ne'
  unfold reparamDeriv
  field_simp

end

end

end QS.FillingExample
