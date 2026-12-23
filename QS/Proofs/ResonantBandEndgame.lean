module

public import QS.Defs.Moments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QS.Proofs.PeriodicMomentConstant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The last step of the moment argument on one closed field line in `ResonantAzimuthal`.

On a closed unit-speed orbit of period `P`, let `w = k² > 0`, `x = k'/k` (so `w' = 2wx`) and
`y = τ - λ/2`. If `x² + y² + w/4 = E` is constant, the first moment `S` is stationary and
`∫₀^P y/w = 0`, then `x = y = 0` everywhere. Where `r = x² + y² ≠ 0` at one point,
`PeriodicMoment.stationary_S_moving` (from `PeriodicMomentRigidity`, which handles continuation
across the zeros of `r`) gives one constant `c` with `x' = -w/4 + c y/w` on the whole line, and
integrating over a period gives `0 = -¼∫w + c∫y/w = -¼∫w < 0`. -/

public section

namespace QS.ResonantBand

open scoped ContDiff

/-- The scalar argument on a closed orbit. -/
theorem endgame_of_moments {P E : ℝ} {w x y : ℝ → ℝ} (hP : 0 < P)
    (hxper : Function.Periodic x P) (hws : ContDiff ℝ ∞ w) (hxs : ContDiff ℝ ∞ x)
    (hys : ContDiff ℝ ∞ y) (hpos : ∀ s, 0 < w s) (hwd : ∀ s, deriv w s = 2 * w s * x s)
    (hen : ∀ s, Moments.r x y s = E - w s / 4)
    (hS' : ∀ s, deriv (Moments.S E x y) s = 0)
    (hint : ∫ s in (0 : ℝ)..P, y s / w s = 0) (s : ℝ) : x s = 0 ∧ y s = 0 := by
  by_contra hne
  have hr : Moments.r x y s ≠ 0 := by
    intro h0
    apply hne
    have h1 : x s ^ 2 + y s ^ 2 = 0 := h0
    have hx2 : x s ^ 2 = 0 := by nlinarith [sq_nonneg (x s), sq_nonneg (y s)]
    have hy2 : y s ^ 2 = 0 := by nlinarith [sq_nonneg (x s), sq_nonneg (y s)]
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp hx2, pow_eq_zero_iff (two_ne_zero) |>.mp hy2⟩
  obtain ⟨c, v, hcv⟩ :=
    PeriodicMoment.stationary_S_moving hws hxs hys hpos hwd hen hS' hr
  have hxd : Differentiable ℝ x := hxs.differentiable (by simp)
  have hwc : Continuous w := hws.continuous
  have hyc : Continuous y := hys.continuous
  have hw0 : ∀ u, w u ≠ 0 := fun u => (hpos u).ne'
  have hgc : Continuous fun u => -(w u / 4) + c * y u / w u :=
    ((hwc.div_const 4).neg).add ((continuous_const.mul hyc).div hwc hw0)
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) P, HasDerivAt x (-(w u / 4) + c * y u / w u) u := by
    intro u _
    have h1 := (hxd u).hasDerivAt
    rw [(hcv u).1] at h1
    exact h1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hgc.intervalIntegrable 0 P)
  have hper : x P = x 0 := by simpa using hxper 0
  rw [hper, sub_self] at h1
  have hyw : Continuous fun u => y u / w u := hyc.div hwc hw0
  have h2 : ∫ u in (0 : ℝ)..P, (-(w u / 4) + c * y u / w u) =
      -((∫ u in (0 : ℝ)..P, w u) / 4) + c * ∫ u in (0 : ℝ)..P, y u / w u := by
    have e1 : ∫ u in (0 : ℝ)..P, (-(w u / 4) + c * y u / w u) =
        ∫ u in (0 : ℝ)..P, ((-(1 / 4 : ℝ)) * w u + c * (y u / w u)) :=
      intervalIntegral.integral_congr fun u _ => by ring
    have hA : IntervalIntegrable (fun u => (-(1 / 4 : ℝ)) * w u) MeasureTheory.volume 0 P :=
      (continuous_const.mul hwc).intervalIntegrable 0 P
    have hB : IntervalIntegrable (fun u => c * (y u / w u)) MeasureTheory.volume 0 P :=
      (continuous_const.mul hyw).intervalIntegrable 0 P
    rw [e1, intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [h2, hint, mul_zero, add_zero] at h1
  have hpos' : 0 < ∫ u in (0 : ℝ)..P, w u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hwc.intervalIntegrable 0 P)
      (fun u _ => hpos u) hP
  linarith

end QS.ResonantBand
