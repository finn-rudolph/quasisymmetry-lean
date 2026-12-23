module

public import QS.Defs.PhysicalMoments
import QS.Proofs.ZeroMomentCurve
import QS.Proofs.ZeroMomentPeriodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The two subtractions of a periodic moment solution are the means of its forcings. Integrate
`S'' = D₁ - α` and `𝒯' = D₂ - β` over one period: `S'` and `𝒯` close up.
This uses only `IsPeriodicMomentSolution`, so it serves `PeriodicMomentRigidity` as well. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff

variable {L E g lam C α β p₀ p₁ p₂ p₃ : ℝ} {w x y m : ℝ → ℝ}

namespace Solution

variable (h : IsPeriodicMomentSolution L E g lam C α β p₀ p₁ p₂ p₃ w x y m)
include h

theorem contDiff_S : ContDiff ℝ ∞ (Moments.S E x y) := by
  have hx := h.x_smooth
  have hy := h.y_smooth
  have hx' := (contDiff_infty_iff_deriv.1 hx).2
  have hy' := (contDiff_infty_iff_deriv.1 hy).2
  show ContDiff ℝ ∞ (fun s => x s * deriv y s - y s * deriv x s + (E + (x s ^ 2 + y s ^ 2)) * y s)
  fun_prop

theorem periodic_S : Function.Periodic (Moments.S E x y) L := fun s => by
  simp only [Moments.S, Moments.r, h.x_periodic s, h.y_periodic s,
    periodic_deriv h.x_periodic s, periodic_deriv h.y_periodic s]

theorem contDiff_T : ContDiff ℝ ∞ (Moments.T E g lam C w x y m) := by
  have hx := h.x_smooth
  have hy := h.y_smooth
  have hw := h.w_smooth
  have hm := h.m_smooth
  have hx' := (contDiff_infty_iff_deriv.1 hx).2
  have hy' := (contDiff_infty_iff_deriv.1 hy).2
  have hS := contDiff_S h
  have hS' := (contDiff_infty_iff_deriv.1 hS).2
  have hG : ContDiff ℝ ∞ (Moments.G E g lam w x y) := by
    show ContDiff ℝ ∞ (fun s => g + w s ^ 2 / 16 - (deriv x s - 2 * y s ^ 2) ^ 2 -
      (deriv y s + 2 * x s * y s) ^ 2 - lam * Moments.S E x y s)
    fun_prop
  have hGw : ContDiff ℝ ∞ (fun s => Moments.G E g lam w x y s / w s) :=
    hG.div hw fun s => (h.w_pos s).ne'
  show ContDiff ℝ ∞ (fun s => Moments.G E g lam w x y s / w s - C * y s -
    m s * deriv (Moments.S E x y) s)
  fun_prop

theorem periodic_T : Function.Periodic (Moments.T E g lam C w x y m) L := fun s => by
  simp only [Moments.T, Moments.G, h.w_periodic s, h.y_periodic s, h.x_periodic s,
    h.m_periodic s, periodic_deriv h.x_periodic s, periodic_deriv h.y_periodic s,
    periodic_S h s, periodic_deriv (periodic_S h) s]

/-- The first subtraction is the mean of the first forcing. -/
theorem first_mean : α = Moments.forcingMean L p₁ p₂ p₃ w m := by
  have hS' := (contDiff_infty_iff_deriv.1 (contDiff_S h)).2
  have hd : ∀ l, HasDerivAt (deriv (Moments.S E x y))
      (w l * (p₁ + 2 * p₂ * m l + p₃ * (m l ^ 2 + (w l)⁻¹ ^ 2)) - α) l := fun l => by
    rw [← h.first l]
    exact (hS'.differentiable (by simp) l).hasDerivAt
  have hD : Continuous (fun l => w l * (p₁ + 2 * p₂ * m l + p₃ * (m l ^ 2 + (w l)⁻¹ ^ 2))) := by
    have hw := h.w_smooth.continuous
    have hm := h.m_smooth.continuous
    have hwi : Continuous (fun l => (w l)⁻¹) := hw.inv₀ fun l => (h.w_pos l).ne'
    fun_prop
  exact eq_mean_of_hasDerivAt h.period_pos hd hD (by rw [← zero_add L, periodic_deriv (periodic_S h) 0])

/-- The second subtraction is the mean of the second forcing. -/
theorem second_mean : β = Moments.forcingMean L p₀ p₁ p₂ w m := by
  have hT := contDiff_T h
  have hd : ∀ l, HasDerivAt (Moments.T E g lam C w x y m)
      (w l * (p₀ + 2 * p₁ * m l + p₂ * (m l ^ 2 + (w l)⁻¹ ^ 2)) - β) l := fun l => by
    rw [← h.second l]
    exact (hT.differentiable (by simp) l).hasDerivAt
  have hD : Continuous (fun l => w l * (p₀ + 2 * p₁ * m l + p₂ * (m l ^ 2 + (w l)⁻¹ ^ 2))) := by
    have hw := h.w_smooth.continuous
    have hm := h.m_smooth.continuous
    have hwi : Continuous (fun l => (w l)⁻¹) := hw.inv₀ fun l => (h.w_pos l).ne'
    fun_prop
  exact eq_mean_of_hasDerivAt h.period_pos hd hD (by rw [← zero_add L, periodic_T h 0])

end Solution

end QS.ZeroMoment
