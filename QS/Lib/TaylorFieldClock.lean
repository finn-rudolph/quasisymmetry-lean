module

public import QS.Lib.TaylorFieldLaurent
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The clock at a real center

For a real frequency `κ`, the clock `u(s) = exp(i κ s)` has Taylor image
`U ∈ ℂ⸨X⸩` at any real center with `D U = iκ U`, `U ≠ 0`, and complex conjugation of the
coefficients sends `U` to `U⁻¹` (`laurentConj_clock`). Real data are fixed by conjugation
(`laurentConj_realToLaurent`), so conjugation is a field automorphism over the real Taylor data
that inverts the common clock.
-/

@[expose] public section

namespace QS.TaylorField

open PowerSeries LaurentSeries Filter Topology
open scoped ContDiff

variable {s₀ : ℝ}

theorem contDiff_clock (κ : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => Complex.exp (Complex.I * κ * s)) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp (contDiff_const.mul h)

theorem hasDerivAt_clock (κ s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * κ * s))
      (Complex.I * κ * Complex.exp (Complex.I * κ * s)) s := by
  have h : HasDerivAt (fun s : ℝ => Complex.I * κ * (s : ℂ)) (Complex.I * κ) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * κ)
  simpa [mul_comm] using h.cexp

theorem taylorLaurent_const_mul (c : ℂ) (f : ℝ → ℂ) :
    taylorLaurent (fun s => c * f s) s₀ = HahnSeries.C c * taylorLaurent f s₀ := by
  rw [taylorLaurent, taylorLaurent, taylorSeries_const_mul, map_mul, HahnSeries.ofPowerSeries_C]

/-- The clock is a nonzero solution of `D U = iκ U` in `ℂ⸨X⸩`. -/
theorem derivative_taylorLaurent_clock (κ : ℝ) :
    derivative ℂ (taylorLaurent (fun s : ℝ => Complex.exp (Complex.I * κ * s)) s₀) =
      HahnSeries.C (Complex.I * κ) *
        taylorLaurent (fun s : ℝ => Complex.exp (Complex.I * κ * s)) s₀ := by
  rw [derivative_taylorLaurent]
  have hd : deriv (fun s : ℝ => Complex.exp (Complex.I * κ * s)) =
      fun s : ℝ => Complex.I * κ * Complex.exp (Complex.I * κ * s) :=
    funext fun s => (hasDerivAt_clock κ s).deriv
  rw [hd, taylorLaurent_const_mul]

theorem taylorLaurent_clock_ne_zero (κ : ℝ) :
    taylorLaurent (fun s : ℝ => Complex.exp (Complex.I * κ * s)) s₀ ≠ 0 := by
  intro h
  have h0 := congrArg (fun F => HahnSeries.coeff F 0) h
  simp only [coeff_zero_taylorLaurent, HahnSeries.coeff_zero] at h0
  exact Complex.exp_ne_zero _ h0

/-- Conjugation inverts the clock. -/
theorem laurentConj_clock (κ : ℝ) :
    laurentConj (taylorLaurent (fun s : ℝ => Complex.exp (Complex.I * κ * s)) s₀) =
      (taylorLaurent (fun s : ℝ => Complex.exp (Complex.I * κ * s)) s₀)⁻¹ := by
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ => Complex.exp (Complex.I * κ * s)) s₀ :=
    (contDiff_clock κ).contDiffAt
  rw [laurentConj_taylorLaurent hc, ← taylorLaurent_inv hc (Complex.exp_ne_zero _)]
  congr 1
  funext s
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal]

end QS.TaylorField
