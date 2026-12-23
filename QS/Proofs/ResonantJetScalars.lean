module

public import QS.Proofs.ResonantJetVariation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Differentiating the drift, energy and first moment on the open set of
`ResonantAzimuthal`. All primes are along the variable field `T`. -/

public section

namespace QS.ResonantBand.FrenetHyp

open Filter Topology

variable {W : Set E3} {T : E3 → E3} {f : E3 → ℝ} (h : FrenetHyp W T f) {z : E3}

private theorem div_deriv {g : E3 → ℝ} (hg : DifferentiableAt ℝ g z) (c : ℝ) :
    HasFDerivAt (fun u => g u / c) (c⁻¹ • fderiv ℝ g z) z := by
  simp only [div_eq_mul_inv]
  exact hg.hasFDerivAt.mul_const _

include h

theorem drift_deriv (hz : z ∈ W) (U : E3 → E3) :
    D U (driftY T f) z = D U (frenetTorsion T f) z - D U (frenetTwist T) z / 2 := by
  have dt := (h.differentiableAt_of h.contDiffOn_torsion hz).hasFDerivAt
  have dl := div_deriv (h.differentiableAt_of h.contDiffOn_twist hz) 2
  have e : fderiv ℝ (driftY T f) z = _ :=
    (congrArg (fun g => fderiv ℝ g z) (funext (driftY_apply T f))).trans (dt.sub dl).fderiv
  simp [D, e]
  ring

theorem drift_prime (hl : ∀ u ∈ W, D T (frenetTwist T) u = 0) (hz : z ∈ W) :
    D T (driftY T f) z = D T (frenetTorsion T f) z := by
  rw [h.drift_deriv hz, hl z hz, zero_div, sub_zero]

theorem drift_second (hl : ∀ u ∈ W, D T (frenetTwist T) u = 0) (hz : z ∈ W) :
    D T (D T (driftY T f)) z = D T (D T (frenetTorsion T f)) z := by
  have e : D T (driftY T f) =ᶠ[𝓝 z] D T (frenetTorsion T f) :=
    eventually_of_mem (h.isOpen.mem_nhds hz) fun _ hu => h.drift_prime hl hu
  rw [D, e.fderiv_eq]

theorem energy_deriv (hz : z ∈ W) (U : E3 → E3) :
    D U (energyF T f) z = 2 * frenetRate T f z * D U (frenetRate T f) z +
      2 * driftY T f z * D U (driftY T f) z + D U (curvSq f) z / 4 := by
  have dx := (h.differentiableAt_of h.contDiffOn_rate hz).hasFDerivAt
  have dy := (h.differentiableAt_of h.contDiffOn_driftY hz).hasFDerivAt
  have dw := div_deriv (h.differentiableAt_of h.contDiffOn_curvSq hz) 4
  have e : fderiv ℝ (energyF T f) z = _ :=
    (congrArg (fun g => fderiv ℝ g z) (funext (energyF_apply T f))).trans
      (((dx.pow 2).add (dy.pow 2)).add dw).fderiv
  simp [D, e]
  ring

/-- In `S'` the two terms involving the product `x'y'` cancel. -/
theorem moment_deriv (hz : z ∈ W) :
    D T (momentF T f) z =
      2 * (driftY T f z * D T (D T (frenetRate T f)) z -
        frenetRate T f z * D T (D T (driftY T f)) z) -
      (4 * D T (energyF T f) z - D T (curvSq f) z / 2) * driftY T f z -
      (4 * energyF T f z - curvSq f z / 2) * D T (driftY T f) z := by
  have dx := (h.differentiableAt_of h.contDiffOn_rate hz).hasFDerivAt
  have dy := (h.differentiableAt_of h.contDiffOn_driftY hz).hasFDerivAt
  have dx' := (h.differentiableAt_of (h.contDiffOn_along h.contDiffOn_rate) hz).hasFDerivAt
  have dy' := (h.differentiableAt_of (h.contDiffOn_along h.contDiffOn_driftY) hz).hasFDerivAt
  have de := (h.differentiableAt_of h.contDiffOn_energyF hz).hasFDerivAt
  have dw := div_deriv (h.differentiableAt_of h.contDiffOn_curvSq hz) 2
  have d₁ := ((dy.mul dx').sub (dx.mul dy')).const_mul 2
  have d₂ := ((de.const_mul 4).sub dw).mul dy
  have e : fderiv ℝ (momentF T f) z = _ :=
    (congrArg (fun g => fderiv ℝ g z) (funext (momentF_apply T f))).trans (d₁.sub d₂).fderiv
  simp [D, e]
  ring

end QS.ResonantBand.FrenetHyp
