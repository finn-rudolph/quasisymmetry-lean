module

public import QS.Statements.FlatFrontierEstimates
import QS.Proofs.FlatFrontierEstimatesRules
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesPhysical
import QS.Proofs.FlatFrontierEstimatesMean
import QS.Proofs.FlatFrontierEstimatesRotating
import QS.Proofs.FlatFrontierEstimatesStar
import QS.Proofs.FlatFrontierEstimatesSubstitution
import QS.Proofs.FlatFrontierEstimatesDisplaced
import QS.Proofs.FlatFrontierEstimatesModes

/-! Proof of the five estimates in `statements/FlatFrontierEstimates.md`.

The module names below have prefix `FlatFrontierEstimates`. The hypotheses in `FlatCollar.Valid`
suffice throughout.

* `Chart` gives the chart facts and rapid decay of the slab maxima. `Interpolate` bounds all
  derivatives of the departure.
* `Physical`, `Mean` and `Star` give the bounds for `σ_a, h_a`, `Ψ - ψ` and `B - B_*`,
  respectively.
* `Rules` proves closure rules 1, 2 and 5, `Substitution` proves rule 3 by interpolation for
  families, `Modes` proves rule 4 and `Displaced` proves rule 6.
* `Rotating` estimates the rotating mean. -/

namespace QS.FlatCollar

open Set

/-! ### Assembly -/

/-- Slab maxima tend to zero, from the rapid decay estimate with `M = 1`. -/
public theorem F_small (d : FlatCollar) (hd : d.Valid) :
    ∀ c > 0, ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, d.F τ ≤ c := by
  intro c hc
  obtain ⟨C, hC, h⟩ := departure_flat_of_valid d hd 1
  refine ⟨min d.ε (c / C), ⟨lt_min hd.width (div_pos hc hC), min_le_left _ _⟩, fun τ hτ => ?_⟩
  have h1 := h τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  rw [pow_one] at h1
  calc d.F τ ≤ C * τ := h1
    _ ≤ C * (c / C) := mul_le_mul_of_nonneg_left (hτ.2.trans (min_le_right _ _)) hC.le
    _ = c := by field_simp

/-- The six closure rules. -/
public theorem closureRules_of (d : FlatCollar) (hd : d.Valid) : d.ClosureRules where
  add k _ := bound_add d k
  coeff k _ := bound_coeff d hd.width k
  diff k _ := bound_diff d k
  mode_add k _ := modeBound_add d k
  mode_coeff k _ := modeBound_coeff d k
  mode_diff k _ := modeBound_diff d k
  product := bound_product d (F_nonneg_of_valid d hd)
  weaken := bound_weaken d (F_nonneg_of_valid d hd) (F_small d hd 1 one_pos)
  smooth := smoothSubstitution_of_valid d hd
  modes k _ S hS hper := modes_of_bound d k S hS hper
  polynomial k _ := modeBound_polynomial d k
  displace := displacedEvaluation_of_valid d hd

end QS.FlatCollar

open QS.FlatCollar in
public theorem QS.FlatFrontierEstimates.proof : QS.FlatFrontierEstimates := by
  intro d hd _
  exact ⟨departure_flat_of_valid d hd, departure_bound_of_valid d hd, mean_bound_of_valid d hd,
    star_bound_of_valid d hd, sigma_bound_of_valid d hd, source_bound_of_valid d hd,
    closureRules_of d hd, rotatingMean_bound_of_valid d hd⟩
