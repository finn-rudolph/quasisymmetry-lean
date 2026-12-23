module

public import QS.Proofs.ZeroJoinEstimates
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Consequences of flat agreement for a join at any pairing. -/

public section

namespace QS

open Set Metric
open scoped ContDiff

namespace JoinSetting

/-- Order one of flatness: `D(K - R) = 0` on `S`. -/
theorem flat_derivative {K : E3 → E3} {o e : E3} {S : Set E3} (hflat : MatchesRotationToAllOrders S K o e) :
    ∀ x ∈ S, fderiv ℝ (K - rotationField o e) x = 0 := by
  intro x hx
  ext w : 1
  have h1 := congrArg (fun L => L (fun _ => w)) (hflat x hx 1)
  simpa only [iteratedFDeriv_one_apply, zero_apply] using h1

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}

/-- The joining leaf avoids the rotation axis. -/
theorem rotationField_ne_zero (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∀ x ∈ leaf V s t₀, rotationField o e x ≠ 0 := fun x hx =>
  eqOn_of_matchesRotationToAllOrders h.flat hx ▸ h.action.action.nonzero x hx.1

/-- The departure is smooth on the band. -/
theorem contDiffOn_departure (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ContDiffOn ℝ ∞ (K - rotationField o e) V :=
  h.action.action.generator_smooth.sub (contDiff_rotationField o e).contDiffOn

/-- The departure and its derivative are small on a neighbourhood of the joining leaf. -/
theorem departure_small_near_leaf (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) {η : ℝ}
    (hη : 0 < η) : ∃ U : Set E3, IsOpen U ∧ leaf V s t₀ ⊆ U ∧ U ⊆ V ∧
      ∀ y ∈ U, ‖(K - rotationField o e) y‖ < η ∧ ‖fderiv ℝ (K - rotationField o e) y‖ < η := by
  have hV : IsOpen V := h.band.label.isOpen
  have hv := h.contDiffOn_departure
  have hc0 : ContinuousOn (fun y => ‖(K - rotationField o e) y‖) V := hv.continuousOn.norm
  have hc1 : ContinuousOn (fun y => ‖fderiv ℝ (K - rotationField o e) y‖) V :=
    (hv.continuousOn_fderiv_of_isOpen hV (by simp)).norm
  have hU0 := hc0.isOpen_inter_preimage hV isOpen_Iio (t := Iio η)
  have hU1 := hc1.isOpen_inter_preimage hV isOpen_Iio (t := Iio η)
  have hS0 : ∀ x ∈ leaf V s t₀, ‖(K - rotationField o e) x‖ < η := fun x hx => by
    rw [Pi.sub_apply, eqOn_of_matchesRotationToAllOrders h.flat hx, sub_self, norm_zero]
    exact hη
  have hS1 : ∀ x ∈ leaf V s t₀, ‖fderiv ℝ (K - rotationField o e) x‖ < η := fun x hx => by
    rw [flat_derivative h.flat x hx, norm_zero]
    exact hη
  refine ⟨_, hU0.inter hU1, fun x hx => ⟨⟨hx.1, hS0 x hx⟩, ⟨hx.1, hS1 x hx⟩⟩,
    fun x hx => hx.1.1, fun y hy => ⟨hy.1.2, hy.2.2⟩⟩

end JoinSetting

end QS
