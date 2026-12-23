module

public import QS.Defs.PhysicalMoments
public import QS.Defs.Filling
public import QS.Proofs.ZeroMomentCurve
import QS.Statements.PrimitiveRanks
import QS.Proofs.PrimitiveRanks
import QS.Proofs.AxialStrengthAxis
import QS.Proofs.AngularDefectCurrent
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The hypotheses of `ZeroHessianMoments` and their first consequences.

* `Setting`: the filling, the core data at unit strength and a rank-zero signature, exactly the
  hypotheses of `QS.ZeroHessianMoments`.
* `Setting.zeroRank`: `HasZeroRankData`, from `QS.PrimitiveRanks.proof` applied to
  the same core data; its signature has rank zero by evaluation at a point of the nonempty axis.
* `Setting.exists_current`: `λ` is constant on `Γ`, since `Bλ` is of transverse order three. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

/-- The hypotheses of `ZeroHessianMoments`. -/
structure Setting (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (A₀ Ψ₀ σ : ℝ) : Prop where
  filling : IsAngularFilling U Γ B p s I
  core : HasCoreData U Γ B p s I Φ K Ψ A a 1 A₀ Ψ₀
  signature : HasPrimitiveSignature Γ K Ψ 0 σ

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

theorem equilibrium : IsEquilibrium U B p := H.filling.equilibrium

theorem subset : Γ ⊆ U := H.filling.axis.1

theorem unit : ∀ x ∈ Γ, strengthSq B x = 1 := H.core.axial.strength_eq

theorem exists_param : ∃ (η : ℝ → E3) (P : ℝ), IsAxisParam Γ B η P := by
  obtain ⟨-, η, P, hη, hr, hv⟩ := H.filling.axis
  exact ⟨η, P, ⟨hη, hr, hv⟩⟩

theorem nonempty : Γ.Nonempty := by
  obtain ⟨η, P, hη⟩ := H.exists_param
  exact ⟨η 0, hη.mem 0⟩

/-- The rank-zero data of `PrimitiveRanks` for the same core data. -/
theorem zeroRank : HasZeroRankData U Γ B p K Ψ := by
  obtain ⟨-, -, d, σ', hS', h0, -⟩ :=
    QS.PrimitiveRanks.proof U Γ B p s I H.filling Φ K Ψ A a 1 A₀ Ψ₀ H.core
  obtain ⟨x, hx⟩ := H.nonempty
  have hd : d = 0 := by
    rw [← hS'.rank x hx, H.signature.rank x hx]
  exact h0 hd

/-- `Bλ` vanishes on the core. -/
theorem current_transport : ∀ x ∈ Γ, magneticDerivative B (parallelCurrentCoeff B) x = 0 := by
  have hest := H.zeroRank.estimates
  dsimp only at hest
  obtain ⟨W, -, hΓW, -, C, -, hb⟩ := hest
  intro x hx
  have h := (hb x (hΓW hx)).2
  rw [Metric.infDist_zero_of_mem hx] at h
  have h1 := norm_nonneg (fderiv ℝ Ψ x)
  have h2 := norm_nonneg (fderiv ℝ p x)
  have h3 := norm_nonneg (fderiv ℝ (angularPairing B K) x)
  have h4 := abs_nonneg (magneticDerivative B (strengthSq B) x)
  have h5 := abs_nonneg (magneticDerivative B (parallelCurrentCoeff B) x)
  have h6 := norm_nonneg (boozerField B x - (angularPairing B K x)⁻¹ • K x)
  have h7 : |magneticDerivative B (parallelCurrentCoeff B) x| = 0 := by
    norm_num at h
    linarith
  exact abs_eq_zero.1 h7

/-- `λ` is constant on the core. -/
theorem exists_current : ∃ lam : ℝ, ∀ x ∈ Γ, parallelCurrentCoeff B x = lam := by
  obtain ⟨x₀, hx₀⟩ := H.nonempty
  have hE := H.equilibrium
  refine ⟨parallelCurrentCoeff B x₀, fun x hx => ?_⟩
  exact Axial.eq_on_axis_of_fderiv_field_eq_zero H.filling.axis
    (fun y hy => differentiableAt_of_contDiffOn hE.contDiffOn_parallelCurrentCoeff hE.isOpen
      (H.subset hy))
    H.current_transport x hx x₀ hx₀

/-- The curvature is positive along any magnetic parametrization. -/
theorem curvature_pos {η : ℝ → E3} {P : ℝ} (hη : IsAxisParam Γ B η P) (l : ℝ) :
    0 < Frenet.curvature η l := by
  rw [hη.curvature_eq H.equilibrium H.subset H.unit]
  exact H.core.curvature_pos _ (hη.mem l)

theorem contDiff_param {η : ℝ → E3} {P : ℝ} (hη : IsAxisParam Γ B η P) : ContDiff ℝ ∞ η :=
  hη.contDiff H.equilibrium H.subset

end Setting

end QS.ZeroMoment
