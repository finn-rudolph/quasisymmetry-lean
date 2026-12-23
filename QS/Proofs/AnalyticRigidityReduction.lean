module

public import QS.Statements.Rigidity
public import QS.Statements.AnalyticRigidity
public import QS.Proofs.AnalyticRigiditySurface
public import QS.Proofs.NestedRegion
import QS.Lib.AccumulatingLevels
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Quasisymmetry continues from accumulating surfaces (step A2, and the theorem)

On a quasisymmetric surface two kinds of functions vanish: the normal
component of the current `curl B · ∇s` (step A3) and the ratio defects `E_v`
(step A4). Both are analytic when the field and the label are (step A5).
Their zero levels accumulate at a regular label, so they vanish on the
connected regular region (steps A1 and A2). Tangent current and vanishing
ratio defects give quasisymmetry on every compact connected level (steps A6
to A12). Then all surfaces are quasisymmetric and `QS.Rigidity` applies.
Only the statement of `QS.Rigidity` is used here.
-/

public section

namespace QS

open Filter Topology JointBoozer
open scoped ContDiff

/-- A nested equilibrium is a quasisymmetric filling exactly when the field is
quasisymmetric on every flux surface. -/
theorem isQuasisymmetricFilling_iff {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} :
    IsQuasisymmetricFilling U Γ B p s ↔ IsNestedEquilibrium U Γ B p s ∧
      ∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s :=
  ⟨fun h => ⟨⟨h.solid, h.equilibrium, h.nonzero, h.axis, h.label⟩, h.quasisymmetric⟩,
    fun h => ⟨h.1.solid, h.1.equilibrium, h.1.nonzero, h.1.axis, h.1.label, h.2⟩⟩

namespace Analytic

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}

/-- Step A2 for a regular label. An analytic function `g` that vanishes on
the levels `s = t`, for labels `t` accumulating at an attained label `t₀`,
vanishes on the connected open set `V`. The label need only be smooth. -/
theorem eqOn_zero_of_accPt {V : Set E3} {s g : E3 → ℝ} (hV : IsOpen V) (hc : IsPreconnected V)
    (hs : ContDiffOn ℝ ∞ s V) (hr : ∀ x ∈ V, gradient s x ≠ 0) (hg : AnalyticOnNhd ℝ g V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s '' V) {T : Set ℝ} (hT : AccPt t₀ (𝓟 T))
    (h0 : ∀ t ∈ T, ∀ x ∈ leaf V s t, g x = 0) : ∀ x ∈ V, g x = 0 := by
  obtain ⟨x, hx, rfl⟩ := ht₀
  have hsx := hs.contDiffAt (hV.mem_nhds hx)
  have hd := hsx.hasStrictFDerivAt (hsx.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hne : fderiv ℝ s x ≠ 0 := by
    intro he
    exact hr x hx (by simp [gradient, he])
  exact fun _ hy => zero_of_accumulating_levels hV hc hx hd hne hg hT
    (fun y hy ht => h0 _ ht y ⟨hy, rfl⟩) hy

/-- Accumulating quasisymmetric surfaces force quasisymmetry on every
surface. The normal current and all ratio defects continue to the whole
regular region, and each surface is then quasisymmetric by step A12. Only
the field off the axis enters. -/
theorem quasisymmetric_everywhere {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    (hN : IsNestedEquilibrium U Γ B p s) (hBV : AnalyticOnNhd ℝ B (U \ Γ))
    (hs : AnalyticOnNhd ℝ s (U \ Γ)) {t₀ : ℝ} (ht₀ : t₀ ∈ s '' (U \ Γ))
    (hT : AccPt t₀ (𝓟 (quasisymmetricLabels U Γ B s))) :
    ∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s := by
  have hF := frameHyp hN
  have hcn := isPreconnected_regular hN
  -- Step A2 applied to the functions of steps A3 and A4, analytic by step A5.
  have hJ := eqOn_zero_of_accPt hF.isOpen hcn hF.label hF.regular (analytic_current hBV hs) ht₀ hT
    (fun t ht x hx => by
      obtain ⟨-, X, -, -, -, hX, -⟩ := ht
      exact current_tangent hF hX x hx)
  have hE := fun v => eqOn_zero_of_accPt hF.isOpen hcn hF.label hF.regular
    (analytic_ratioDefect hBV hs hF.nonzero v) ht₀ hT
    (fun t ht x hx => ratioDefect_eq_zero hF ht.2 v x hx)
  intro t ht
  exact quasisymmetricOn_of_current_ratio hF (fun z hz => hN.equilibrium.solenoidal z hz.1)
    hJ (hN.label.compact t ht) (hN.label.connected t ht) (fun v y hy => hE v y hy.1)

end Analytic

/-- The theorem on accumulating surfaces from smooth rigidity: with all surfaces quasisymmetric,
the equilibrium is a quasisymmetric filling. -/
theorem AnalyticRigidity_of (hR : Rigidity) : AnalyticRigidity := by
  rintro U Γ B p s hN hB hs ⟨t₀, ht₀, hT⟩
  have hQ := Analytic.quasisymmetric_everywhere hN (fun x hx => hB x hx.1) hs ht₀ hT
  obtain ⟨o, e, r, hc, hr, -⟩ := hR U Γ B p s
    (isQuasisymmetricFilling_iff.mpr ⟨hN, hQ⟩)
  exact ⟨hQ, o, e, r, hc, hr⟩

end QS
