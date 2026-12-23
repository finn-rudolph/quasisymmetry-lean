module

public import QS.Defs.CoreAction
import QS.Lib.Vector3
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionAxis
import QS.Proofs.CoreActionProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Core data and products of an extension oriented by `B`.

`core_of_extension`: a regular action on `U \ Γ` that extends to a smooth free action on `U` with
a smooth primitive, has `dρ = (a/A)(s) ds` near the core for a smooth `ρ`, has orbit products
(the slice theorem) and nonnegative pairing at one core point, satisfies `HasCoreData` at the
`F₀` of `AxialStrength` and `HasCoreProducts`. The pairing is then constant and positive on `Γ`. -/

public section

namespace QS.CoreAction

open Set Filter Topology
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
  {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

theorem core_of_extension (hF : IsAngularFilling U Γ B p s I)
    (hR : IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a) (hA : IsFreeCircleAction U Φ K)
    (hP : IsActionPrimitive U B K Ψ)
    (hslice : ∀ x ∈ U, ∀ N : Set E3, IsOpen N → (∀ v : ℝ, Φ v x ∈ N) →
      ∃ X : ℝ × ℝ × ℝ → E3, IsOrbitProduct U Φ x X ∧ X '' solidCover ⊆ N)
    {N : Set E3} {ρ : E3 → ℝ} (hN : IsOpen N) (hΓN : Γ ⊆ N) (hNU : N ⊆ U)
    (hρ : ContDiffOn ℝ ∞ ρ N)
    (hρd : ∀ y ∈ N \ Γ, A (s y) ≠ 0 ∧ fderiv ℝ ρ y = (a (s y) / A (s y)) • fderiv ℝ s y)
    {x₀ : E3} (hx₀ : x₀ ∈ Γ) (hsign : 0 ≤ angularPairing B K x₀) {F₀ : ℝ}
    (hax : HasAxialStrength Γ B p F₀) :
    ∃ A₀ Ψ₀ : ℝ, HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ ∧ HasCoreProducts U Γ B Φ K Ψ := by
  have hΓU : Γ ⊆ U := hF.axis.1
  set A₀ := angularPairing B K x₀ with hA₀
  have hAc : ∀ x ∈ Γ, angularPairing B K x = A₀ := fun x hx =>
    eq_on_core_of_factor hF (pairing_continuousOn hF hA) hR.pairing x hx x₀ hx₀
  have hgen : ∀ x ∈ Γ, K x = (A₀ / F₀) • B x := by
    intro x hx
    rw [generator_on_core hF hR hP x hx, hAc x hx, hax.strength_eq x hx]
  have hA₀ne : A₀ ≠ 0 := by
    intro h0
    apply hA.nonzero x₀ (hΓU hx₀)
    rw [hgen x₀ hx₀, h0, zero_div, zero_smul]
  have hA₀pos : 0 < A₀ := lt_of_le_of_ne hsign (Ne.symm hA₀ne)
  have hc : A₀ / F₀ ≠ 0 := div_ne_zero hA₀ne hax.positive.ne'
  have horbit := orbit_eq_core hF hA hc hgen
  obtain ⟨ψ, -, -, hψ⟩ := hR.radial
  have hΨc : ∀ x ∈ Γ, Ψ x = Ψ x₀ := fun x hx =>
    eq_on_core_of_factor hF hP.smooth.continuousOn hψ x hx x₀ hx₀
  have hstr := strength_invariant_solid hF hR hA
  have hcrit := critical_on_core hF hR hP
  refine ⟨A₀, Ψ x₀, ?_, ?_⟩
  · exact
      { extended := ⟨hR, hA, hP⟩
        strength_invariant := hstr
        field_invariant := field_invariant_solid hF hR hA
        volume_invariant := volume_invariant_solid hF hR hA
        commute := commute_solid hF hR hA
        solenoidal := solenoidal_solid hF hR hA
        axial := hax
        curvature_pos := curvature_pos_core hF hA hstr horbit hax
        orbit := horbit
        pairing_pos := hA₀pos
        pairing := hAc
        generator := hgen
        value := hΨc
        critical := hcrit }
  · exact hasCoreProducts_of hF hR hA hP hslice horbit
      (fun x hx => (hAc x hx).symm ▸ hA₀pos) hcrit hN hΓN hNU hρ hρd

end QS.CoreAction
