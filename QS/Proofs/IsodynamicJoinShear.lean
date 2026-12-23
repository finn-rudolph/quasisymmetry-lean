module

public import QS.Statements.IsodynamicJoinShear
import QS.Proofs.IsodynamicJoinGeometry
import QS.Proofs.IsodynamicJoinShearClaimD
import QS.Proofs.IsodynamicJoinShearGeometry

/-! `QS.IsodynamicJoinShear` from `QS.IsodynamicJoinGeometry.proof`, the transfer to meridian
coordinates (`IsodynamicJoinShearGeometry`) and the integral calculation
(`IsodynamicJoinShearAlgebra`). -/

open QS.JoinShear in
public theorem QS.IsodynamicJoinShear.proof : QS.IsodynamicJoinShear := by
  intro V B p s I X M N Φ Z o e t₀ hset hknown hjet
  have hjet1 : HasFluxStrengthJet B X t₀ 1 := fun j hj u u' => hjet j (by omega) u u'
  obtain ⟨w, P, A, F₀, K, hw, hP, hA, hF₀, -, hS, x₀, a, b, hx₀, ha, haK, hKb, hgap, hroots, -,
    himg, -⟩ := IsodynamicJoinGeometry.proof V B p s I X M N Φ Z o e t₀ hset hknown hjet1
  have hab : a < b := haK.trans hKb
  have hroots' : ∀ r, cubic F₀ A K P r = 0 ↔ r = x₀ ∨ r = a ∨ r = b := fun r => by
    rw [cubic_eq]; exact hroots r
  have hcl := meridian_closure V B p s I X M N Φ Z o e t₀ hset hknown hjet1 w P A F₀ K x₀ a b
    hw hP hA hF₀ hS hx₀ ha hab hroots' himg
  obtain ⟨Φ₁, K₁, P₁, A₁, κ, hκ, hrows, heq⟩ :=
    shear_transfer V B p s I X M N Φ Z o e t₀ hset hknown hjet w P A F₀ K x₀ a b
      hw hP hA hF₀ hS hx₀ ha hab hroots' himg
  intro c c₁ c₂
  have heq' : c₁ t₀ * deriv c₂ t₀ - c₂ t₀ * deriv c₁ t₀ =
      κ * shearIntegral F₀ Φ₁ K P A A₁ x₀ a b := heq
  rw [heq']
  exact mul_ne_zero hκ (claimD hF₀ hP hA hx₀ ha haK hKb hgap hroots' hcl hrows)
