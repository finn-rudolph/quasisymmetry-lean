module

public import QS.Statements.FormalRotation
import QS.Proofs.CoreFormalStart
import QS.Proofs.CoreFormalOrders

/-! `CoreFormalStart` selects a single orientation and derives the strain equation.
`CoreFormalOrders` proves the two flatness assertions together from that input. -/

namespace QS

/-- The defect identity of `AngularDefect` holds on the whole solid, so no density
assumption on nonzero speed is required for either jet conclusion. -/
public theorem CoreFormal.without_density
    {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (fill : IsAngularFilling U Γ B p s I) (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o e : E3} {r : ℝ} (circle : IsAxisCircle Γ o e r) :
    (∃ n : E3, (n = e ∨ n = -e) ∧ MatchesRotationToAllOrders Γ K o n) ∧
      ∀ x ∈ Γ, ∀ m : ℕ, iteratedFDeriv ℝ m (currentDefect B Φ) x = 0 := by
  obtain ⟨n, sign, hin⟩ := CoreFormal.input_of_core fill core circle
  have hall := CoreFormal.all_orders hin
  exact ⟨⟨n, sign, fun x hx m => (hall x hx m).1⟩, fun x hx m => (hall x hx m).2⟩

public theorem FormalRotation.proof : FormalRotation := by
  intro U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ core o e r circle _dense
  exact CoreFormal.without_density fill core circle

end QS
