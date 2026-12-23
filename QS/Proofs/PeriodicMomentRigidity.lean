module

public import QS.Statements.PeriodicMomentRigidity
import QS.Proofs.PeriodicMomentConstant
import QS.Proofs.PeriodicMomentNonconstant

/-! `PeriodicMomentRigidity`. Split on the forcing polynomial: constant (`p₁ = p₂ = p₃ = 0`,
proved in `PeriodicMomentConstant`) or nonconstant (`PeriodicMomentNonconstant`). -/

public theorem QS.PeriodicMomentRigidity.proof : QS.PeriodicMomentRigidity := by
  intro L E g lam C α β p₀ p₁ p₂ p₃ w x y m h
  by_cases hp : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hp
    exact h.rigid_of_const
  · exact h.rigid_of_nonconst hp
