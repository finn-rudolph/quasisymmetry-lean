module

public import QS.Defs.CoreAction
public import QS.Defs.Frenet
public import QS.Defs.NormalJets
public import QS.Defs.Rotation

@[expose] public section

namespace QS

/-- With either sign of the definite action primitive, the closed magnetic axis
is a whole circle in physical units, even at constant pressure.
See `statements/DefiniteCircle.md`. -/
def DefiniteCircle : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ ε : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
        HasPrimitiveSignature Γ K Ψ 2 ε →
          ∃ (o e : E3) (κ : ℝ) (η : ℝ → E3) (P : ℝ),
            IsAxisCircle Γ o e κ⁻¹ ∧ IsClosedCurve η P ∧ Set.range η = Γ ∧
            (∀ l, deriv η l = fieldTangent B (η l)) ∧ HasConstantFrenetData η P κ 0

end QS
