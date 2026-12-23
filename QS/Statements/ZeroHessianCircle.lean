module

public import QS.Defs.Frenet
public import QS.Defs.RankEstimates
public import QS.Defs.Rotation

@[expose] public section

namespace QS

/-- In physical units a zero primitive Hessian forces a circular axis.
Both torsion and the parallel current coefficient vanish on it, even for
a flat primitive.
See `statements/ZeroHessianCircle.md`. -/
def ZeroHessianCircle : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (F₀ A₀ Ψ₀ σ : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀ →
        HasPrimitiveSignature Γ K Ψ 0 σ →
          (∀ x ∈ Γ, parallelCurrentCoeff B x = 0) ∧
          ∃ (o e : E3) (κ : ℝ) (η : ℝ → E3) (P : ℝ),
            IsAxisCircle Γ o e κ⁻¹ ∧ IsClosedCurve η P ∧ Set.range η = Γ ∧
            (∀ l, deriv η l = fieldTangent B (η l)) ∧ HasConstantFrenetData η P κ 0

end QS
