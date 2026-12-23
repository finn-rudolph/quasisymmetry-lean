module

public import QS.Defs.PhysicalMoments

@[expose] public section

namespace QS

/-- At unit axial strength, a zero primitive Hessian gives periodic moments
for every initial shear, including a vanishing quartic and both current subtractions.
See `statements/ZeroHessianMoments.md`. -/
def ZeroHessianMoments : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (A₀ Ψ₀ σ : ℝ),
        HasCoreData U Γ B p s I Φ K Ψ A a 1 A₀ Ψ₀ →
        HasPrimitiveSignature Γ K Ψ 0 σ →
          (∀ x ∈ Γ, iteratedFDeriv ℝ 3 Ψ x = 0) ∧
          HasIdentityTransverseReturn Γ B ∧
          ∃ E lam γ : ℝ, ∀ (η : ℝ → E3) (P : ℝ),
            IsClosedCurve η P → Set.range η = Γ → (∀ l, deriv η l = B (η l)) →
              ∀ h : ℝ, ∃ (m : ℝ → ℝ) (α β a₄ b₄ c₄ d₄ e₄ : ℝ),
                m 0 = h ∧ HasPhysicalMoments B Ψ η P A₀ E lam γ m α β a₄ b₄ c₄ d₄ e₄

end QS
