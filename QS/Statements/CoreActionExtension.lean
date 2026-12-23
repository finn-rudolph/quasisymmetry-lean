module

public import QS.Defs.CoreAction

@[expose] public section

namespace QS

/-- One orientation extends the angular action freely and its primitive
smoothly across the axis, with positive axial pairing and curvature.
See `statements/CoreActionExtension.md`. -/
def CoreActionExtension : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ),
    IsAngularFilling U Γ B p s I →
      ∀ (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ),
        IsRegularAngularAction (U \ Γ) B s I Φ K Ψ A a →
          ∃ (ε : ℝ) (Φ' : ℝ → E3 → E3) (K' : E3 → E3) (Ψ' : E3 → ℝ) (F₀ A₀ Ψ₀ : ℝ),
            (ε = 1 ∨ ε = -1) ∧
            (∀ v : ℝ, Set.EqOn (Φ' v) (Φ (ε * v)) (U \ Γ)) ∧
            Set.EqOn K' (ε • K) (U \ Γ) ∧ Set.EqOn Ψ' (ε • Ψ) (U \ Γ) ∧
            HasCoreData U Γ B p s I Φ' K' Ψ' (ε • A) (ε • a) F₀ A₀ Ψ₀ ∧
            HasCoreProducts U Γ B Φ' K' Ψ'

end QS
