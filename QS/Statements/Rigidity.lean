module

public import QS.Defs.QuasisymmetricFilling

/-! Rigidity of quasisymmetric equilibria with nested flux surfaces.
`QS.Rigidity.proof` in `QS.Proofs.Rigidity` proves the proposition below.
See `statements/Rigidity.md` for the mathematical statement and the winding conventions. -/

@[expose] public section

namespace QS

/-- In a quasisymmetric filling, the magnetic axis is a circle. All rotations about the
normal through its centre preserve the domain, carry the field to itself and preserve each
flux surface. The field strength varies on every sufficiently small positive level of `s`.

Where the strength varies, each primitive representation with phase `Mθ - Nφ` has
core winding pair `±(M, -N)`. Preferred angles exist there and have `M = ±1`, `N = 0`.
Levels of constant strength also admit preferred angles. If `curl B = μ B` throughout
the domain, then off the axis `μ` is a smooth function of `s`. -/
def Rigidity : Prop :=
  ∀ (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ),
    IsQuasisymmetricFilling U Γ B p s →
      ∃ (o e : E3) (r : ℝ),
        IsAxisCircle Γ o e r ∧
        IsRotationSymmetry U Γ B s (s '' (U \ Γ)) o e ∧
        (∃ t₀ ∈ s '' (U \ Γ), ∀ t ∈ s '' (U \ Γ), t ≤ t₀ →
          ¬ HasConstantStrength (leaf (U \ Γ) s t) B) ∧
        (∀ t ∈ s '' (U \ Γ), ¬ HasConstantStrength (leaf (U \ Γ) s t) B →
          HasPreferredHelicity (leaf (U \ Γ) s t) B s o e r) ∧
        (∀ t ∈ s '' (U \ Γ), HasConstantStrength (leaf (U \ Γ) s t) B →
          HasPreferredPhase (leaf (U \ Γ) s t) B s o e r) ∧
        ForceFreeProfileOn U Γ B s (s '' (U \ Γ))

end QS
