module

public import QS.Defs.Frenet
public import QS.Defs.Rotation

@[expose] public section

namespace QS

/-- For a closed curve with constant positive curvature and constant torsion,
the torsion vanishes and the image is a whole circle. On a given circle a
constant-speed primitive orbit of period 2π selects the unit rotation.
See `statements/ClosedFrenetCircle.md`. -/
def ClosedFrenetCircle : Prop :=
  (∀ (γ : ℝ → E3) (P κ τ : ℝ), HasConstantFrenetData γ P κ τ →
    τ = 0 ∧
    (∃ o e : E3, IsAxisCircle (Set.range γ) o e κ⁻¹ ∧
      ∀ s, γ s + κ⁻¹ • Frenet.normal γ s = o ∧ Frenet.binormal γ s = e) ∧
    (Set.InjOn γ (Set.Ico 0 P) →
      P = 2 * Real.pi / κ ∧ Set.BijOn γ (Set.Ico 0 P) (Set.range γ))) ∧
  (∀ (Γ : Set E3) (o e : E3) (r : ℝ), IsAxisCircle Γ o e r →
    ∀ (K : E3 → E3) (η : ℝ → E3) (c : ℝ), IsConstantSpeedOrbit Γ K η c →
      c = r ∧ ∃! n : E3, (n = e ∨ n = -e) ∧ ∀ x ∈ Γ, K x = cross n (x - o))

end QS
