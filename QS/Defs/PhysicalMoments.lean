module

public import QS.Defs.Frenet
public import QS.Defs.Moments
public import QS.Defs.RankEstimates

/-! Physical parameters of the two periodic moments at unit axial strength.
See `statements/ZeroHessianMoments.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

namespace Moments

noncomputable section

/-- Spatial field V = T × D_T T, equal to k times the Frenet binormal. -/
def V (B : E3 → E3) (x : E3) : E3 :=
  cross (fieldTangent B x) (fieldCurvature B x)

/-- The function to differentiate once more in directions V and Z. -/
def Vlambda (B : E3 → E3) : E3 → ℝ :=
  magneticDerivative (V B) (parallelCurrentCoeff B)

/-- W = N/k along the unit-speed axis. -/
def W (η : ℝ → E3) (l : ℝ) : E3 :=
  (Frenet.curvature η l)⁻¹ • Frenet.normal η l

/-- Ordinary fourth-order Taylor term in the transported coordinates
u = k a₁, v = b₁/k + m u for every physical normal displacement. -/
def HasQuartic (Ψ : E3 → ℝ) (η : ℝ → E3) (m : ℝ → ℝ) (a₄ b₄ c₄ d₄ e₄ : ℝ) : Prop :=
  ∀ l a₁ b₁ : ℝ,
    let d := a₁ • Frenet.normal η l + b₁ • Frenet.binormal η l
    let k := Frenet.curvature η l
    let u := k * a₁
    let v := b₁ / k + m l * u
    iteratedFDeriv ℝ 4 Ψ (η l) (fun _ => d) / 24 =
      a₄ * u ^ 4 + 4 * b₄ * u ^ 3 * v + 6 * c₄ * u ^ 2 * v ^ 2 +
        4 * d₄ * u * v ^ 3 + e₄ * v ^ 4

/-- Arclength mean of an uncentered right side in the two moment equations. -/
def forcingMean (P a b c : ℝ) (w m : ℝ → ℝ) : ℝ :=
  (∫ l in (0 : ℝ)..P, w l * (a + 2 * b * m l + c * (m l ^ 2 + (w l)⁻¹ ^ 2))) / P

end

end Moments

/-- Moment data for the given core parametrization and primitive.
Both means are fixed by spatial current derivatives. In Z = W − m V only
the value of m on the curve enters the direction of differentiation. -/
structure HasPhysicalMoments (B : E3 → E3) (Ψ : E3 → ℝ) (η : ℝ → E3) (P A₀ : ℝ)
    (E lam γ : ℝ) (m : ℝ → ℝ) (α β a₄ b₄ c₄ d₄ e₄ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  unit_speed : ∀ l, ‖deriv η l‖ = 1
  curvature_pos : ∀ l, 0 < Frenet.curvature η l
  current : ∀ l, parallelCurrentCoeff B (η l) = lam
  normal : ∀ l, fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.W η l) = γ
  binormal : ∀ l, Moments.Vlambda B (η l) = 0
  first_current : ∀ l, α =
    fderiv ℝ (Moments.Vlambda B) (η l) (Moments.V B (η l)) / 8
  second_current : ∀ l, β =
    fderiv ℝ (Moments.Vlambda B) (η l) (Moments.W η l - m l • Moments.V B (η l)) / 8
  quartic : Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄
  solution : IsPeriodicMomentSolution P E (2 * E ^ 2 - lam ^ 2 * E / 2) lam
    (lam - γ / 2) α β (3 / A₀ * b₄) (3 / A₀ * c₄) (3 / A₀ * d₄) (3 / A₀ * e₄)
    (fun l => Frenet.curvature η l ^ 2)
    (fun l => deriv (Frenet.curvature η) l / Frenet.curvature η l)
    (fun l => Frenet.torsion η l - lam / 2) m
  first_mean : α = Moments.forcingMean P (3 / A₀ * c₄) (3 / A₀ * d₄) (3 / A₀ * e₄)
    (fun l => Frenet.curvature η l ^ 2) m
  second_mean : β = Moments.forcingMean P (3 / A₀ * b₄) (3 / A₀ * c₄) (3 / A₀ * d₄)
    (fun l => Frenet.curvature η l ^ 2) m

end QS
