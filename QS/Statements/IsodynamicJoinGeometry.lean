module

public import QS.Defs.FamilyTranslation

@[expose] public section

namespace QS

/-- A flux jet through order one forces nonzero speed, force coefficient and
pairing. A cubic describes the two reflected meridian arcs and simple turns.
See `statements/IsodynamicJoinGeometry.md`. -/
def IsodynamicJoinGeometry : Prop :=
  ∀ (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (Φ : ℝ → E3 → E3) (Z : E3 → E3) (o e : E3) (t₀ : ℝ),
    FrontierSetting V B p s I X M N Φ Z o e t₀ →
    MatchesRotationOn V s (I ∩ Set.Iio t₀) Z o e →
    HasFluxStrengthJet B X t₀ 1 →
      let S := leaf V s t₀
      let F := strengthSq B
      let R := rotationField o e
      let ρ := fun y => ‖R y‖
      let x := fun y => ρ y ^ 2
      let z := fun y => inner ℝ (y - o) e
      let G := fun y => cross (B y) (Z y)
      let T := fun y => cross ((ρ y)⁻¹ • R y) (‖G y‖⁻¹ • G y)
      let Tρ := fun y => fderiv ℝ ρ y (T y)
      ∃ w P A F₀ K : ℝ, w ≠ 0 ∧ P ≠ 0 ∧ A ≠ 0 ∧ 0 < F₀ ∧ A * (2 * K * F₀ - A ^ 2 * P) ≠ 0 ∧
        let c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2
        (∀ y ∈ S, 0 < ρ y ∧ G y = w • gradient s y ∧
          gradient (fun a => p a + F a / 2) y = P • G y ∧
          angularPairing B Z y = A ∧ F y = F₀ ∧
          inner ℝ (G y) (gradient ρ y) = ρ y * (K - P * x y / 2) ∧
          inner ℝ (G y) e ^ 2 = c (x y)) ∧
        ∃ x₀ a b : ℝ, x₀ < 0 ∧ 0 < a ∧ a < 2 * K / P ∧ 2 * K / P < b ∧ a * F₀ > A ^ 2 ∧
          (∀ r, c r = 0 ↔ r = x₀ ∨ r = a ∨ r = b) ∧
          (∀ r, c r = 0 → deriv c r ≠ 0) ∧ x '' S = Set.Icc a b ∧
          (∀ y ∈ S, (inner ℝ (G y) e = 0 ↔ x y = a ∨ x y = b) ∧
            (inner ℝ (G y) e = 0 →
              fderiv ℝ Tρ y (T y) = ρ y * deriv c (x y) / (x y * F₀ - A ^ 2) ∧
              fderiv ℝ Tρ y (T y) ≠ 0)) ∧
          ∃ (zc : ℝ) (h : ℝ → ℝ), ContinuousOn h (Set.Icc a b) ∧ h a = 0 ∧ h b = 0 ∧
            (∀ r ∈ Set.Ioo a b, 0 < h r) ∧
            (fun y => (x y, z y)) '' S =
              {q : ℝ × ℝ | q.1 ∈ Set.Icc a b ∧ (q.2 = zc + h q.1 ∨ q.2 = zc - h q.1)}

end QS
