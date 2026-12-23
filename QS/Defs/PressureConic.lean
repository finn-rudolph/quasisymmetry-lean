module

public import QS.Defs.PressureArc

/-! Conics and lower waves in `statements/ThirdSpeedExclusion.md`. -/

@[expose] public section

namespace QS.PressureData

/-- Signed frequency and geometry of `ParticularConics`, also allowing the type
4/3 candidate from the cubic classification. -/
def HasConicTypeOn (d : PressureData) (J : Set ℝ) (a A ω l₀ : ℝ) : Prop :=
  (a = 1 ∨ a = 2 ∨ a = 4 / 3) ∧ 1 < A ∧ ω ≠ 0 ∧ d.profiles.n = a * ω ∧
    ∀ l ∈ J,
      d.kSq l = A + Real.sqrt (A ^ 2 - 1) * Real.cos (2 * ω * (l - l₀)) ∧
      d.σ l = (deriv d.k l / d.k l) / ω ∧
      d.τ l = d.profiles.I₂ + (1 - a) * A * ω - ω / d.kSq l

/-- With Z = ξ + iη, the one allowed lower pair equals (U + iV) times Z or Z².
Quartics are separate. -/
def HasLowerWaveOn (d : PressureData) (J : Set ℝ) (a A ω U V : ℝ) : Prop :=
  let ξ := fun l => d.kSq l - A
  let η := fun l => -(d.k l * deriv d.k l) / ω
  let wave := fun (j m : ℕ) (x y : ℝ → ℝ) =>
    ∀ l ∈ J, d.modes.a j m l = U * x l - V * y l ∧
      d.modes.b j m l = V * x l + U * y l
  d.modes.AbsentOn J 1 1 ∧
    ((a = 1 ∧ wave 2 2 ξ η ∧ d.modes.AbsentOn J 3 1 ∧ d.modes.AbsentOn J 3 3) ∨
     (a = 2 ∧ d.modes.AbsentOn J 2 2 ∧ wave 3 1 ξ η ∧ d.modes.AbsentOn J 3 3) ∨
     (a = 4 / 3 ∧ d.modes.AbsentOn J 2 2 ∧ d.modes.AbsentOn J 3 1 ∧
       wave 3 3 (fun l => ξ l ^ 2 - η l ^ 2) (fun l => 2 * ξ l * η l)))

end QS.PressureData
