module

public import QS.Defs.Moments
public import QS.Defs.RankOneSources

/-! Binormal kernel with zero mixed cubic. The expressions from
`statements/PeriodicMomentRigidity.md` have a different drift and second equation here. -/

@[expose] public section

namespace QS.RankOne.Data

noncomputable section

def y (d : Data) (l : ℝ) : ℝ := d.τ l - d.c.I

/-- The two moment identities apply on r > 0. The drift in m contributes
the final −DS in (3), with no free subtraction constants here. -/
def HasDriftingMoments (d : Data) (E : ℝ) : Prop :=
  let w := d.K
  let x := d.L₀
  let y := d.y
  let m := -d.s
  let g := 2 * E ^ 2 - 2 * d.c.I ^ 2 * E
  let S := Moments.S E x y
  let T := Moments.T E g (2 * d.c.I) (2 * d.c.I - d.c.P) w x y m
  let p₀ := 3 * d.c.higher 3 1 / 4
  let p₁ := d.c.higher 2 2 / 2
  let p₂ := 3 * d.c.higher 1 3 / 4
  let p₃ := 3 * d.c.higher 0 4
  0 < E ∧ d.c.d₃ = 0 ∧ ∀ l : ℝ,
    d.energy l = E ∧ deriv w l = 2 * w l * x l ∧
    deriv m l = 1 + 2 * y l / w l ∧
    (0 < Moments.r x y l →
      deriv (deriv S) l = w l * (p₁ + 2 * p₂ * m l + p₃ * (m l ^ 2 + (w l)⁻¹ ^ 2)) ∧
      deriv T l = w l * (p₀ + 2 * p₁ * m l + p₂ * (m l ^ 2 + (w l)⁻¹ ^ 2)) - deriv S l)

/-- The one pair of real constants for the entire varying trajectory. -/
def TravellingWave (d : Data) : Prop :=
  ∃ v c : ℝ, ∀ l : ℝ,
    deriv d.L₀ l = c * d.y l / d.K l - d.K l / 4 ∧
    deriv d.y l = -c * d.L₀ l / d.K l ∧ 2 * d.y l = v + c / d.K l

end

end QS.RankOne.Data
