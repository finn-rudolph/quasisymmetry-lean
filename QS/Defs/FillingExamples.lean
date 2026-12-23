module

public import QS.Defs.Space

/-! A resonant field and a varying-pressure field on the same solid torus.
See the examples in `statements/AngularRigidity.md`. -/

@[expose] public section

namespace QS.FillingExample

noncomputable section

/-- Squared cylindrical radius. -/
def q (x : E3) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Squared disk radius in the coordinates `(R² - 1, R z)`. -/
def s (x : E3) : ℝ := (q x - 1) ^ 2 + q x * x 2 ^ 2

/-- The open solid on which `1/2 < q < 3/2`. -/
def U : Set E3 := {x | s x < 1 / 4}

/-- Unit circle in the horizontal plane. -/
def Γ : Set E3 := {x | q x = 1 ∧ x 2 = 0}

/-- Regular label interval. -/
def I : Set ℝ := Set.Ioo 0 (1 / 4)

/-- Upward unit direction. -/
def north : E3 := !₂[0, 0, 1]

/-- The azimuthal field `eφ / R` on `U`. -/
def resonant (x : E3) : E3 := !₂[-x 1 / q x, x 0 / q x, 0]

/-- The field with poloidal components `(-2 R z, 4 (R² - 1) + 2 z²)` and the same swirl. -/
def varying (x : E3) : E3 :=
  !₂[-2 * x 0 * x 2 - x 1 / q x,
     -2 * x 1 * x 2 + x 0 / q x,
     4 * (q x - 1) + 2 * x 2 ^ 2]

/-- Pressure for `varying` with an arbitrary additive constant. -/
def pressure (p₀ : ℝ) (x : E3) : ℝ := p₀ - 10 * s x

end

end QS.FillingExample
