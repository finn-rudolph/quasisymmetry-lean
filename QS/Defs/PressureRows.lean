module

public import QS.Defs.PressureShape

/-! The ten pressure identities and their increments. See `statements/PressureRows.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


namespace Pressure

/-- Post-solve column with v exponent i, for 2 ≤ m ≤ 5 and i < m. -/
def C (d : PressureData) (m i : ℕ) : ℝ → ℝ :=
  column d (shape d m) m i

def Q (d : PressureData) (m : ℕ) (l : ℝ) : ℝ :=
  ((m : ℝ) - 1) * d.profiles.n * C d m 0 l

/-- Riccati and the first three rows. Domain and clock conditions are
separate, so the raw identities also apply on a particular arc. -/
def P4 (d : PressureData) (J : Set ℝ) : Prop :=
  d.RiccatiOn J ∧ ∀ l ∈ J, Q d 2 l = 0 ∧ C d 3 2 l = 0 ∧ Q d 3 l = 0

def P5 (d : PressureData) (J : Set ℝ) : Prop :=
  P4 d J ∧ ∀ l ∈ J, C d 4 2 l = 0 ∧ C d 4 3 l = 0 ∧ Q d 4 l = 0

/-- Level six is physical order five, including the sixth angular degree. -/
def P6 (d : PressureData) (J : Set ℝ) : Prop :=
  P5 d J ∧ ∀ l ∈ J, C d 5 2 l = 0 ∧ C d 5 3 l = 0 ∧ C d 5 4 l = 0 ∧ Q d 5 l = 0

/-- Terminal polynomial before solving for the free binormal coefficient. -/
def initialTerminal (d : PressureData) (m : ℕ) : Poly :=
  terminal d (beforeFree d m (shape d (m - 1))) m

/-- Compare with the same data after deleting precisely the newest pairs. -/
def deltaQ (d : PressureData) (m : ℕ) (l : ℝ) : ℝ :=
  Q d m l - Q (d.without (m - 1)) m l

def deltaC (d : PressureData) (m i : ℕ) (l : ℝ) : ℝ :=
  C d m i l - C (d.without (m - 1)) m i l

/-- Direct change before the last solve, pivot cancellation and the complete
terminal increments. Earlier modes stay in both reconstructions. -/
structure HasIncrementsOn (d : PressureData) (J : Set ℝ) : Prop where
  direct : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ i : ℕ, i < m → ∀ l ∈ J,
    coeff (initialTerminal d m - initialTerminal (d.without (m - 1)) m) (m - 1 - i) i l =
      coeff (R (transported d.modes (m - 1))) (m - 1 - i) i l / ((m : ℝ) + 1)
  pivot : ∀ m : ℕ, 2 ≤ m → m ≤ 5 → ∀ l ∈ J, C d m 1 l = 0
  linear : ∀ l ∈ J,
    let a := d.modes.a 1 1 l
    let b := d.modes.b 1 1 l
    deltaQ d 2 l = 2 * (d.pD l * a + d.profiles.n * b) / 3
  quadratic : ∀ l ∈ J,
    let a := d.modes.a 2 2 l
    let b := d.modes.b 2 2 l
    deltaQ d 3 l = 2 * d.pD l * a + 3 * d.profiles.n * b ∧
    deltaC d 3 2 l = -b / 2
  cubic : ∀ l ∈ J,
    let a := d.modes.a 3 1 l
    let b := d.modes.b 3 1 l
    let c := d.modes.a 3 3 l
    let e := d.modes.b 3 3 l
    deltaQ d 4 l = (2 * d.pD l * (a + 9 * c) + 4 * d.profiles.n * (b + 9 * e)) / 5 ∧
    deltaC d 4 2 l = (b - 9 * e) / 5 ∧ deltaC d 4 3 l = (3 * c - a) / 5
  quartic : ∀ l ∈ J,
    let a := d.modes.a 4 2 l
    let b := d.modes.b 4 2 l
    let c := d.modes.a 4 4 l
    let e := d.modes.b 4 4 l
    deltaQ d 5 l = (4 * d.pD l * (a + 4 * c) + 8 * d.profiles.n * (b + 5 * e)) / 3 ∧
    deltaC d 5 2 l = -4 * e ∧ deltaC d 5 3 l = (-2 * a + 8 * c) / 3 ∧
    deltaC d 5 4 l = (-b + 2 * e) / 3

end Pressure

end

end QS
