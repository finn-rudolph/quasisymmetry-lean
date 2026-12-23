module

public import QS.Defs.PressureProfiles
public import QS.Defs.DiskPolynomial

/-! Mean force balance and radial reconstruction. See `statements/PressureRows.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


namespace Pressure

/-- Strength in the linear gauge, through degree five. -/
def strength (r : PressureProfiles) : Poly :=
  1 + u + ∑ m ∈ Finset.Icc 2 5, ∑ j ∈ Finset.range (m + 1),
    scalar (r.b (m - j) j) * u ^ (m - j) * v ^ j

/-- Truncated reciprocal square about the unit axial value. -/
def invStrengthSq (r : PressureProfiles) : Poly :=
  through (∑ a ∈ Finset.range 6, scalar ((-1 : ℝ) ^ a * ((a : ℝ) + 1)) *
    (strength r - 1) ^ a) 5

/-- Angular covariant coefficient with q already factored out. -/
def angular (r : PressureProfiles) : Poly :=
  scalar r.I₂ + scalar r.I₄ * q + scalar r.I₆ * q ^ 2

def speed (r : PressureProfiles) : Poly :=
  scalar r.n + scalar r.j₂ * q + scalar r.j₄ * q ^ 2

def pressureSlope (r : PressureProfiles) : Poly :=
  scalar r.pp + scalar r.pp2 * q + scalar r.pp4 * q ^ 2

/-- Unit-circle mean of the homogeneous part of degree two. -/
def mean₂ (s : Poly) : Poly :=
  scalar (1 / 2) * axial (coeff s 2 0 + coeff s 0 2)

/-- Unit-circle mean of the homogeneous part of degree four. -/
def mean₄ (s : Poly) : Poly :=
  scalar (1 / 8) * (3 * axial (coeff s 4 0) + axial (coeff s 2 2) + 3 * axial (coeff s 0 4))

/-- G + ω I through degree six. Force determines each coefficient
from earlier ones, with the term ω_ψ I for variable speed. -/
def combined (r : PressureProfiles) : Poly :=
  let inv := invStrengthSq r
  let h₂ := 1 - scalar (r.pp / 2) * q
  let μ₂ := mean₂ (inv * h₂)
  let h₄ := h₂ + scalar (1 / 4) *
    (scalar (2 * r.j₂ * r.I₂ - r.pp2) - scalar r.pp * μ₂) * q ^ 2
  let μ₄ := mean₄ (inv * h₄)
  h₄ + scalar (1 / 6) *
    (scalar (2 * r.j₂ * r.I₄ + 4 * r.j₄ * r.I₂ - r.pp4) -
      scalar r.pp * μ₄ - scalar r.pp2 * μ₂) * q ^ 3

def longitudinal (r : PressureProfiles) : Poly :=
  through (combined r - speed r * q * angular r) 6

def density (r : PressureProfiles) : Poly :=
  through (invStrengthSq r * combined r) 5

/-- Invert R on the centered degrees 1 through 4. -/
def angularInverse (f : Poly) : Poly :=
  let f₁ := degreePart f 1
  let f₂ := degreePart f 2
  let f₃ := degreePart f 3
  let f₄ := degreePart f 4
  (-R f₁) - scalar (1 / 4) * R f₂ -
    scalar (1 / 9) * (10 * R f₃ + R (R (R f₃))) -
    scalar (1 / 64) * (20 * R f₄ + R (R (R f₄)))

/-- 1/ω is needed only through q since the centered source starts in degree one. -/
def particular (r : PressureProfiles) : Poly :=
  let s := density r
  let f := pressureSlope r * (s - 1 - mean₂ s * q - mean₄ s * q ^ 2)
  through ((scalar (r.n⁻¹) - scalar (r.j₂ / r.n ^ 2) * q) * angularInverse f) 4

/-- Real and imaginary parts of (u + i v)^m. -/
def harmonic : ℕ → Poly × Poly
  | 0 => (1, 0)
  | m + 1 =>
    let z := harmonic m
    (u * z.1 - v * z.2, v * z.1 + u * z.2)

/-- All transported harmonics at degree j before imposing any arithmetic
restriction. Power of q restores the degree without changing the harmonic. -/
def transported (c : TransportPairs) (j : ℕ) : Poly :=
  ∑ m ∈ Finset.Icc 1 j, if j % 2 = m % 2 then
    q ^ ((j - m) / 2) *
      (axial (c.a j m) * (harmonic m).1 + axial (c.b j m) * (harmonic m).2)
    else 0

def radial (d : PressureData) : Poly :=
  particular d.profiles + ∑ j ∈ Finset.Icc 1 4, transported d.modes j

end Pressure

end

end QS
