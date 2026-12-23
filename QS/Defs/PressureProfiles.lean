module

public import QS.Defs.TransportPairs

/-! Real arclength data for the equations of `statements/PressureRows.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


/-- One set of real coefficients for all rows. b i j is used for 2 ≤ i+j ≤ 5.
I₂ and j₂ multiply q = 2ψ. The pp coefficients belong to dpPhys/dψ. -/
structure PressureProfiles where
  b : ℕ → ℕ → ℝ
  g : ℝ
  n : ℝ
  I₂ : ℝ
  I₄ : ℝ
  I₆ : ℝ
  j₂ : ℝ
  j₄ : ℝ
  pp : ℝ
  pp2 : ℝ
  pp4 : ℝ

/-- Inputs to the differential equations, independent of a physical realization. -/
structure PressureData where
  profiles : PressureProfiles
  k : ℝ → ℝ
  τ : ℝ → ℝ
  σ : ℝ → ℝ
  modes : TransportPairs

namespace PressureData

def kSq (d : PressureData) (l : ℝ) : ℝ := d.k l ^ 2

def x (d : PressureData) (l : ℝ) : ℝ := -d.profiles.n * d.σ l

def pD (d : PressureData) (l : ℝ) : ℝ := deriv d.k l / d.k l + d.x l

def Yc (d : PressureData) (l : ℝ) : ℝ := d.τ l - d.profiles.I₂ + d.profiles.n / d.kSq l

def Gc (d : PressureData) (l : ℝ) : ℝ := d.pD l ^ 2 + d.Yc l ^ 2

/-- Regularity and oscillator laws for the four tested degrees. This predicate
leaves the shear coefficients free even for a quartic addition. -/
structure RegularOn (d : PressureData) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  transverse : d.profiles.n ≠ 0
  positive : ∀ l ∈ J, 0 < d.k l
  curvature : ContDiffOn ℝ ∞ d.k J
  torsion : ContDiffOn ℝ ∞ d.τ J
  tilt : ContDiffOn ℝ ∞ d.σ J
  modes : ∀ j m : ℕ, j ≤ 4 → TransportPairs.slot j m →
    d.modes.OscillatesOn d.profiles.n J j m

/-- Physical selection at level six. The particular alternative includes
any flat residual and ignores higher untested modes. -/
def CompatibleOn (d : PressureData) (J : Set ℝ) : Prop :=
  let r := d.profiles
  0 < r.g ∧ r.b 0 3 = 0 ∧
  ((∀ j m : ℕ, j ≤ 4 → TransportPairs.slot j m → d.modes.AbsentOn J j m) ∨
    (r.j₂ = 0 ∧ r.j₄ = 0 ∧ ∃ (p : ℤ) (h : ℕ), IsReducedSpeed (r.g * r.n) p h ∧
      ∀ j m : ℕ, j ≤ 4 → TransportPairs.slot j m → ¬h ∣ m → d.modes.AbsentOn J j m))

def RiccatiOn (d : PressureData) (J : Set ℝ) : Prop :=
  ∀ l ∈ J, 2 * d.τ l + d.kSq l * deriv d.σ l +
    d.profiles.n * ((d.kSq l)⁻¹ + d.kSq l * (1 + d.σ l ^ 2)) = 2 * d.profiles.I₂

/-- The curvature and tilt equations in the shifted variables x, pD and Yc. -/
def RatesOn (d : PressureData) (J : Set ℝ) : Prop :=
  ∀ l ∈ J,
    deriv d.k l = d.k l * (d.pD l - d.x l) ∧
    deriv d.x l = d.x l ^ 2 + d.profiles.n ^ 2 * (1 - (d.kSq l ^ 2)⁻¹) +
      2 * d.profiles.n * d.Yc l / d.kSq l

def without (d : PressureData) (j : ℕ) : PressureData :=
  { d with modes := d.modes.without j }

end PressureData

end

end QS
