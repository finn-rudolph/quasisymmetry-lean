module

public import QS.Proofs.CoreZeroBackground
public import QS.Proofs.CoreZeroContact
public import QS.Proofs.CoreZeroPoint

/-! Orbit notation in the physical units of the filling. The letter s in Background is always the
punctured label. The size used in the estimates is denoted by size. -/

@[expose] public section

namespace QS.CoreZero

open Filter Topology Asymptotics Set CoreVariation
open scoped ContDiff

noncomputable section

def normal (B : E3 → E3) (x : E3) :=
  ‖fieldCurvature B x‖⁻¹ • fieldCurvature B x

def binormal (B : E3 → E3) (x : E3) := cross (fieldTangent B x) (normal B x)

/-- Complex bilinear, in the physical field (no speed division). -/
def shear (B : E3 → E3) (x : E3) : ℂ :=
  let n := normal B x
  let l := binormal B x
  let M := fderiv ℝ B x
  ↑(inner ℝ n (M n) - inner ℝ l (M l)) +
    Complex.I * ↑(inner ℝ n (M l) + inner ℝ l (M n))

def size (Ψ : E3 → ℝ) (x : E3) :=
  ‖fderiv ℝ Ψ x‖ + ‖fderiv ℝ (fderiv ℝ Ψ) x‖

/-- A sequence of values on one chosen phase per orbit. -/
def Phases (t : ℕ → ℝ) : Prop := ∀ j, t j ∈ Icc 0 period

namespace Background

variable (b : Background)

/-- The jet measure is the sum of absolute Cartesian derivatives used in `CoreVariation`.
Only uniform comparison with the transverse jet measure is needed. -/
def jets (n : ℕ) (z : E3) :=
  jetNorm n (varU b.B b.K (fitOrigin b.K z) (fitAxis b.K z))
    (varV b.B (fitOrigin b.K z) (fitAxis b.K z))

def jetOrbit (n : ℕ) (z : E3) (t : ℝ) := b.jets n z (b.Φ t z)

def mass (z : E3) := Real.sqrt (energy (b.jetOrbit 16 z))

def active (z : E3) := 0 < b.mass z

/-- Pointwise form of the fitted error estimate through five derivatives. -/
def SmallFit (W : Set E3) : Prop :=
  ∃ V : Set E3, IsOpen V ∧ b.Γ ⊆ V ∧ V ⊆ W ∧ ∃ C : ℝ, 0 < C ∧
    ∀ z ∈ V, ∀ t ∈ Icc 0 period, ∀ j : ℕ, j ≤ 5 →
      ‖iteratedFDeriv ℝ j (b.K - fit b.K z) (b.Φ t z)‖ ≤ C * size b.Ψ (b.Φ t z) ^ 2

def atPhase (z : ℕ → E3) (t : ℕ → ℝ) (j : ℕ) := b.Φ (t j) (z j)

def sizes (x : ℕ → E3) : Scalar := fun j => ↑(size b.Ψ (x j))

def normalD (x : ℕ → E3) (f : E3 → ℝ) : Scalar :=
  fun j => ↑(fderiv ℝ f (x j) (normal b.B (x j)))

/-- Remaining local inputs to a trial at selected points. -/
structure Amplitudes where
  χ : ℕ → E3 → ℂ
  Ω : ℕ → Form
  S : ℕ → Form
  β : Scalar

def trial (x : ℕ → E3) (v : Amplitudes) : Trial :=
  ⟨x, normal b.B ∘ x, binormal b.B ∘ x, b.K, shear b.B, v.χ, v.Ω, v.S⟩

/-- Critical orbits selected, before proving a nonzero departure. All choices of action time are
allowed. -/
structure Critical (W : Set E3) (p : ℕ → E3) : Prop where
  mem : ∀ j, p j ∈ (W \ b.Γ)
  curved : ∀ j, fieldCurvature b.B (p j) ≠ 0
  speed : ∀ j, b.a (b.s (p j)) ≠ 0
  action : ∀ j, driftH b.B b.p (p j) = 0
  level : ∀ j, fderiv ℝ b.Ψ (p j) (binormal b.B (p j)) = 0
  strength : ∀ j, fderiv ℝ (invF b.B) (p j) (binormal b.B (p j)) = 0
  close : ∀ V : Set E3, IsOpen V → b.Γ ⊆ V → ∀ᶠ j in atTop, p j ∈ V
  small : (fun j => (‖fderiv ℝ b.Ψ (p j)‖ : ℂ)) =o[atTop] (b.sizes p)
  steep : b.sizes p =o[atTop] (b.normalD p (current b.B b.Φ))
  nonzero : ∀ᶠ j in atTop, b.normalD p (current b.B b.Φ) j ≠ 0
  slope : (fun j => (CoreZero.slope b.A b.a b.p b.s (p j) : ℂ)) =O[atTop]
    (b.normalD p (current b.B b.Φ))

def CriticalOrbits (W : Set E3) (z : ℕ → E3) : Prop :=
  ∀ t, Phases t → b.Critical W (b.atPhase z t)

/-- Three-degree selection at a point on the fitted orbit. -/
structure PointBounds (z : ℕ → E3) (t δ : ℕ → ℝ) (χ : ℕ → E3 → ℂ) (C : ℝ) : Prop where
  time : Phases t
  nonzero : ∀ j, χ j (b.atPhase z t j) ≠ 0
  mass : ∀ j, b.mass (z j) ≤ C * ‖χ j (b.atPhase z t j)‖
  top : ∀ j, |b.jets 16 (z j) (b.atPhase z t j)| ≤ C * ‖χ j (b.atPhase z t j)‖
  below : ∀ j, |b.jets 15 (z j) (b.atPhase z t j)| ≤ C * ‖χ j (b.atPhase z t j)‖ * δ j ^ 2
  lower : ∀ j, |b.jets 14 (z j) (b.atPhase z t j)| ≤ C * ‖χ j (b.atPhase z t j)‖ * δ j ^ 4

end Background

end

end QS.CoreZero
