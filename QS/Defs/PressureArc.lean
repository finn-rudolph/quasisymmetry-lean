module

public import QS.Defs.PressureRows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Local arclength conditions for the particular pressure equations.
See `statements/ParticularAlgebraicity.md`. -/

@[expose] public section

namespace QS

noncomputable section

namespace PressureData

/-- Vanishing of all tested homogeneous additions through degree r on J. -/
def ParticularThrough (d : PressureData) (J : Set ℝ) (r : ℕ) : Prop :=
  ∀ j m : ℕ, j ≤ r → TransportPairs.slot j m → d.modes.AbsentOn J j m

/-- Curvature varies somewhere on the arc, which may include turns. -/
def MovesOn (d : PressureData) (J : Set ℝ) : Prop :=
  ∃ s ∈ J, ∃ t ∈ J, d.k s ≠ d.k t

def ConstantOn (d : PressureData) (J : Set ℝ) : Prop :=
  ∃ k τ σ : ℝ, ∀ l ∈ J, d.k l = k ∧ d.τ l = τ ∧ d.σ l = σ

/-- One choice of conic parameters on the whole interval. The signed frequency
of the geometry is ω, with n = aω in normalized arclength. -/
def HasConicOn (d : PressureData) (J : Set ℝ) (a A ω l₀ : ℝ) : Prop :=
  (a = 1 ∨ a = 2) ∧ 1 < A ∧ ω ≠ 0 ∧ d.profiles.n = a * ω ∧
    ∀ l ∈ J,
      d.kSq l = A + Real.sqrt (A ^ 2 - 1) * Real.cos (2 * ω * (l - l₀)) ∧
      d.σ l = (deriv d.k l / d.k l) / ω ∧
      d.τ l = d.profiles.I₂ + (1 - a) * A * ω - ω / d.kSq l

end PressureData

end

end QS
