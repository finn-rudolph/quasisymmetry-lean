module

public import QS.Defs.FillingExamples
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! A force-free example with lengths doubled and field strength quadrupled.
See `statements/DefiniteCircle.md`. -/

@[expose] public section

namespace QS.DefiniteExample

open FillingExample (q north)

noncomputable section

def s (x : E3) : ℝ :=
  (q x - 4) ^ 2 + (24 - 4 * q x) * x 2 ^ 2

/-- The component around the radius-two core. -/
def U : Set E3 := {x | q x < 5 ∧ s x < 1 / 4}

def Γ : Set E3 := {x | q x = 4 ∧ x 2 = 0}

/-- Pairing with the unit angular velocity rotation. -/
def pairing (h : ℝ) : ℝ := Real.sqrt (64 - 96 * h)

/-- Changing ε from −1 to +1 reverses the poloidal components. -/
def field (ε : ℝ) (x : E3) : E3 :=
  let K := cross north x
  (q x)⁻¹ • (cross K (gradient (ε • s) x) + pairing (s x) • K)

end

end QS.DefiniteExample
