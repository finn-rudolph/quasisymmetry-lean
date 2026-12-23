module

public import QS.Defs.PressureGerms
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Real Taylor equations with active transport. See `statements/ActiveClockField.md`. -/

@[expose] public section

namespace QS

noncomputable section

/-- At a center s, neither phase alone detects all nonzero pairs. -/
def TransportPairs.ActiveAt (c : TransportPairs) (s : ℝ) (j m : ℕ) : Prop :=
  0 < c.a j m s ^ 2 + c.b j m s ^ 2

/-- r is the last tested degree, so level six uses r = 4. -/
def PressureData.ActiveThroughAt (d : PressureData) (s : ℝ) (r : ℕ) : Prop :=
  ∃ j m : ℕ, j ≤ r ∧ TransportPairs.slot j m ∧ d.modes.ActiveAt s j m

namespace Pressure

/-- Taylor identities at s for level r + 2 (2 ≤ r ≤ 4). The rows include every
earlier displacement from the pressure reconstruction. Index 1 is the solved pivot. -/
def TaylorRowsThrough (d : PressureData) (s : ℝ) (r : ℕ) : Prop :=
  taylorAt (fun l => 2 * d.τ l + d.kSq l * deriv d.σ l +
    d.profiles.n * ((d.kSq l)⁻¹ + d.kSq l * (1 + d.σ l ^ 2)) - 2 * d.profiles.I₂) s = 0 ∧
  ∀ m : ℕ, 2 ≤ m → m ≤ r + 1 →
    taylorAt (Q d m) s = 0 ∧ ∀ i : ℕ, 2 ≤ i → i < m → taylorAt (C d m i) s = 0

/-- The full Taylor series of the a-th arclength derivative, including a = 0. -/
def derivativeSeries (f : ℝ → ℝ) (s : ℝ) (a : ℕ) : LaurentSeries ℂ :=
  taylorAt (iteratedDeriv a f) s

end Pressure

namespace PressureData

open Pressure

/-- The arclength clock exp(i l/g) expanded at l = s, including the initial phase.
The complex Taylor coefficients agree definitionally with the `TaylorField` clock. -/
def clockAt (d : PressureData) (s : ℝ) : LaurentSeries ℂ :=
  (PowerSeries.mk fun j => iteratedDeriv j
    (fun l : ℝ => Complex.exp (Complex.I * (d.profiles.g⁻¹ : ℝ) * l)) s /
      (j.factorial : ℂ) : PowerSeries ℂ)

/-- ℂ(u) inside the formal Laurent field. -/
def clockField (d : PressureData) (s : ℝ) : IntermediateField ℂ (LaurentSeries ℂ) :=
  IntermediateField.adjoin ℂ {d.clockAt s}

/-- ℂ(k, Dk, …, Dᵇk) at s. -/
def curvatureJetField (d : PressureData) (s : ℝ) (b : ℕ) :
    IntermediateField ℂ (LaurentSeries ℂ) :=
  IntermediateField.adjoin ℂ (derivativeSeries d.k s '' Set.Iic b)

/-- F_k and F_k(u) use all derivative orders of k. -/
def curvatureField (d : PressureData) (s : ℝ) : IntermediateField ℂ (LaurentSeries ℂ) :=
  IntermediateField.adjoin ℂ (Set.range (derivativeSeries d.k s))

def curvatureClockField (d : PressureData) (s : ℝ) : IntermediateField ℂ (LaurentSeries ℂ) :=
  IntermediateField.adjoin ℂ (insert (d.clockAt s) (Set.range (derivativeSeries d.k s)))

/-- One ordinary extension of ℂ(u) for all derivatives of the state and tested pairs. -/
def FiniteClockStateAt (d : PressureData) (s : ℝ) (r : ℕ) : Prop :=
  let E := IntermediateField.adjoin (d.clockField s)
    {taylorAt d.k s, taylorAt d.σ s, taylorAt d.τ s}
  FiniteDimensional (d.clockField s) E ∧
    ∀ a : ℕ, derivativeSeries d.k s a ∈ E ∧ derivativeSeries d.σ s a ∈ E ∧
      derivativeSeries d.τ s a ∈ E ∧ derivativeSeries d.x s a ∈ E ∧
      derivativeSeries d.pD s a ∈ E ∧ derivativeSeries d.Yc s a ∈ E ∧
      ∀ j m : ℕ, j ≤ r → TransportPairs.slot j m →
        derivativeSeries (d.modes.a j m) s a ∈ E ∧ derivativeSeries (d.modes.b j m) s a ∈ E

end PressureData

end

end QS
