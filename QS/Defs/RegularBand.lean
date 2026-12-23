module

public import QS.Defs.Filling
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Regular intervals, joint chart families and changes of marking.
See `statements/JointBoozerAtlas.md`. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- The regular equilibrium and label, without a core. Torus charts are specified separately. -/
structure IsRegularBand (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ) : Prop where
  equilibrium : IsEquilibrium V B p
  label : IsRegularLabel V B p s I

/-- Each full level has at least one normalized joint chart. -/
def HasJointCharts (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ X : ℝ × ℝ → E3, IsJointChart (leaf V s t) B s X

/-- The per-leaf hypothesis of an angular filling, on any regular band. -/
def HasAngularLeaves (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
    IsPrimitiveRepresentation (leaf V s t) B s X M N b

/-- A nonempty open subinterval of the given label interval, possibly all of it. -/
def IsBandInterval (I D : Set ℝ) : Prop :=
  D ⊆ I ∧ IsOpen D ∧ Set.OrdConnected D ∧ D.Nonempty

/-- A smooth family on an open label interval with the period lattice fixed in the angles. -/
structure IsJointFamily (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (D : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry X) (D ×ˢ Set.univ)
  chart : ∀ t ∈ D, IsJointChart (leaf V s t) B s (X t)

/-- Change of basis on the lifted angles, followed by a translation. -/
noncomputable def changeAngles (L : Matrix (Fin 2) (Fin 2) ℤ) (d u : ℝ × ℝ) : ℝ × ℝ :=
  ((L 0 0 : ℝ) * u.1 + (L 0 1 : ℝ) * u.2 + d.1,
   (L 1 0 : ℝ) * u.1 + (L 1 1 : ℝ) * u.2 + d.2)

/-- Local existence and the integral affine transition laws for arbitrary joint charts. -/
structure HasJointAtlas (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ) : Prop where
  local_family : ∀ t ∈ I, ∃ D : Set ℝ, IsBandInterval I D ∧ t ∈ D ∧
    ∃ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D X
  leaf_change : ∀ t ∈ I, ∀ X Y : ℝ × ℝ → E3,
    IsJointChart (leaf V s t) B s X → IsJointChart (leaf V s t) B s Y →
      ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit L.det ∧
        ∃ d : ℝ × ℝ, ∀ u : ℝ × ℝ, Y u = X (changeAngles L d u)
  family_change : ∀ D : Set ℝ, IsBandInterval I D → ∀ X Y : ℝ → ℝ × ℝ → E3,
    IsJointFamily V B s D X → IsJointFamily V B s D Y →
      ∃ L : Matrix (Fin 2) (Fin 2) ℤ, IsUnit L.det ∧
        ∀ t ∈ D, ∃ W : Set ℝ, IsBandInterval D W ∧ t ∈ W ∧
          ∃ d : ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ d W ∧
            ∀ r ∈ W, ∀ u : ℝ × ℝ, Y r u = X r (changeAngles L (d r) u)

/-- A single primitive pair in this family. The waveform can depend on the leaf. -/
def HasFamilyPhase (B : E3 → E3) (D : Set ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) : Prop :=
  ∀ t ∈ D, ∃ b : ℝ → ℝ, HasPrimitivePhase B (X t) M N b

/-- In every transported marking there is a primitive phase common to the interval.
Every primitive representation in that family uses this pair up to simultaneous sign. -/
def HasFixedPhaseLine (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ D : Set ℝ, IsBandInterval I D → ∀ X : ℝ → ℝ × ℝ → E3, IsJointFamily V B s D X →
    ∃ M N : ℤ, HasFamilyPhase B D X M N ∧
      ∀ t ∈ D, ∀ (m n : ℤ) (b : ℝ → ℝ), HasPrimitivePhase B (X t) m n b →
        (m = M ∧ n = N) ∨ (m = -M ∧ n = -N)

end QS
