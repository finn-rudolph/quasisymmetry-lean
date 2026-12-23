module

public import QS.Defs.LeafAngles

/-! The winding convention for a circular magnetic axis. The preferred coordinates are
a meridian and a longitude oriented using the field on the axis. See `statements/Rigidity.md`. -/

@[expose] public section

namespace QS

/-- The planar loop `h` is continuous and avoids zero on `[0, 2π]`. It closes up, and
a continuous argument changes by `2πk` along it. -/
def HasWinding (h : ℝ → ℝ × ℝ) (k : ℤ) : Prop :=
  ContinuousOn h (Set.Icc 0 (2 * Real.pi)) ∧ h (2 * Real.pi) = h 0 ∧
    ∃ a : ℝ → ℝ, ContinuousOn a (Set.Icc 0 (2 * Real.pi)) ∧
      a (2 * Real.pi) - a 0 = (k : ℝ) * (2 * Real.pi) ∧
      ∀ u ∈ Set.Icc 0 (2 * Real.pi), ∃ ρ : ℝ, 0 < ρ ∧
        h u = (ρ * Real.cos (a u), ρ * Real.sin (a u))

/-- The images under `w` of the coordinate loops `X(u, 0)` and `X(0, u)` have windings
`m` and `n` about zero, respectively. -/
def HasWindingPair (w : E3 → ℝ × ℝ) (X : ℝ × ℝ → E3) (m n : ℤ) : Prop :=
  HasWinding (fun u => w (X (u, 0))) m ∧ HasWinding (fun u => w (X (0, u))) n

/-- For a circle with centre `o`, unit normal `f` and radius `r`, return cylindrical
radius minus `r` and signed height. This pair vanishes exactly on the circle. -/
noncomputable def coreProjection (o f : E3) (r : ℝ) (x : E3) : ℝ × ℝ :=
  let y := x - o
  (‖y - inner ℝ y f • f‖ - r, inner ℝ y f)

/-- Project `x - o` onto the ordered directions `d` and `f × d` to measure winding about
the line through `o` in direction `f`. -/
noncomputable def azimuthProjection (o f d x : E3) : ℝ × ℝ :=
  (inner ℝ (x - o) d, inner ℝ (x - o) (cross f d))

/-- Orient the circle by choosing `f = ±e` so that `f × d` points along `B` at `o + r • d`.
The two coordinate loops have winding pair `(-1, 0)` under `coreProjection` and `(0, 1)`
under `azimuthProjection`. Thus the first is a positive meridian and the second a longitude
with zero linking number with the circle. -/
def IsPreferredMarking (B : E3 → E3) (o e : E3) (r : ℝ) (X : ℝ × ℝ → E3) : Prop :=
  ∃ f d : E3, (f = e ∨ f = -e) ∧ ‖d‖ = 1 ∧ inner ℝ d f = 0 ∧
    0 < inner ℝ (B (o + r • d)) (cross f d) ∧
    HasWindingPair (coreProjection o f r) X (-1) 0 ∧
    HasWindingPair (azimuthProjection o f d) X 0 1

/-- A primitive representation exists in the preferred marking. In every primitive
representation the core winding pair for `e` is `(M, -N)` up to overall sign. In every
preferred one the helicity satisfies `M = ±1` and `N = 0`. -/
def HasPreferredHelicity (S : Set E3) (B : E3 → E3) (s : E3 → ℝ) (o e : E3) (r : ℝ) : Prop :=
  (∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ),
    IsPrimitiveRepresentation S B s X M N b ∧ IsPreferredMarking B o e r X) ∧
  ∀ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ), IsPrimitiveRepresentation S B s X M N b →
    (HasWindingPair (coreProjection o e r) X M (-N) ∨
      HasWindingPair (coreProjection o e r) X (-M) N) ∧
    (IsPreferredMarking B o e r X → (M = 1 ∨ M = -1) ∧ N = 0)

end QS
