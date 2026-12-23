module

public import QS.Defs.Marking
public import QS.Defs.Rotation

/-! The hypotheses of `Rigidity` and its conclusion for constant-strength surfaces.
See `statements/Rigidity.md` for the equations in ordinary mathematical notation. -/

@[expose] public section

namespace QS

open scoped ContDiff

/-- The norm of `B` is constant on `S`. -/
def HasConstantStrength (S : Set E3) (B : E3 → E3) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ‖B x‖ = ‖B y‖

/-- A smooth field `B` and pressure `p` on an open set `U`, with `div B = 0` and
`(curl B) × B = ∇p`. The filling hypothesis imposes nonvanishing separately. -/
structure IsMagnetohydrostatic (U : Set E3) (B : E3 → E3) (p : E3 → ℝ) : Prop where
  isOpen : IsOpen U
  field_smooth : ContDiffOn ℝ ∞ B U
  pressure_smooth : ContDiffOn ℝ ∞ p U
  solenoidal : ∀ x ∈ U, divergence B x = 0
  balance : ∀ x ∈ U, cross (curl B x) (B x) = gradient p x

/-- Off the axis `Γ`, the label `s` is smooth, positive and bounded above, with nonzero
gradient perpendicular to `B`. Each attained level is compact and connected. The axis and
all levels up to and including that level form a compact neighbourhood of `Γ`.
Arbitrarily small labels occur, and all sufficiently small levels lie in any given open
neighbourhood of `Γ`. The values of `s` on the axis play no role. -/
structure IsFluxLabel (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ s (U \ Γ)
  pos : ∀ x ∈ U \ Γ, 0 < s x
  bounded : ∃ c : ℝ, ∀ x ∈ U \ Γ, s x ≤ c
  regular : ∀ x ∈ U \ Γ, gradient s x ≠ 0
  tangent : ∀ x ∈ U \ Γ, inner ℝ (B x) (gradient s x) = 0
  compact : ∀ t ∈ s '' (U \ Γ), IsCompact (leaf (U \ Γ) s t)
  connected : ∀ t ∈ s '' (U \ Γ), IsConnected (leaf (U \ Γ) s t)
  enclosed : ∀ t ∈ s '' (U \ Γ), IsCompact (inside U Γ s t) ∧ Γ ⊆ interior (inside U Γ s t)
  small : ∀ ε : ℝ, 0 < ε → ∃ x ∈ U \ Γ, s x < ε
  shrinking : ∀ W : Set E3, IsOpen W → Γ ⊆ W →
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ U \ Γ, s x < ε → x ∈ W

/-- In some Boozer angles `(θ, φ)` on `S` the strength is `b(Mθ - Nφ)`, where the integers
`M, N` are coprime and `b` is smooth and `2π`-periodic. A constant `b` is allowed. -/
def IsQuasisymmetricOn (S : Set E3) (B : E3 → E3) (s : E3 → ℝ) : Prop :=
  ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (b : ℝ → ℝ), IsJointChart S B s X ∧
    Nat.Coprime M.natAbs N.natAbs ∧ ContDiff ℝ ∞ b ∧ Function.Periodic b (2 * Real.pi) ∧
    ∀ u : ℝ × ℝ, ‖B (X u)‖ = b ((M : ℝ) * u.1 - (N : ℝ) * u.2)

/-- A smooth scalar-pressure equilibrium with nowhere-zero magnetic field on an open
solid torus. The flux surfaces surround the closed field line `Γ` and shrink to it.
Each surface admits its own Boozer angles, coprime pair and strength profile. No
compatibility of these choices across surfaces or pressure law in `s` is assumed. -/
structure IsQuasisymmetricFilling (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) : Prop where
  solid : IsOpenSolidTorus U
  equilibrium : IsMagnetohydrostatic U B p
  nonzero : ∀ x ∈ U, B x ≠ 0
  axis : IsMagneticAxis U Γ B
  label : IsFluxLabel U Γ B s
  quasisymmetric : ∀ t ∈ s '' (U \ Γ), IsQuasisymmetricOn (leaf (U \ Γ) s t) B s

/-- Some Boozer angles on `S` have the preferred winding pairs and express the strength
as a `2π`-periodic function of the first angle alone. This includes constant strength. -/
def HasPreferredPhase (S : Set E3) (B : E3 → E3) (s : E3 → ℝ) (o e : E3) (r : ℝ) : Prop :=
  ∃ (X : ℝ × ℝ → E3) (b : ℝ → ℝ), IsJointChart S B s X ∧ IsPreferredMarking B o e r X ∧
    Function.Periodic b (2 * Real.pi) ∧ ∀ u : ℝ × ℝ, ‖B (X u)‖ = b u.1

end QS
