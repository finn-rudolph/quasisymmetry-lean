module

public import QS.Proofs.CoreZeroOrbit
public import QS.Statements.MagneticTimeAnalytic
import Mathlib.Tactic.Choose

/-! The no-shell reduction from critical arcs to a sequence on which the fitted variations have
strictly positive mass. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Asymptotics
open scoped ContDiff

variable (b : Background)

/-- One transversal joining a family of critical action orbits.
The parameter on the transversal is the regular label. -/
structure Arc (W : Set E3) (t : ℝ) (D : Set ℝ) (c : ℝ → E3) : Prop where
  band : IsBandInterval (b.I ∩ Iio t) D
  regular : ContDiffOn ℝ 1 c D
  range : ∀ v ∈ D, c v ∈ W \ b.Γ
  section_eq : ∀ v ∈ D, b.s (c v) = v
  speed : ∀ v ∈ D, b.a v ≠ 0
  critical : ∀ v ∈ D, CoreVariation.driftH b.B b.p (c v) = 0

/-- Sequence of critical arcs. Asymptotics stay valid for every choice of
point and phase, so the active orbit can be picked before the phase. -/
structure Arcs (W : Set E3) (t : ℝ) (D : ℕ → Set ℝ) (c : ℕ → ℝ → E3) : Prop where
  each : ∀ j, b.Arc W t (D j) (c j)
  uniform : ∀ v : ℕ → ℝ, (∀ j, v j ∈ D j) → b.CriticalOrbits W (fun j => c j (v j))

/-- On the selected transversal all inactive orbits share a single
unit rotation, provided the entire transversal is inactive. -/
def Fixed (D : Set ℝ) (c : ℝ → E3) (o e : E3) : Prop :=
  ‖e‖ = 1 ∧ ∀ v ∈ D, ∀ u : ℝ,
    let x := b.Φ u (c v)
    b.K x = rotationField o e x ∧
    fderiv ℝ b.K x = fderiv ℝ (rotationField o e) x

variable {b} {W : Set E3} {t : ℝ} {D : Set ℝ} {c : ℝ → E3}

/-- Interval propagation along B is needed only from an open piece
of the transversal where the same fit gives K and DK. -/
def Propagates (b : Background) (W : Set E3) (t : ℝ) : Prop :=
  ∀ D c, b.Arc W t D c → ∀ o e, b.Fixed D c o e →
    MatchesRotationOn (b.U \ b.Γ) b.s D b.K o e

def InactiveRigid (b : Background) (W : Set E3) (t : ℝ) : Prop :=
  ∀ D c, b.Arc W t D c → (∀ v ∈ D, ¬ b.active (c v)) → ∃ o e, b.Fixed D c o e

theorem Arc.exists_active (h : b.Arc W t D c) (hs : b.NoShell t)
    (rigid : b.InactiveRigid W t) (propagate : b.Propagates W t) :
    ∃ v ∈ D, b.active (c v) := by
  by_contra! hn
  obtain ⟨o, e, he⟩ := rigid D c h hn
  exact hs.none ⟨D, h.band, o, e, he.1, propagate D c h o e he⟩

theorem Critical.comp {p : ℕ → E3} (h : b.Critical W p)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    b.Critical W (p ∘ k) :=
  ⟨fun j => h.mem (k j), fun j => h.curved (k j), fun j => h.speed (k j),
    fun j => h.action (k j), fun j => h.level (k j), fun j => h.strength (k j),
    fun V hV inc => hk.eventually (h.close V hV inc), h.small.comp_tendsto hk,
    h.steep.comp_tendsto hk, hk.eventually h.nonzero, h.slope.comp_tendsto hk⟩

/-- Discarding a finite initial segment does not restrict phase choices. -/
theorem CriticalOrbits.tail {z : ℕ → E3} (h : b.CriticalOrbits W z) (n : ℕ) :
    b.CriticalOrbits W (fun j => z (j + n)) := by
  intro t ht
  have hv : Phases (fun i => t (i - n)) := fun i => ht _
  have lim : Tendsto (fun j : ℕ => j + n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  have hi := (h _ hv).comp _ lim
  change b.Critical W (fun j => b.Φ (t j) (z (j + n)))
  simpa only [Function.comp_def, atPhase, Nat.add_sub_cancel] using hi

end QS.CoreZero.Background
