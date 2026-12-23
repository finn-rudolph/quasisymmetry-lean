module

public import QS.Proofs.CoreZeroOrbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! The spatial projection, jet bounds and choice of phase. We use the full jets
of U,V, the unnormalized measure on one period, and physical units. -/

@[expose] public section

namespace QS.CoreZero

open Set CoreVariation Filter Asymptotics

noncomputable section

def along (u : E3) (f : E3 → ℂ) (x : E3) := fderiv ℝ f x u
def dzeta (n l : E3) (f : E3 → ℂ) (x : E3) :=
  (along n f x - Complex.I * along l f x) / 2

/-- Π₁₆ with widths 6,7. The inner derivatives treat n,l as constant. Only the later exterior
derivative moves them. The normalizing multiplier on ζ¹⁶ is 16! i⁸ = 16!. -/
def positivePart (n l : E3) (v : E3 → ℂ) (x : E3) : ℂ :=
  (dzeta n l)^[7] ((along l)^[8] (along n v)) x / (Nat.factorial 16 : ℂ)

namespace Background

variable (b : Background)

/-- This is v = V · N with the moving normal in the input function. -/
def projected (z : E3) (x : E3) : ℂ :=
  ↑(inner ℝ (varV b.B (fitOrigin b.K z) (fitAxis b.K z) x) (normal b.B x))

def amplitude (z : E3) (x : E3) : ℂ :=
  positivePart (normal b.B x) (binormal b.B x) (b.projected z) x

def osc (z : E3) (t : ℝ) := b.amplitude z (b.Φ t z)

/-- Squared gains for the two lower levels and dominance of the
positive harmonic in degree 16. -/
structure Gain (z : ℕ → E3) (δ : ℕ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  nz : ∀ j, 0 < δ j
  active : ∀ j, b.active (z j)
  cont : ∀ j n, n ≤ 16 → ContinuousOn (b.jetOrbit n (z j)) (Icc 0 period)
  smooth : ∀ j, ContinuousOn (b.osc (z j)) (Icc 0 period)
  one : ∀ j, energy (b.jetOrbit 15 (z j)) ≤ C * energy (b.jetOrbit 16 (z j)) * (δ j ^ 2) ^ 2
  two : ∀ j, energy (b.jetOrbit 14 (z j)) ≤ C * energy (b.jetOrbit 16 (z j)) * (δ j ^ 4) ^ 2
  dominant : ∀ j, energy (b.jetOrbit 16 (z j)) ≤ C * energy (fun t => ‖b.osc (z j) t‖)
  compare : ∀ j, ∀ v ∈ Icc 0 period,
    δ j ≤ C * ‖shear b.B (b.Φ v (z j))‖ ∧ ‖shear b.B (b.Φ v (z j))‖ ≤ C * size b.Ψ (b.Φ v (z j))
  rigid : ∀ j, ∀ v ∈ Icc 0 period, ∀ n : ℕ, n ≤ 13 →
    ‖iteratedFDeriv ℝ n (b.K - fit b.K (z j)) (b.Φ v (z j))‖ ≤ C * δ j ^ 4 * b.mass (z j)

variable {b} {z : ℕ → E3} {δ t : ℕ → ℝ} {C : ℝ}

theorem Gain.pick (h : b.Gain z δ C) :
    ∃ t D, 0 < D ∧ b.PointBounds z t δ (b.amplitude ∘ z) D := by
  let D := Real.sqrt ((period + 1 + C + C) * C)
  have hc := h.pos
  have hp := period_pos
  have hd : 0 < D := by unfold D; positivity
  have ex (j : ℕ) : ∃ t ∈ Icc 0 period, b.osc (z j) t ≠ 0 ∧
      b.mass (z j) ≤ D * ‖b.osc (z j) t‖ ∧ |b.jetOrbit 16 (z j) t| ≤ D * ‖b.osc (z j) t‖ ∧
      |b.jetOrbit 15 (z j) t| ≤ D * ‖b.osc (z j) t‖ * δ j ^ 2 ∧
      |b.jetOrbit 14 (z j) t| ≤ D * ‖b.osc (z j) t‖ * δ j ^ 4 := by
    have hδ := h.nz j
    refine pick_point (h.active j) hd hδ (h.cont j _ le_rfl) (h.cont j _ (by decide))
      (h.cont j _ (by decide)) (h.smooth j) ?_
    have hE := (Real.sqrt_pos.mp (h.active j)).le
    have hD := mul_le_mul_of_nonneg_left (h.dominant j) (show 0 ≤ period + 1 + C + C by positivity)
    unfold mass D
    rw [Real.sq_sqrt hE, Real.sq_sqrt (by positivity)]
    linarith only [hD, (div_le_iff₀ (by positivity)).mpr (h.one j),
      (div_le_iff₀ (by positivity)).mpr (h.two j)]
  choose t ht ne mg top below lower using ex
  exact ⟨t, D, hd, ht, ne, mg, top, below, lower⟩

theorem Gain.shear_nonzero (h : b.Gain z δ C) (ht : Phases t) (v : Amplitudes) :
    ∀ᶠ j in atTop, (b.trial (b.atPhase z t) v).a j ≠ 0 := by
  refine Eventually.of_forall fun j => ?_
  have e := (h.compare j _ (ht j)).1
  change shear b.B (b.Φ (t j) (z j)) ≠ 0
  intro h0
  rw [h0, norm_zero, mul_zero] at e
  exact (h.nz j).not_ge e

end Background

end

end QS.CoreZero
