module

public import QS.Proofs.CoreZeroChooser
public import QS.Proofs.CoreZeroBounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Normalize the pressure rows separately on each orbit, after choosing the observation phase.
This scaling is constant in space. -/

@[expose] public section

namespace QS.CoreZero

open Filter Topology Set Asymptotics
open scoped ContDiff

noncomputable section

theorem AmplitudeAt.scale {a χ : E3 → ℂ} {Ω S : Form} {x : E3}
    (h : AmplitudeAt a χ Ω S x) (c : ℂ) :
    AmplitudeAt a (fun y => c * χ y) Ω (fun y => c • S y) x := by
  refine ⟨h.shear, h.smooth.const_smul c, h.principal, h.remainder.const_smul c, ?_⟩
  filter_upwards [h.eq, (h.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y he hd
  intro v
  rw [fderiv_const_mul (hd.differentiableAt (by simp))]
  simp only [smul_apply, smul_eq_mul]
  linear_combination c * he v

/-- Principal form, its regular angular coefficient β(K), and a remainder depending on the fixed
fit. -/
structure Coeff where
  Ω : Form
  A : E3 → ℂ
  S : E3 → Form

namespace Background

variable (b : Background)

def factor (z p : ℕ → E3) (j : ℕ) := (b.amplitude (z j) (p j))⁻¹

def normalized (w : Coeff) (z p : ℕ → E3) : Amplitudes where
  χ j x := b.factor z p j * b.amplitude (z j) x
  Ω _ := w.Ω
  S j x := b.factor z p j • w.S (z j) x
  β := w.A ∘ p

/-- Jet scales in units of the observed amplitude. -/
def relJet (z p : ℕ → E3) (n : ℕ) : Scalar :=
  fun j => b.factor z p j * ↑(b.jets n (z j) (p j))

variable {b} {z p : ℕ → E3} {W : Set E3} {δ t : ℕ → ℝ} {C D : ℝ}

theorem PointBounds.law (h : b.PointBounds z t δ (b.amplitude ∘ z) D)
    (hw : b.Ready W) (hc : b.Critical W (b.atPhase z t)) {w : Coeff}
    (eq : ∀ j, AmplitudeAt (shear b.B) (b.amplitude (z j)) w.Ω (w.S (z j)) (b.atPhase z t j)) :
    (b.trial (b.atPhase z t) (b.normalized w z (b.atPhase z t))).Law :=
  ⟨fun j => (eq j).scale _, fun j => inv_mul_cancel₀ (h.nonzero j), hc.generator hw⟩

theorem Gain.small (h : b.Gain z δ C) (ht : Phases t) (v : Amplitudes) :
    (b.trial (b.atPhase z t) v).a =O[atTop] b.sizes (b.atPhase z t) := by
  refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
  rw [norm_sizes]
  exact (h.compare j _ (ht j)).2

theorem Gain.delta (h : b.Gain z δ C) (ht : Phases t) (v : Amplitudes) :
    (fun j => (δ j : ℂ)) =O[atTop] (b.trial (b.atPhase z t) v).a := by
  refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (h.nz j).le]
  exact (h.compare j _ (ht j)).1

theorem relJet_bound {n : ℕ} {u : Scalar}
    (hn : ∀ j, b.amplitude (z j) (p j) ≠ 0)
    (h : ∀ j, |b.jets n (z j) (p j)| ≤ D * ‖b.amplitude (z j) (p j)‖ * ‖u j‖) :
    b.relJet z p n =O[atTop] u := by
  refine IsBigO.of_bound D (Eventually.of_forall fun j => ?_)
  rw [relJet, factor, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (hn j))]
  rw [← mul_assoc, mul_comm ‖_‖ D]
  exact h j

theorem PointBounds.relative (h : b.PointBounds z t δ (b.amplitude ∘ z) D)
    (hg : b.Gain z δ C) (v : Amplitudes) :
    let a := (b.trial (b.atPhase z t) v).a
    b.relJet z (b.atPhase z t) 16 =O[atTop] (1 : Scalar) ∧
    b.relJet z (b.atPhase z t) 15 =O[atTop] (a * a) ∧
    b.relJet z (b.atPhase z t) 14 =O[atTop] (a * a * (a * a)) := by
  have dd := Scale.mul (hg.delta h.time v) (hg.delta h.time v)
  refine ⟨relJet_bound (D := D) h.nonzero ?_,
    (relJet_bound (D := D) h.nonzero ?_).trans dd,
    (relJet_bound (D := D) h.nonzero ?_).trans (Scale.mul dd dd)⟩
  · intro j
    rw [Pi.one_apply, norm_one, mul_one]
    exact h.top j
  · intro j
    rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg.nz j).le, ← sq]
    exact h.below j
  · intro j
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg.nz j).le]
    rw [show δ j * δ j * (δ j * δ j) = δ j ^ 4 by ring]
    exact h.lower j

end Background

end

end QS.CoreZero
