module

public import QS.Statements.RadialTransport_witness
import QS.Proofs.RadialTransportWitnessDisk
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialCalc
import QS.Proofs.DiskRadialStep
import QS.Proofs.DiskRadialSplit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Witnesses of `RadialTransport`. Apply a flux translation to the centered physical disk.
The second harmonic below solves the isolated transport law. -/

namespace QS.RadialTransportWitness

open BoozerDisk DiskRadial Real
open scoped ContDiff

/-- Starting in gauge, the shifts θ ↦ θ + q and l ↦ l + ψ give cubic coefficient
one and central mean minus one. Neither the pressure nor the speed changes. -/
private theorem translate {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}
    (hd : IsBoozerDisk U B p d) (hg : d.InGauge) :
    let e := shiftDisk d 1 id d.δ
    IsBoozerDisk U B p e ∧ e.c03 = 1 ∧ mean e.β 0 = -1 := by
  refine ⟨shift_isBoozerDisk hd hd.flux_pos le_rfl rfl contDiffOn_id
    (fun _ _ => differentiableAt_id), ?_, ?_⟩
  · rw [shift_c03 hd, hg.1, zero_add]
  · have h0 : ψ (0 : ℝ × ℝ × ℝ).2 < d.δ := by rw [Prod.snd_zero, ψ_origin]; exact hd.flux_pos
    have hu : unshift 1 id 0 ∈ d.domain := by rw [mem_domain, ψ_unshift]; exact h0
    rw [shift_mean hd le_rfl h0, hg.2 _ hu, Prod.snd_zero, ψ_origin, hd.angular_zero,
      hd.longitudinal_unit, slope_of_hasDerivAt le_rfl (hasDerivAt_id (0 : ℝ))]
    norm_num

private noncomputable def harmonic (y : ℝ × ℝ × ℝ) : ℝ :=
  (y.2.1 ^ 2 - y.2.2 ^ 2) * cos y.1 - 2 * y.2.1 * y.2.2 * sin y.1

/-- The phase is l + 2θ, including the polynomial extension through the center. -/
private theorem harmonic_turn (l t : ℝ) (z : ℝ × ℝ) :
    harmonic (l, turn t z) = harmonic (l + 2 * t, z) := by
  simp only [harmonic, turn, cos_add, sin_add, cos_two_mul', sin_two_mul]
  ring

private theorem harmonic_smooth : ContDiff ℝ ∞ harmonic := by unfold harmonic; fun_prop

/-- Differentiating the phase relation gives R = 2 D on this harmonic. -/
private theorem harmonic_along (l : ℝ) (z : ℝ × ℝ) :
    along (fun _ => -1 / 2) harmonic (l, z) = 0 := by
  have rot := hasDerivAt_rot (l := l) (σ := 0) (z := z)
    (harmonic_smooth.differentiable (by simp) _)
  rw [turn_zero] at rot
  simp_rw [harmonic_turn] at rot
  have line := hasDerivAt_l (l := l + 2 * 0) (w := z)
    (harmonic_smooth.differentiable (by simp) _)
  have phase := line.comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add l)
  have h := rot.unique phase
  simp only [mul_zero, add_zero, mul_one] at h
  unfold along
  rw [h]
  ring

/-- A quarter turn negates the harmonic while preserving its average. -/
private theorem harmonic_mean (l : ℝ) (z : ℝ × ℝ) : mean harmonic (l, z) = 0 := by
  have hflip (t : ℝ) : harmonic (l, turn t (turn (π / 2) z)) = -harmonic (l, turn t z) := by
    rw [turn_turn, add_comm t, ← turn_turn, harmonic_turn l (π / 2), mul_div_cancel₀ _ two_ne_zero]
    simp only [harmonic, cos_add_pi, sin_add_pi]
    ring
  have h := mean_turn harmonic l (π / 2) z
  simp only [mean, hflip, intervalIntegral.integral_neg, neg_div] at h
  unfold mean
  linarith

private theorem harmonic_transported : IsTransported 1 1 (fun _ => -1 / 2) harmonic := by
  have per (z : ℝ × ℝ) (_ : ψ z < 1) :
      Function.Periodic (fun l => harmonic (l, z)) (2 * π * 1) := by
    intro l
    simp [harmonic, cos_add_two_pi, sin_add_two_pi]
  have tr (y : ℝ × ℝ × ℝ) (_ : ψ y.2 < 1) :
      along (fun _ => -1 / 2) harmonic y = 0 := harmonic_along y.1 y.2
  have hc (y : ℝ × ℝ × ℝ) (_ : ψ y.2 < 1) : mean harmonic y = 0 := harmonic_mean y.1 y.2
  exact ⟨harmonic_smooth.contDiffOn, per, tr, hc, longitudinal_of_transport
    (fun _ _ => by norm_num) harmonic_smooth.contDiffOn per tr hc⟩

private theorem harmonic_jet : radialJet harmonic 2 0 0 = 1 := by
  norm_num [radialJet, harmonic, Nat.factorial]

end QS.RadialTransportWitness

open QS.RadialTransportWitness

public theorem QS.RadialTransport_witness.proof : QS.RadialTransport_witness := by
  obtain ⟨U, B, p, d, hd, hn, hp, hg⟩ := gauged_disk
  obtain ⟨he, hc, hm⟩ := translate hd hg
  exact ⟨⟨U, B, p, _, he, hn, hp, by rw [hc]; norm_num, by rw [hm]; norm_num⟩,
    ⟨U, B, p, d, hd, hn, hp, hg⟩, harmonic_transported, harmonic_jet⟩
