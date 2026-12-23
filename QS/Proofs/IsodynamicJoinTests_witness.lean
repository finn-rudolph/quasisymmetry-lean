module

public import QS.Statements.IsodynamicJoinTests_witness
import QS.Proofs.IsodynamicJoinInputs_witness
import QS.Proofs.IsodynamicJoinFixedModes_witness
import QS.Proofs.ZeroJoinMeridian
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace QS

open Filter Topology

private theorem strength_identity (g r b m : ℝ) (hg : g ≠ 0) (hr : r ≠ 0)
    (he : g ^ 2 = b * r ^ 2 - m ^ 2) :
    (g / r) ^ 2 * (1 + (m / (g / r)) * (m / (g / r) / r ^ 2)) = b := by
  field_simp
  linarith

/-- On the rotational vacuum, the actual and reference fields coincide
on the entire open band. See `field_reconstruction` for `ZeroPairingJoin`. -/
private theorem reference_eq {d : IsoJoin} (h : d.Vacuum 1) :
    Set.EqOn (d.star (fun _ => 1)) d.B d.V ∧
    Set.EqOn (d.Λ (fun _ => 1)) (strengthSq d.B) d.V ∧
    ∀ x ∈ d.V, fderiv ℝ d.s x (d.X x) = 1 := by
  let f : Meridian := ⟨d.o, d.e, d.mean, fun _ => 1⟩
  have ha := h.adapted
  have reg : f.Regular d.V :=
    ⟨ha.isOpen, h.valid.unit, ha.stable, orbitMean_rotatePoint h.valid.unit d.o d.Ψ,
      ha.smooth, ha.profile, ha.axis, ha.submersion⟩
  have hK : d.R = d.K := h.rotation.symm
  have act := h.valid.action
  have eq (x : E3) (hx : x ∈ d.V) : d.mean =ᶠ[𝓝 x] d.Ψ :=
    h.mean_eq.eventuallyEq_of_mem (ha.isOpen.mem_nhds hx)
  have grad (x : E3) (hx : x ∈ d.V) : gradient d.mean x = cross (d.B x) (d.R x) := by
    rw [(eq x hx).gradient_eq, act.primitive.gradient_eq x hx, hK]
  have pair (x : E3) (hx : x ∈ d.V) : inner ℝ (d.B x) (d.R x) = 1 := by
    rw [hK, ← angularPairing, act.pairing x hx, h.pairing]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have heq := reg.star_reconstruction hx
    change d.ρ x ^ 2 • d.star (fun _ => 1) x =
      cross (d.R x) (gradient d.mean x) + (1 : ℝ) • d.R x at heq
    rw [grad x hx, cross_cross_eq, real_inner_self_eq_norm_sq,
      real_inner_comm (d.B x) (d.R x), pair x hx, sub_add_cancel] at heq
    exact (smul_right_injective E3 (pow_ne_zero 2 (reg.rho_pos hx).ne')) heq
  · intro x hx
    refine strength_identity ‖gradient d.mean x‖ (d.ρ x) (strengthSq d.B x) 1
      (norm_ne_zero_iff.mpr (ha.submersion x hx)) (reg.rho_pos hx).ne' ?_
    rw [grad x hx, norm_cross_sq_eq, pair x hx]
    rfl
  · intro x hx
    rw [← h.primitive, ← (eq x hx).fderiv_eq]
    exact reg.X_flux hx

public theorem IsodynamicJoinTests_witness.proof : IsodynamicJoinTests_witness := by
  obtain ⟨d, X, h, tr, r, df, x, hx, y, hy, ne⟩ := IsoJoin.circularVacuum 1 (Or.inr rfl)
  obtain ⟨star, strength, normal⟩ := reference_eq h
  have nh := h.valid.band.label.isOpen
  refine ⟨d, d.V, X d.t₀, h, h.center, h.adapted, tr.family.chart d.t₀ h.valid.mem,
    tr.orbit d.t₀ h.valid.mem, ?_, one_pos, ?_, ?_⟩
  · intro z hz i
    have mem := nh.mem_nhds hz.1
    exact ⟨((h.mean_eq.eventuallyEq_of_mem mem).iteratedFDeriv ℝ i).eq_of_nhds.symm,
      ((star.eventuallyEq_of_mem mem).iteratedFDeriv ℝ i).eq_of_nhds.symm⟩
  · intro i hi
    rw [Nat.lt_one_iff.mp hi]
    exact ⟨1, fun z hz => (strength hz.1).trans (h.strength z hz)⟩
  · rintro ⟨a, ha⟩
    have value (z : E3) (hz : z ∈ d.S) : r z = a := by
      have hh := ha z hz
      change fderiv ℝ (d.Λ (fun _ => 1)) z (d.X z) = a at hh
      rwa [(strength.eventuallyEq_of_mem (nh.mem_nhds hz.1)).fderiv_eq, df z hz,
        smul_apply, normal z hz.1, smul_eq_mul, mul_one] at hh
    exact ne ((value x hx).trans (value y hy).symm)

end QS
