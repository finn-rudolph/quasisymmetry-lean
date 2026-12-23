module

public import QS.Defs.IsodynamicReference
import QS.Proofs.JointBoozerChange
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! The central orbit from the joint chart of the joining leaf, at any pairing.

In the joint chart `Y` of `S` every partial is the frame field with the chart's constant
Boozer values (`JointBoozer.chart_fderiv`), and the row matrix is invertible
(`chart_det_ne_zero`). The decomposition of the action makes `K` the frame field with the
values `(A t₀, a t₀)` on `S`. Solving the rows gives a real `k` with `DY(u) k = K (Y u)`. The
action orbit and the line `v ↦ Y (u + v k)` solve the same ODE in the compact leaf, on which
the frame field is Lipschitz, so they agree. Period `2π` of the action and `fibers` of the chart
make `k` integral. Neither zero pairing nor `no_common_zero` is used. -/

public section

namespace QS.IsoZeroJoin

open Real

variable {d : IsoJoin}

/-- **The central orbit.** The joining chart translates along an integral line under the
action, with sign `1`. -/
theorem central_orbit (ok : d.Valid) : d.Orbit := by
  have core := ok.toCore
  have hF := JointBoozer.frameHyp_of_band core.band
  obtain ⟨Y, hY⟩ := ok.leaves.chart
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hY.coefficients
  have hdet := JointBoozer.chart_det_ne_zero hF hY h1 h2
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℝ × ℝ,
      bθ * k.1 + bφ * k.2 = d.A d.t₀ ∧ cθ * k.1 + cφ * k.2 = d.a d.t₀ :=
    ⟨((d.A d.t₀ * cφ - bφ * d.a d.t₀) / (bθ * cφ - bφ * cθ),
      (bθ * d.a d.t₀ - cθ * d.A d.t₀) / (bθ * cφ - bφ * cθ)),
      by rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring,
      by rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring⟩
  have hS : IsCompact d.S := core.band.label.compact _ core.mem
  have hSV : d.S ⊆ d.V := fun x hx => hx.1
  have hmemY : ∀ u, Y u ∈ d.S := JointBoozer.chart_mem hY
  -- `K` is the frame field with the central values on the leaf
  have hKS : ∀ x ∈ d.S, d.K x = JointBoozer.frameField d.B d.s (d.A d.t₀) (d.a d.t₀) x := by
    intro x hx
    have hdec := core.action.decomposition x hx.1
    rw [hx.2] at hdec
    have hB : ‖d.B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.nonzero x hx.1))
    unfold JointBoozer.frameField
    rw [← hdec, strengthSq, smul_smul, inv_mul_cancel₀ hB, one_smul]
  have hdY : ∀ u, fderiv ℝ Y u k = d.K (Y u) := fun u => by
    rw [JointBoozer.chart_fderiv hF hY h1 h2, hk1, hk2, hKS _ (hmemY u)]
  -- the action orbit is the straight line in the chart
  have hYd := JointBoozer.chart_differentiable hY
  obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn hSV (d.A d.t₀) (d.a d.t₀)).exists_lipschitzOnWith_of_compact hS
  have horb : ∀ u v, d.Φ v (Y u) = Y (u + v • k) := by
    intro u
    have hx : Y u ∈ d.S := hmemY u
    have hmem : ∀ v, d.Φ v (Y u) ∈ d.S := fun v =>
      ⟨core.action.action.image_eq v ▸ Set.mem_image_of_mem (d.Φ v) hx.1,
        (core.action.label_invariant _ hx.1 v).trans hx.2⟩
    have hd1 : ∀ v, HasDerivAt (fun w => d.Φ w (Y u))
        (JointBoozer.frameField d.B d.s (d.A d.t₀) (d.a d.t₀) (d.Φ v (Y u))) v := fun v => by
      rw [← hKS _ (hmem v)]
      exact core.action.action.velocity _ hx.1 v
    have hd2 : ∀ v, HasDerivAt (fun w : ℝ => Y (u + w • k))
        (JointBoozer.frameField d.B d.s (d.A d.t₀) (d.a d.t₀) (Y (u + v • k))) v := fun v => by
      have hl : HasDerivAt (fun w : ℝ => u + w • k) k v := by
        simpa using ((hasDerivAt_id v).smul_const k).const_add u
      have := (hYd (u + v • k)).hasFDerivAt.comp_hasDerivAt v hl
      rw [hdY, hKS _ (hmemY _)] at this
      exact this
    have := ODE_solution_unique_univ
      (v := fun _ => JointBoozer.frameField d.B d.s (d.A d.t₀) (d.a d.t₀))
      (s := fun _ => d.S) (K := L) (t₀ := 0) (fun _ => hL) (fun v => ⟨hd1 v, hmem v⟩)
      (fun v => ⟨hd2 v, hmemY _⟩) (by simp [core.action.action.zero _ hx.1])
    exact fun v => congrFun this v
  -- integrality of the line
  have hper : Y ((0 : ℝ × ℝ) + (2 * π) • k) = Y 0 := by
    rw [← horb]
    exact (core.action.action.free _ (hmemY 0).1 _).2 JointBoozer.sameAngle_two_pi
  obtain ⟨hθ, hφ⟩ := (hY.fibers _ _).1 hper
  obtain ⟨N, hN⟩ := JointBoozer.int_of_sameAngle (a := k.1) (d := 0) (by simpa using hθ)
  obtain ⟨M, hM⟩ := JointBoozer.int_of_sameAngle (a := k.2) (d := 0) (by simpa using hφ)
  refine ⟨Y, M, N, hY, fun u => ?_⟩
  have hk' : (1 : ℝ) • ((N : ℝ), (M : ℝ)) = k := by
    ext <;> simp [hN, hM]
  rw [hk']
  exact ⟨(hdY u).symm, horb u⟩

end QS.IsoZeroJoin
