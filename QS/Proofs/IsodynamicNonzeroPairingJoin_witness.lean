module

public import QS.Statements.IsodynamicNonzeroPairingJoin_witness
import QS.Proofs.IsodynamicJoinInputs_witness
import QS.Proofs.JointBoozerFamily
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The derivative check follows FiniteOrderFrontier_witness, with nonzero
pairing. The two Boozer rows need not be diagonal in this example. -/

namespace QS

open Filter Topology JointBoozer

public theorem IsodynamicNonzeroPairingJoin_witness.proof :
    IsodynamicNonzeroPairingJoin_witness := by
  obtain ⟨d, X, h, tr, r, df, x, hx, y, hy, ne⟩ := IsoJoin.circularVacuum 1 (Or.inr rfl)
  have lab := h.valid.band.label
  have chart := tr.family.chart d.t₀ h.valid.mem
  refine ⟨d, X, h, h.interval, h.valid.mem, tr, ?_, ?_⟩
  · intro j hj u w
    rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, iteratedDeriv_zero,
      h.strength _ (chart_mem chart u), h.strength _ (chart_mem chart w)]
  have dr (u : ℝ × ℝ) :
      deriv (fun t => strengthSq d.B (X t u)) d.t₀ = r (X d.t₀ u) := by
    have hu := chart_mem chart u
    have nh := lab.isOpen.mem_nhds hu.1
    have du : DifferentiableAt ℝ (fun t : ℝ => (t, u)) d.t₀ :=
      differentiableAt_id.prodMk (differentiableAt_const u)
    have dX : DifferentiableAt ℝ (fun t => X t u) d.t₀ := by
      change DifferentiableAt ℝ (Function.uncurry X ∘ fun t => (t, u)) d.t₀
      exact ((family_contDiffAt lab.interval_open tr.family h.valid.mem u).differentiableAt
        (by simp)).comp d.t₀ du
    have ds := (lab.smooth.contDiffAt nh).differentiableAt (by simp)
    have dF : DifferentiableAt ℝ (strengthSq d.B) (X d.t₀ u) :=
      ((h.valid.band.equilibrium.field_smooth.contDiffAt nh).norm_sq ℝ).differentiableAt (by simp)
    have eq : (fun t => d.s (X t u)) =ᶠ[𝓝 d.t₀] id := by
      filter_upwards [lab.interval_open.mem_nhds h.valid.mem] with t ht
      exact (chart_mem (tr.family.chart t ht) u).2
    have one := (ds.hasFDerivAt.comp_hasDerivAt d.t₀ dX.hasDerivAt).deriv.symm.trans
      (eq.deriv_eq.trans (hasDerivAt_id d.t₀).deriv)
    refine (dF.hasFDerivAt.comp_hasDerivAt d.t₀ dX.hasDerivAt).deriv.trans ?_
    rw [df _ hu, smul_apply, one, smul_eq_mul, mul_one]
  unfold IsoJoin.S at hx hy
  rw [← chart.range_eq] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  intro jet
  have eq := jet 1 le_rfl u w
  rw [iteratedDeriv_one, iteratedDeriv_one, dr u, dr w] at eq
  exact ne eq

end QS
