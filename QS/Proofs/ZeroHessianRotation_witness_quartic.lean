module

public import QS.Statements.ZeroHessianRotation_witness_quartic
import QS.Proofs.CoreRotationBasics
import QS.Proofs.FillingExampleResonant
import QS.Proofs.ZeroHessianMoments_witness
import Mathlib.Tactic.NormNum

namespace QS

open FillingExample

-- Use the quartic constructed in the `ZeroHessianMoments` witness at u = 0, v = 1.
public theorem ZeroHessianRotation_witness_quartic.proof :
    ZeroHessianRotation_witness_quartic := by
  intro p₀ ε hε
  obtain ⟨W, b, v, hb, hq, hv, fill, core, sig, _, image, _, data⟩ :=
    ZeroHessianMoments_witness.proof p₀ ε hε
  refine ⟨W, b, v, hb, hq, hv, fill, core, isAxisCircle_Γ,
    matchesRotationToAllOrders_cross Γ north, sig.rank, ?_⟩
  intro x hx
  let η : ℝ → E3 := fun t => !₂[Real.cos t, Real.sin t, 0]
  have hx' : x ∈ Set.range η := image.symm ▸ hx
  obtain ⟨l, rfl⟩ := hx'
  have h := data.quartic l 0 (Frenet.curvature η l)
  refine ⟨Frenet.curvature η l • Frenet.binormal η l, ?_⟩
  simp [η, (data.curvature_pos l).ne'] at h
  rw [mul_comm]
  exact (div_eq_iff (by norm_num : (24 : ℝ) ≠ 0)).mp h

end QS
