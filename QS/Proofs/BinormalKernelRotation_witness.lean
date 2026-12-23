module

public import QS.Statements.BinormalKernelRotation_witness
import QS.Proofs.CoreExampleControlsGeo
import QS.Proofs.CoreRotationBasics

namespace QS

open FillingExample CoreExample

/-- The kernel check uses only the explicit Hessian on the unit circle. -/
public theorem BinormalKernelRotation_witness.radial_kernel {x : E3} (hx : x ∈ Γ) :
    primitiveRank radialPrimitive x = 1 ∧ primitiveHessian radialPrimitive x north = 0 := by
  obtain ⟨rank, hess⟩ := radial_hessian hx
  refine ⟨rank, ?_⟩
  rw [hess north, inner_eq3]
  simp [north, show x 2 = 0 from hx.2]

public theorem BinormalKernelRotation_witness.proof : BinormalKernelRotation_witness := by
  intro p₀
  exact ⟨isAxisCircle_Γ, matchesRotationToAllOrders_cross Γ north, hasRankOneFilling_radial p₀,
    fun _ hx => BinormalKernelRotation_witness.radial_kernel hx⟩

end QS
