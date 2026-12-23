module

public import QS.Statements.ZeroHessianRotation_witness
import QS.Proofs.CoreRotationBasics
import QS.Proofs.FillingExampleResonant
import QS.Proofs.ZeroHessianCircle_witness

namespace QS

open FillingExample

public theorem ZeroHessianRotation_witness.proof : ZeroHessianRotation_witness := by
  intro b p₀ c hb
  obtain ⟨fill, core, sig⟩ := ZeroHessianCircle_witness.proof b p₀ c hb
  exact ⟨fill, core, isAxisCircle_Γ, matchesRotationToAllOrders_cross Γ north, sig.rank⟩

end QS
