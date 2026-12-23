module

public import QS.Statements.IsodynamicZeroPairingJoin_witness
import QS.Proofs.IsodynamicJoinInputs_witness
import QS.Proofs.CircularVacuumIsoJoin

namespace QS

public theorem IsodynamicZeroPairingJoin_witness.proof : IsodynamicZeroPairingJoin_witness := by
  obtain ⟨d, _, h, _⟩ := IsoJoin.circularVacuum_zero
  exact ⟨d, h, h.interval, h.valid.mem⟩

end QS
