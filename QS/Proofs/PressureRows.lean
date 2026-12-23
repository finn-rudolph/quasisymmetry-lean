module

public import QS.Statements.PressureRows
import QS.Proofs.RadialTransport
import QS.Proofs.DiskRowsPhysical
import QS.Proofs.DiskRowsIncrements

namespace QS

public theorem PressureRows.proof : PressureRows := by
  refine ⟨?_,fun _ _ h => DiskRows.increments h⟩
  intro U B p d hd hg
  obtain ⟨hf,_,h⟩ := RadialTransport.proof U B p d hd
  obtain ⟨c,hs⟩ := h hg
  exact ⟨c,hs,DiskRows.physical hd hg hf hs⟩

end QS
