module

public import QS.Statements.CircleRotation
public import QS.Statements.PrimitiveRanks
public import QS.Statements.ClosedFrenetCircle
public import QS.Statements.ResonantAzimuthal
public import QS.Statements.NonzeroPairingJoin
public import QS.Statements.FormalRotation
public import QS.Statements.BinormalTraceRotation
public import QS.Statements.BinormalKernelRotation
public import QS.Statements.ZeroHessianRotation
import QS.Proofs.CircleTubeOrbit
import QS.Proofs.CircleTubeResonant
import QS.Proofs.CircleTubeDense

/-! `CircleRotation` with each of its eight hypotheses as an explicit premise.

The inputs are `PrimitiveRanks`, `ClosedFrenetCircle`, `ResonantAzimuthal`,
`NonzeroPairingJoin`, `FormalRotation`, `BinormalTraceRotation`,
`BinormalKernelRotation` and `ZeroHessianRotation`.

Choose a cutoff below which the pairing is positive. If some open interval below it has zero
speed, the resonant branch applies (`tube_of_zero_interval`); otherwise nonzero speed is dense
near the core and the dense branch applies (`near_of_dense`, `tube_of_near`). -/

namespace QS

/-- The eight hypotheses suffice for `CircleRotation`. -/
public theorem circleRotation_of_inputs (ranks : PrimitiveRanks) (close : ClosedFrenetCircle)
    (res : ResonantAzimuthal) (join : NonzeroPairingJoin) (formal : FormalRotation)
    (trace : BinormalTraceRotation) (kernel : BinormalKernelRotation)
    (zeroH : ZeroHessianRotation) : CircleRotation := by
  intro U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ core o e r circle
  by_cases dense : DenseNonzeroSpeedNearCore I a
  · obtain ⟨n, sign, near⟩ := near_of_dense ranks formal trace kernel zeroH fill core circle dense
    obtain ⟨t₀, ht₀, h⟩ := tube_of_near (s := s) fill near
    exact ⟨n, sign, t₀, ht₀, h⟩
  · obtain ⟨tc, htc, pos⟩ := exists_pairing_pos fill core
    unfold DenseNonzeroSpeedNearCore at dense
    push Not at dense
    obtain ⟨D, hD, zero⟩ := dense tc htc
    obtain ⟨n, sign, t₀, ht₀, h⟩ := tube_of_zero_interval close res join fill core circle
      (fun τ hτ hlt => (pos τ hτ hlt).ne') hD zero
    exact ⟨n, sign, t₀, ht₀, h⟩

end QS
