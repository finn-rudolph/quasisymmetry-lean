# Finite-order continuation from a common direction and two joining theorems

[Lean statement](../QS/Statements/FiniteOrderFrontier_of.lean) ·
[Proof](../QS/Proofs/FiniteOrderFrontier_of.lean) ·
[Example](../QS/Proofs/FiniteOrderFrontier_of_witness.lean) ·
[Proof guide](../PROOF.md)

A [common translation direction](FiniteOrderCommonLine.md) reduces
finite-order continuation to two local theorems according to the
value of the pairing on the joining surface.

Assume [FiniteOrderCommonLine](FiniteOrderCommonLine.md),
[IsodynamicZeroPairingJoin](IsodynamicZeroPairingJoin.md) and
[IsodynamicNonzeroPairingJoin](IsodynamicNonzeroPairingJoin.md). Then
[FiniteOrderFrontier](FiniteOrderFrontier.md) holds. In the
[frontier setting](VaryingFrontier.md#common-setting),
if the squared strength is constant on the joining leaf and some finite
label derivative in the given family varies there, the given generator
agrees with the same rotation on an open interval about the join.
The initial agreement may be on either side.

## Witness

The example supplies all three premises. The [vacuum collar](FiniteOrderCommonLine.md#witness)
realizes the frontier hypotheses with agreement below zero and
variation already at order one.
