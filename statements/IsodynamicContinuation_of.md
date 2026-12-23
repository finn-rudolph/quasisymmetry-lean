# Assembling continuation on the regular band

[Lean statement](../QS/Statements/IsodynamicContinuation_of.lean) ·
[Proof](../QS/Proofs/IsodynamicContinuation_of.lean) ·
[Example](../QS/Proofs/IsodynamicContinuation_of_witness.lean) ·
[Proof guide](../PROOF.md)

This implication isolates the local ingredients of continuation.
A possible endpoint of the interval of symmetry must fall into one of
the three cases listed last below.

Assume all seven results below.

* [joint Boozer atlas](JointBoozerAtlas.md)
* [family translation](FamilyTranslation.md)
* [rotation as translation](RotationIsTranslation.md)
* [symmetry from agreement](SymmetryOfMatch.md)
* [varying frontier](VaryingFrontier.md)
* [finite-order frontier](FiniteOrderFrontier.md)
* [flat frontier](FlatFrontier.md)

Then [isodynamic continuation](IsodynamicContinuation.md) holds.
On a regular band with quasisymmetry on every surface, symmetry of the
field and prescribed surfaces under a fixed rotation group on any band
interval implies the same symmetry on the entire band. A single joint
family is needed only near a putative frontier.

## Witness

The [proof of the witness](../QS/Proofs/IsodynamicContinuation_of_witness.lean)
supplies all seven premises together with the [resonant example](IsodynamicContinuation.md#witness)
at every constant pressure. It realizes the initial symmetry on a proper
interior interval with closed field lines.
