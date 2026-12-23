# Continuation at a flat isodynamic surface

[Lean statement](../QS/Statements/FlatFrontier.lean) ·
[Proof](../QS/Proofs/FlatFrontier.lean) ·
[Example](../QS/Proofs/FlatFrontier_witness.lean) ·
[Proof guide](../PROOF.md)

Strength can be constant in the angles to every transverse order.
The proof of continuation covers this case without assuming analyticity
across the flux surfaces.

Use the [common frontier setting](VaryingFrontier.md#common-setting).
Suppose the strength jet through $n$ is a flux jet for **every** $n\ge0$.
In other words, each $f_j$ is constant in $u$, including $f_0$.
Then continuation holds. The constants for positive orders need not vanish.
There is no isolation or accumulation hypothesis on the isodynamic levels.
The entire side where the match is given may be isodynamic.

## Witness

There are such data with $t_0=0$, $|B|=1$ on the whole band and
$B\cdot Z$ nowhere zero there. Take a unit-strength
[rotational isodynamic collar](../QS/Proofs/UnitShell.lean)
near a regular torus, with the flux shifted to vanish there. Restrict
to a small interval where the pairing stays nonzero. The two
[one-forms](JointBoozerAtlas.md#setting) give joint angles in which
the rotation acts by a primitive translation. The profile on each surface can be taken
constant. All positive-order derivatives of the squared strength vanish.
