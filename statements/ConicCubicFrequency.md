# Frequencies of the cubic pairs on a conic

[Lean statement](../QS/Statements/ConicCubicFrequency.lean) ·
[Proof](../QS/Proofs/ConicCubicFrequency.lean) ·
[Proof guide](../PROOF.md)

A frequency comparison in one equation rules out cubic modes whose
oscillations are incompatible with those of the conic.

## Theorem

Use the [smooth real arclength data](ParticularAlgebraicity.md#arclength-data)
on a nonempty connected open interval $J$. Assume a
[conic of type $a$](ThirdSpeedExclusion.md#conics-and-lower-waves),
with $a\in\{1,2,4/3\}$ and $n=a\omega$. Suppose the linear pair vanishes
on $J$ and the quadratic pair also vanishes there if $a\ne1$.
Assume only the single reconstructed equation $C_{43}=0$ of
[PressureRows](PressureRows.md#reconstruction-and-equations) on $J$, retaining both cubic
pairs and every earlier allowed pair. There is no selection rule or restriction
on shear.

Then the index-one cubic vanishes throughout $J$ if $a\ne2$, and the
index-three cubic vanishes throughout $J$ if $a=1$. Equivalently a cubic
pair of index $m$ can be active only if $am/2$ is an integer, where
$a=n/\omega$ and $\rho=1/a$. In type 2 both indices pass this test.

## Witnesses

The [active quadratic](PressureP5Rigidity.md#active-quadratic) on
the real line has type 1, an active quadratic and both quartics, and satisfies
$C_{43}=0$ as part of P5. The [cubic example](CubicFirstConic.md#witnesses)
gives type 2 data satisfying the equation with the index-one cubic active.
The [type $4/3$ example](CubicPairConic.md#witness) satisfies
the equation with the index-three cubic active.
