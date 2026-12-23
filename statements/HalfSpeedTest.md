# The half-speed test

[Lean statement](../QS/Statements/HalfSpeedTest.lean) ·
[Proof](../QS/Proofs/HalfSpeedTest.lean) ·
[Proof guide](../PROOF.md)

On a half-speed conic the single fifth-order test $B=0$ is impossible,
even with a free index-one cubic wave.

## Theorem

Take the [smooth real arclength data](PressureP5Rigidity.md#interval-data)
on any nonempty connected open interval $J$, including $B_{03}=0$ and the
selection rule through degree four. Assume
[P5](ParticularAlgebraicity.md#arclength-data) and
[a conic of type 2 with its allowed lower wave](ThirdSpeedExclusion.md#conics-and-lower-waves).
Thus $n=2\omega$ and only the index-one cubic may be active through degree three.
Allow both phases of this wave, including the zero pair, and all permitted quartics.

For every [representation of the fifth rows](ConicFifthSlots.md) on $J$,
in the $K,b$ convention,

$$
 B=C_{52}[2]-(5A^2+1)C_{52}[4]\ne0.
$$

## Witnesses

Use the [cubic example](CubicFirstConic.md#witnesses) with
$gn=1$, $B_{03}=0$, $U=0$ and $V=b_C>0$.
One may also take $z_{4m}=\exp(imnl)$ for $m=2,4$, since these quartics
preserve the selection rule and first enter at P6. The particular half-speed
example of [ParticularConics](ParticularConics.md#witnesses) gives the zero lower wave with
$B_{03}=0$ and zero quartics. Both examples admit the
[expansions](ConicFifthSlots.md).
