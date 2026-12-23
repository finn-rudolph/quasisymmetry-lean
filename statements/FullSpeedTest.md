# The full-speed tests

[Lean statement](../QS/Statements/FullSpeedTest.lean) ·
[Proof](../QS/Proofs/FullSpeedTest.lean) ·
[Proof guide](../PROOF.md)

On a full-speed conic the fifth-order coefficients cannot pass both
tests $H=0$ and $L=0$, even with a free quadratic wave.

## Theorem

Take the [smooth real arclength data](PressureP5Rigidity.md#interval-data)
on any nonempty connected open interval $J$, including $B_{03}=0$ and the
selection rule through degree four. Assume
[P5](ParticularAlgebraicity.md#arclength-data) and
[a conic of type 1 with its allowed lower wave](ThirdSpeedExclusion.md#conics-and-lower-waves).
Thus $n=\omega$ and only the quadratic may be active through degree three.
Allow both phases of this wave, including the zero pair, and all permitted quartics.

For every [representation of the fifth rows](ConicFifthSlots.md) on $J$,
at least one of the following real numbers is nonzero, in the $K,b$ convention,

$$
\begin{aligned}
 H &= Q_5[-2],\\
 L &= Q_5[0]-2\omega C_{52}[0]+\tfrac43 A\omega C_{52}[1]
       -4A\omega C_{53}[0,1]+\tfrac83(3A^2+1)\omega C_{52}[2].
\end{aligned}
$$

## Witnesses

The [active quadratic](PressureP5Rigidity.md#active-quadratic) on the real line has
$\omega=n>0$ and both quartic amplitudes equal to one. Its lower wave has
$U=0$, $V=n(1-2AI_2^2)/4\ne0$ since $b=K\sigma$.
The particular full-speed example of [ParticularConics](ParticularConics.md#witnesses)
can be taken with $B_{03}=0$, $g=1/|n|$, zero quartics and $U=V=0$.
In both cases the rows admit the [expansions](ConicFifthSlots.md).
