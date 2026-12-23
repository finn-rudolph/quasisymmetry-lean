# Two possible frequencies for a first cubic

[Lean statement](../QS/Statements/CubicPairConic.lean) ·
[Proof](../QS/Proofs/CubicPairConic.lean) ·
[Proof guide](../PROOF.md)

On an analytic subinterval, algebraicity of the lower state restricts
the first active cubic to one of two waves. The
[type $4/3$ exclusion](ThirdSpeedExclusion.md) then rules out one of them.

## Theorem

Take the [smooth real data with selection](PressureP5Rigidity.md#interval-data)
on a nonempty connected open interval $J$. Suppose $J$ has the properties
of the [analytic subinterval](ParticularAlgebraicity.md#theorem).
Thus $k,\tau,\sigma$ are real analytic, $Dk$ is nowhere zero, and
$G_c=p_d^2+Y^2$ is either everywhere positive or identically zero.
At each $s\in J$ require the complex germs of

$$
 k,\sigma,p_d,Y,Dp_d,DY,D^2p_d,D^2Y,\qquad
 p_d=Dk/k-n\sigma,\quad Y=\tau-I_2+n/k^2
$$

to be algebraic over the field $\mathbb C(k)$ of the curvature germ there.

Assume [P5](ParticularAlgebraicity.md#arclength-data) throughout $J$.
Both phases at $(1,1)$ and $(2,2)$ vanish throughout, and at least one
cubic pair has positive squared amplitude somewhere on $J$.

The original data on $J$ have one of the following
[conic types and lower waves](ThirdSpeedExclusion.md#conics-and-lower-waves).

* Type $4/3$, with $(3,3)$ active and $(3,1)$ absent.
* Type $2$, with $(3,1)$ active and $(3,3)$ absent.

The alternatives exclude simultaneous activity. They give no further restriction
on quartic pairs.

## Witness

Use [the type 2 example](CubicFirstConic.md#witnesses) on its indicated
interval between turns. The P5 solution has $n=2\omega=1/g$ and
$G_c=(A^2-1)\omega^2>0$.
All eight functions in the [lower state](ParticularAlgebraicity.md#arclength-data)
are algebraic over $\mathbb C(k)$ since $(Dk)^2=\omega^2(2A-k^2-k^{-2})$
and $D^2k=\omega^2(k^{-3}-k)$.

On the type $4/3$ conic of [ThirdSpeedExclusion](ThirdSpeedExclusion.md#witnesses), change
the wave to $U=0$, $V=4\omega^3/243$ and set $B_{04}=-3864195/2611456$.
Restrict between turns. The same algebraicity argument applies and
$G_c=(A^2-1)(n-\omega)^2>0$. This gives all the hypotheses through P4,
even with $C_{43}=0$, and realizes the type $4/3$ wave.
The constant even coefficient of $C_{42}$ is nonzero, so these data
do not satisfy P5.
