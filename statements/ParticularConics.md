# Two necessary moving geometries at P5

[Lean statement](../QS/Statements/ParticularConics.lean) ·
[Proof](../QS/Proofs/ParticularConics.lean) ·
[Proof guide](../PROOF.md)

For moving curvature with no transported modes through degree three,
P5 allows just two frequencies. The conic description extends through
turning points, with the same constants on both sides.

## Theorem

Take any smooth [arclength data](ParticularAlgebraicity.md)
on a connected open interval $U$. Suppose $k$ is nonconstant on $U$,
degrees one through three are particular and the six equations and
Riccati of [P5](PressureRows.md#reconstruction-and-equations) hold
throughout $U$.

There are real constants $A>1$, $l_0$, $\omega_*\ne0$ and
$a\in\{1,2\}$ with $n=a\omega_*$ such that for **every** $l\in U$

$$
 \begin{aligned}
 K(l)&=A+\sqrt{A^2-1}\cos(2\omega_*(l-l_0)),\\
 \sigma(l)&=L(l)/\omega_*,\\
 \tau(l)&=I_2+(1-a)A\omega_*-\omega_*/K(l).
 \end{aligned}
$$

Here $K=k^2$, $L=Dk/k$ and the square root is positive. The phase
origin $l_0$ can lie outside $U$. The signed frequency $\omega_*$
is in the same arclength units as $n$. It is the frequency parameter
of the conic. In [the disk equations](PressureRows.md) the letter $\omega$ denotes a function of flux.

The same constants work across all turns. There is no hypothesis
on $G_c$. The first geometry has $G_c=0$ and the second has
$G_c=(A^2-1)\omega_*^2>0$. The assertion is necessary for moving
data. It gives no sufficiency for arbitrary profile coefficients
or spatial closure.

## Witnesses

Both geometries occur in the particular P5 equations on the whole
line with $l_0=0$, so the interval includes a turn.

* For $a=1$ one can take $n<0$, $\mathrm{pp}=0$ and
  $\mathrm{pp2}\ne0$.
* For $a=2$ take $n>0$ and $G_c>0$ everywhere, as in
  the [half-speed example](ParticularPlaces.md#witnesses).
