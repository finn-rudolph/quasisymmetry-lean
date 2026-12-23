# Early transport at a dependent Taylor center

[Lean statement](../QS/Statements/EarlyPairConic.lean) ·
[Proof](../QS/Proofs/EarlyPairConic.lean) ·
[Proof guide](../PROOF.md)

When curvature is algebraic over the clock, any activity in the first
two degrees must be quadratic. The remaining relations constrain
curvature, tilt and torsion even at a turning point.

## Theorem

Use the [real Taylor data](ActiveClockField.md#real-taylor-data)
on any open neighborhood $J$ of a real center $s$. This includes the selection rule
through degree four with $B_{03}=0$, $g>0$ and either sign of $n\ne0$.
Write $z=l-s$, $D=d/dl$ and $\widehat f$ for the formal Taylor series at $s$ in
$\mathbb C((z))$. A pair is active at $s$ when $a_{jm}(s)^2+b_{jm}(s)^2>0$.
Assume the following at this one center.

* The Riccati residual and $Q_2,C_{32},Q_3,C_{42},C_{43},Q_4$ of
  [PressureRows](PressureRows.md#reconstruction-and-equations) have zero Taylor series.
* At least one of $(1,1)$ and $(2,2)$ is active.
* $\widehat k$ is algebraic over $\mathbb C(u)$ with $u=\exp(i(s+z)/g)$.

Then $(1,1)$ and $(3,3)$ are inactive at $s$, so both their phases vanish
there. The early activity must therefore be at $(2,2)$. Also

$$
 \widehat{p_d}=\widehat Y=0,\qquad
 p_d=Dk/k-n\sigma,\quad Y=\tau-I_2+n/k^2 .
$$

The conclusions concern the original data at $s$, including when
$Dk(s)=0$. No convergence is assumed. The quartics remain free under
the selection rule. [ConicCubicFrequency](ConicCubicFrequency.md) excludes $(3,1)$
once a type 1 conic is known on an interval.

## Witness

Use the [active quadratic](PressureP5Rigidity.md#active-quadratic), with
$gn=1/2$, $n>0$, $\mathrm{pp}=0$, $\mathrm{pp2}\ne0$, active quadratic
and both quartics of squared amplitude one. At any center,
$\widehat k^2=A+\sqrt{A^2-1}(u+u^{-1})/2$, so the dependence holds.
At $s=0$ the cosine coefficient of the quadratic vanishes but the sine coefficient
is nonzero.
