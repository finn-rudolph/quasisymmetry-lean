# Interval rigidity from P5 and three local tests

[Lean statement](../QS/Statements/PressureP5Rigidity.lean) ·
[Proof](../QS/Proofs/PressureP5Rigidity.lean) ·
[Example](../QS/Proofs/PressureP5Rigidity_witness.lean) ·
[Proof guide](../PROOF.md)

The equations through physical order four still allow moving curvature.
Three quantities from the next order suffice to rule it out. Only
subintervals with one of two specified conic geometries need to be tested.

## Interval data

Let $J\subseteq\mathbb R$ be a nonempty connected open interval of
arclengths $l$, possibly the entire line. Write $D=d/dl$. Take smooth
real curvature $k>0$, torsion $\tau$ and tilt $\sigma$ on $J$ in the
[conventions](PressureRows.md#theorem). Use one set of real
[profile coefficients](PressureRows.md#the-data-and-source-polynomials)
throughout $J$. Thus $g>0$, $n\ne0$, $q=u^2+v^2=2\psi$, and the jets are

$$
\begin{aligned}
 b_*&=1+u+\sum_{2\le i+j\le5} B_{ij}u^iv^j,\qquad B_{03}=0,\\
 I_*&=I_2 q+I_4 q^2+I_6 q^3,\qquad \omega_*=n+j_2 q+j_4 q^2,\\
 (p_{{\rm phys},\psi})_*&=\mathrm{pp}+\mathrm{pp2}\,q+\mathrm{pp4}\,q^2 .
\end{aligned}
$$

All three pressure coefficients may vanish.

For each $(j,m)$ in

$$
 (1,1),\ (2,2),\ (3,1),\ (3,3),\ (4,2),\ (4,4)
$$

take smooth real cosine and sine coefficients $(a_{jm},b_{jm})$
on $J$ satisfying $Da_{jm}=-mn b_{jm}$, $Db_{jm}=mn a_{jm}$.
In degree $j$ add the sum of
$r^j(a_{jm}\cos(m\theta)+b_{jm}\sin(m\theta))$ over the listed indices
to the [centered particular radial coefficient](PressureRows.md#the-data-and-source-polynomials), where
$(u,v)=r(\cos\theta,\sin\theta)$.

Impose the finite consequences of [radial transport](RadialTransport.md).
Either all six pairs vanish identically on $J$, with $j_2,j_4$ free,
or $j_2=j_4=0$ and $gn=p_*/h$ for a nonzero integer $p_*$ and a positive
integer $h$ in lowest terms, with each pair for which $h\nmid m$
identically zero. The first alternative includes a flat remainder.

## Theorem

Assume these interval data and impose P5 throughout $J$,

$$
\begin{aligned}
 2\tau+k^2D\sigma+n\big(k^{-2}+k^2(1+\sigma^2)\big)&=2I_2,\\
 Q_2=C_{32}=Q_3=C_{42}=C_{43}=Q_4&=0 .
\end{aligned}
$$

Use the [mean equations and full reconstruction](PressureRows.md#reconstruction-and-equations)
at every step, carrying all earlier displacements and their derivatives into
the later rows.

Assume also **Π**. On every nonempty connected open subinterval $S\subseteq J$,
including $J$ itself, for every
[conic with its allowed lower wave](ThirdSpeedExclusion.md#conics-and-lower-waves)
of type 1 or 2 there, and for every [fifth-row representation](ConicFifthSlots.md)
there, require
[the two numbers $H,L$](FullSpeedTest.md) to vanish in type 1 and
[the number $B$](HalfSpeedTest.md) to vanish in type 2.
This includes zero lower waves. There is no test on type $4/3$.

Then there are three real constants $k_*,\tau_*,\sigma_*$ such that
$(k,\tau,\sigma)=(k_*,\tau_*,\sigma_*)$ throughout $J$.
No closure or spatial realization is assumed.

## Witnesses

Both examples are on $\mathbb R$ and satisfy the smoothness, profile and
transport conditions, including the selection rule.

### Helix

The [particular helix](../QS/Proofs/QuarticExampleHelix.lean) with
$g=n=k=\tau=\mathrm{pp}=1$, $I_2=2$, $\sigma=0$ and $j_2j_4\ne0$
satisfies P6, hence P5 and Π. Its constant curvature precludes a
tested subinterval. The gauge here is $B_{03}=0$.

### Active quadratic

At P5 there are analytic data on the whole line with $n>0$,
$gn=1/2$, $\mathrm{pp}=0$, $\mathrm{pp2}\ne0$, moving curvature
algebraic over the clock at every center and an active quadratic
pair everywhere. Both quartic pairs can simultaneously have
squared amplitude one throughout.

In the [quadratic example](../QS/Proofs/PressureP5Rigidity_witness.lean),
$K=k^2=A+\sqrt{A^2-1}\cos(2nl)$ with $A>1$,
$\sigma=Dk/(nk)$, $\tau=I_2-n/K$ and
$(a_{22},b_{22})=n(1-2AI_2^2)(K\sigma,K-A)/4$.
The squared amplitude is positive and $2n=1/g$.
Add $a_{4m}+i b_{4m}=e^{imnl}$ for $m=2,4$.
These additions first enter at P6. The test concerns the local
equations, with no assertion of spatial closure.

This is a type 1 conic with its allowed lower wave on the entire line.
It admits a fifth-row representation by [ConicFifthSlots](ConicFifthSlots.md) and
fails Π by [FullSpeedTest](FullSpeedTest.md). Its curvature varies, so dropping Π
would invalidate the conclusion.
