# Centering and transport on the flux disk

[Lean statement](../QS/Statements/RadialTransport.lean) ·
[Proof](../QS/Proofs/RadialTransport.lean) ·
[Example](../QS/Proofs/RadialTransport_witness.lean) ·
[Proof guide](../PROOF.md)

Two changes of angle origins fix a cubic strength coefficient and the
mean of the radial coefficient. The difference between the remaining
coefficient and a particular solution satisfies a homogeneous transport
equation. Its Fourier modes obey a common selection rule.

## Force and gauges

Take any [normalized Boozer disk](DefiniteBoozerDisk.md#normalized-boozer-disk).
Write $T_t$ for the positive plane rotation through $t$ and use

$$
 \langle f\rangle(l,z)=\frac1{2\pi}\int_0^{2\pi} f(l,T_t z)\,dt .
$$

The following identities hold everywhere, with right derivatives in
$\psi$ at the center. A subscript $\psi$ denotes this profile derivative.

$$
 \begin{aligned}
 (D+\omega R)\beta&=G_\psi+\omega I_\psi+p_{{\rm phys},\psi} S,\\
 G_\psi+\omega I_\psi&=-p_{{\rm phys},\psi}\langle S\rangle,\\
 (G+\omega I)_\psi&=-p_{{\rm phys},\psi}\langle S\rangle+\omega_\psi I.
\end{aligned}
$$

The mean $\langle\beta\rangle$ is a single smooth function of $\psi$.

Let $c_{03}$ denote the ordinary coefficient of $v^3$ in the expansion
of $b$ at zero. One can impose $c_{03}=0$ and $\langle\beta\rangle=0$
together, possibly shrinking $\delta$. Specifically there is a second
normalized disk for the same equilibrium, with the same $g$ and the
same profiles, obtained by

$$
 \widetilde\theta=\theta+cq,\qquad \widetilde l=l+V(\psi),
 \qquad c=-c_{03},\qquad V(0)=0 ,
$$

with $V$ smooth. At $(\widetilde l,T_{cq}z)$ the new position and
strength are the old ones at $(l,z)$ and the new radial coefficient
is $\beta-2cI-GV_\psi$. The two gauges above hold in the new disk.

## The centered difference

For **every** disk already in these two gauges set

$$
 P(l,z)=\frac1{2\pi}\int_0^{2\pi}t\,(S-\langle S\rangle)(l,T_t z)\,dt,
 \qquad \beta_{\rm part}=\frac{p_{{\rm phys},\psi}}{\omega}P,\qquad
 H=\beta-\beta_{\rm part}.
$$

Then $\beta_{\rm part}$ is smooth and independent of $l$. It has zero
angular mean and satisfies
$\omega R\beta_{\rm part}=p_{{\rm phys},\psi}(S-\langle S\rangle)$.
In particular $H=\beta$
wherever the pressure slope is zero. The smooth $2\pi g$-periodic $H$
satisfies

$$
 (D+\omega R)H=0,\qquad \langle H\rangle=0,\qquad
 \int_0^{2\pi g}H(l,z)\,dl=0 .
$$

For $j\ge0$ write $H_j(l,\theta)$ for the ordinary coefficient of $r^j$
in $H(l,r\cos\theta,r\sin\theta)$ at $r=0$. There is one family of real
smooth $2\pi g$-periodic pairs for all degrees with

$$
 \begin{gathered}
 H_j(l,\theta)=\sum_{m=1}^j
    \big(a_{jm}(l)\cos(m\theta)+b_{jm}(l)\sin(m\theta)\big),\\
 (Da_{jm},Db_{jm})=mn(-b_{jm},a_{jm}).
\end{gathered}
$$

Take pairs zero outside $1\le m\le j$ with $j-m$ even. Each pair
vanishes identically or has constant strictly positive squared length.
Thus any present pair is active at every real center.

Either all the $H_j$ and all the pairs vanish, or some $H_j$ is nonzero
and there are coprime integers $p_*\ne0,\ h>0$ with $w=p_*/h$ on
$[0,\delta_0)$ for some $0<\delta_0\le\delta$. In that case only
multiples of $h$ occur as $m$. The first alternative permits a nonzero
flat function. No restriction on the sign of $w$ or the pressure
slope enters the result.

## Witnesses

There is a normalized disk with negative $n$, $p_{{\rm phys},\psi}(0)\ne0$,
$c_{03}\ne0$ and nonzero mean of $\beta$ at the center.
Use the [negative-sign example](DefiniteBoozerDisk.md#witnesses) with flux translations.
There is also such a disk in the two gauges (with the last two
quantities now zero). For the homogeneous equation alone take
$g=1,\ \omega=-1/2$ and
$H=(u^2-v^2)\cos l-2uv\sin l$ on $\psi<1$.
This periodic centered solution has a nonzero degree-two jet at
denominator two. This example concerns transport alone. It makes no claim that a
physical disk realizes the mode.
