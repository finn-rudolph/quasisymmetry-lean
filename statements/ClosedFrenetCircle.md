# Closure of a curve with constant Frenet data

[Lean statement](../QS/Statements/ClosedFrenetCircle.lean) ·
[Proof](../QS/Proofs/ClosedFrenetCircle.lean) ·
[Proof guide](../PROOF.md)

Constant curvature and torsion give a local description of a curve.
Periodicity forces the torsion to vanish and fixes the image as a circle.
The last assertion determines the rotation generator on that circle.

## Theorem

Let $\gamma:\mathbb R\to\mathbb R^3$ be a $C^3$ curve of period $P>0$,
parametrized by arclength $s$. Thus $\gamma(s+P)=\gamma(s)$ and
$|\gamma'(s)|=1$ for every $s$. We allow multiple traversals.
Use the standard right-handed cross product. Set

$$
 T=\gamma',\qquad k=|T'|,\qquad N=T'/k,\qquad L=T\times N,
 \qquad \tau_f=N'\cdot L,
$$

where we assume $k>0$ throughout. In particular the sign convention is
$N'=-kT+\tau_f L$.

Suppose $k\equiv\kappa$ and $\tau_f\equiv\tau$ for constants $\kappa>0$
and $\tau\in\mathbb R$. Then $\tau=0$. There are a point $o$ and a unit
vector $e$ such that

$$
 \gamma(s)+N(s)/\kappa=o,\qquad L(s)=e\quad\text{for all }s,
 \qquad \gamma(\mathbb R)=\mathcal C(o,e,1/\kappa),
$$

where $\mathcal C(o,e,r)=\{x:(x-o)\cdot e=0,\ |x-o|=r\}$.
If $\gamma$ is injective on $[0,P)$, then $P=2\pi/\kappa$ and the
restriction to this interval maps bijectively onto the circle.

## Corollary for a circular orbit

Take any circle $\Gamma=\mathcal C(o,e,r)$ with $|e|=1$ and $r>0$.
Let $K$ be a vector field on $\Gamma$. Suppose a regular $C^1$ orbit
$\eta:\mathbb R\to\Gamma$ covers $\Gamma$, has period $2\pi$,
is injective on $[0,2\pi)$ and satisfies

$$
 \eta'(v)=K(\eta(v)),\qquad |\eta'(v)|=c
$$

for all $v$ and a single constant $c$. Then $c=r$ and there is a unique
$n\in\{e,-e\}$ for which

$$
 K(x)=n\times(x-o)\qquad(x\in\Gamma).
$$

This identifies the unit angular speed rotation in value on the orbit.
The corollary uses only the circle as a set and the specified orbit.

## Witnesses

Take $\gamma(s)=(2\cos(s/2),2\sin(s/2),0)$, with $\kappa=1/2$ and
$\tau=0$. Both $4\pi$ and $8\pi$ are periods. Only the first gives
injectivity on the indicated half-open interval. On its image take
$o=0$, $e=(0,0,1)$, $r=2$, $K(x,y,z)=(y,-x,0)$ and
$\eta(v)=(2\cos v,-2\sin v,0)$. This gives a primitive orbit of
speed $2$ corresponding to the opposite normal.
