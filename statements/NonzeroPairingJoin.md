# Continuation through a torus with nonzero pairing

[Lean statement](../QS/Statements/NonzeroPairingJoin.lean) ·
[Proof](../QS/Proofs/NonzeroPairingJoin.lean) ·
[Example](../QS/Proofs/NonzeroPairingJoin_witness.lean) ·
[Proof guide](../PROOF.md)

Agreement with a rotation on one side of a torus propagates across it
if the pairing is nonzero there. Phase speed may vanish.

## Theorem

Take any [angular regular band and action](ResonantAzimuthal.md#setting-and-orientation).
Fix a point $o\in\mathbb R^3$ and a unit vector $e$. Say that $K$ agrees
with the rotation over a set of labels $H\subseteq I$ if

$$
 K(x)=R_{o,e}(x)=e\times(x-o)\qquad(t\in H,\ x\in S_t).
$$

Let $D\subseteq I$ be a nonempty open interval and $t_0\in D$.
Assume $A(t_0)\ne0$. Suppose $K$ agrees with the rotation over
$D\cap(-\infty,t_0)$ or over $D\cap(t_0,\infty)$.
Then there is an open interval $E$ with $t_0\in E\subseteq D$ over
which $K$ agrees with that **same** rotation. This gives equality on
the joining torus and on every full torus sufficiently close on both sides.

The phase speed $a$ may vanish at $t_0$ or on entire intervals. There is
no condition on the pairing away from $t_0$, on the pressure slope or on
the parallel current beyond the band and action hypotheses.

## Witnesses

Take $V=U\setminus\Gamma$ and $D=I=(0,1/4)$ from the
[two examples](AngularRigidity.md#witnesses). Both examples work
for every $p_0\in\mathbb R$ and every $t_0\in I$.

* For the [reversed resonant action](ResonantAzimuthal.md#witness), use the lower
  side and $(o,e)=(0,-e_z)$. The pairing is $-1$ and the speed is zero.
* For the varying-pressure field with $p=p_0-10s$, take the
  positive vertical rotation, $K(x)=e_z\times x$, $\Psi=-s$, $A=1$
  and $a=-1$. Use the upper side and $(o,e)=(0,e_z)$. Here $dp$ is
  nonzero everywhere on $V$.
