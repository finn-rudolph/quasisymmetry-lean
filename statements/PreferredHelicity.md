# Preferred helicity

[Lean statement](../QS/Statements/PreferredHelicity.lean) ·
[Proof](../QS/Proofs/PreferredHelicity.lean) ·
[Proof guide](../PROOF.md)

The rotation identifies the direction along which the strength is
constant. The winding numbers below express the complementary phase
in any choice of joint angles.

**Theorem.** Let $U,\Gamma,B,p,s,I$ be an [angular filling](AngularRigidity.md).
Take **any** $o,e,r$ satisfying the [circle and rotation conclusion](AngularRigidity.md#the-rotation-conclusion)
for this filling. For every $t\in I$ the following hold.

1. There exists a primitive representation on $S_t$ in the preferred marking.
2. In **every** primitive representation $(X,M,N,b)$ on $S_t$, the two windings
   about the core, taken on the ordered coordinate cycles of $X$, form the pair
   $\pm(M,-N)$, with one overall sign. In the preferred marking every such
   representation has $M=\pm1$ and $N=0$.

## Windings and the preferred marking

For a nonzero planar loop $h$ on $[0,2\pi]$ its winding is the integer $k$ for
which a continuous real argument $a$ satisfies

$$
 h(u)=\rho(u)(\cos a(u),\sin a(u)),\qquad \rho(u)>0,\qquad
 a(2\pi)-a(0)=2\pi k .
$$

For a planar map on $S_t$, take the windings along
$u\mapsto X(u,0)$ and $u\mapsto X(0,u)$ in this order.

For a choice of unit normal $f=\pm e$ to the circle, put $y=x-o$ and use

$$
 W_f(x)=\big(|y-(y\cdot f)f|-r,\ y\cdot f\big).
$$

This vanishes exactly on $\Gamma$. The two windings **about the core** in
part 2 are those of $W_e$. Reversing $e$ negates both numbers.

For the **preferred marking**, orient the core by $B$. Choose $f$ from the
two normals and a unit vector $d\perp f$ so that
$B(o+rd)\cdot(f\times d)>0$. The azimuthal projection is

$$
 Z_{f,d}(x)=\big(y\cdot d,\ y\cdot(f\times d)\big).
$$

A chart has the preferred marking if for such a choice the two winding pairs are

$$
 W_f:\ (-1,0),\qquad Z_{f,d}:\ (0,1),
$$

with both projections nonzero on the cycles. Indeed, at $o+rd$ the ordered
normal directions $(d,-f)$ have cross product $f\times d$, along the core.
Thus the positive meridian has winding $-1$ under $W_f$ and makes no turn
about the rotation line. The longitude has zero linking and makes one turn
in the direction of the core.

## Witness

The [resonant filling](AngularRigidity.md#witnesses) has the stated
circle and rotation about the $z$-axis. Every torus admits a preferred joint
chart with the primitive phase $\theta$ and $X_\phi=R(X)^2B(X)$.
The meridional disk coordinates $(R^2-1,Rz)$ run clockwise on the positive
meridian when the core runs in the direction of increasing azimuth.
