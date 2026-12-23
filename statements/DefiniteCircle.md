# The axis of a filling with definite action primitive

[Lean statement](../QS/Statements/DefiniteCircle.lean) ·
[Proof](../QS/Proofs/DefiniteCircle.lean) ·
[Example](../QS/Proofs/DefiniteCircle_witness.lean) ·
[Proof guide](../PROOF.md)

In rank two the necessary pressure equations imply rigidity on an
arclength interval. Only the last step uses spatial closure to turn
constant curvature and torsion into a circle.

## Theorem

Take any [smooth angular filling](AngularRigidity.md#angular-fillings)
$(U,\Gamma,B,p,s,I)$ and any [oriented core data](CoreActionExtension.md#core-data)
$(\Phi,K,\Psi,A,a,F_0,A_0,\Psi_0)$ for it. In particular
$\nabla\Psi=B\times K$ throughout $U$ and $B\cdot K=A_0>0$ on the axis.
Suppose the [common signature](PrimitiveRanks.md#theorem) of the
Hessian of $\Psi$ on $\Gamma$ has rank two and sign $\epsilon$.
Thus for one $\epsilon\in\{1,-1\}$, $\epsilon D^2\Psi$ is positive
definite on the plane perpendicular to $K$ at every point of $\Gamma$.
The regular label $s$ need only be given off the axis. Pressure may
be constant on the entire solid.

In the original Euclidean coordinates there are a center $o$, a unit
vector $e$, a curvature $\kappa>0$, a period $P>0$ and a $C^3$ curve
$\eta:\mathbb R\to\mathbb R^3$ of period $P$ such that

$$
 \eta(\mathbb R)=\Gamma
   =\{x:(x-o)\cdot e=0,\quad |x-o|=1/\kappa\},\qquad
 \eta'(l)=B(\eta(l))/|B(\eta(l))|.
$$

The curve is injective on $[0,P)$. It has constant curvature $\kappa$
and zero torsion in the [arclength convention](ClosedFrenetCircle.md#theorem).

For the change of units, let $\gamma$ be the axis in the normalized
[disk](DefiniteBoozerDisk.md#theorem), with spatial dilation
$x\mapsto d x$ and field scale $b_0$. The [translations](RadialTransport.md#force-and-gauges)
fix that axis. The curvature and torsion of [PressureRows](PressureRows.md)
are those of $\gamma$. Use the same six pairs from that construction for the
selection rule and all rows on $\mathbb R$. P6 includes P5. On each
test subinterval, $Q_5=C_{52}=C_{53}=0$ forces the polynomials of
every [representation](ConicFifthSlots.md#representation-and-tests)
to vanish by uniqueness. Thus the local test condition $\Pi$ holds, even across a turn.
[PressureP5Rigidity](PressureP5Rigidity.md) gives constant curvature, torsion and
tilt. Now [ClosedFrenetCircle](ClosedFrenetCircle.md) applies to the closed spatial
curve. The physical parametrization is $\eta(l)=\gamma(dl)/d$ with
$P=2\pi g/d$ and $\kappa=d\,k$ for normalized curvature $k$.

## Witnesses

The following force-free examples use doubled lengths and quadrupled
field strength, with either choice of reflection in the equatorial
plane. In cylindrical coordinates put
$t=R^2$ and

$$
 s=(t-4)^2+(24-4t)z^2,\qquad U=\{t<5,\ s<1/4\},\qquad
 \Gamma=\{t=4,\ z=0\}.
$$

For every constant pressure $p_0$ and either sign $\epsilon$, take the
positive azimuthal rotation with generator $K=e_z\times x$, and set

$$
 A(h)=\sqrt{64-96h},\qquad \Psi=\epsilon s,\qquad
 B=\frac{K\times\nabla\Psi+A(s)K}{t}.
$$

These give an angular filling with $I=(0,1/4)$ and oriented core data
with $a=\epsilon$, $F_0=16$, $A_0=8$, $\Psi_0=0$ and rank two of sign
$\epsilon$. The normal Hessian of $s$ has entries $32,16$ in the radial
and vertical directions. At the two equatorial points of a meridian on
the level $h$, the squared strengths are $(64-96h)/(4\pm\sqrt h)+16h$.
