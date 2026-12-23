# Zero pairing at an isodynamic join

[Lean statement](../QS/Statements/IsodynamicZeroPairingJoin.lean) ·
[Proof](../QS/Proofs/IsodynamicZeroPairingJoin.lean) ·
[Example](../QS/Proofs/IsodynamicZeroPairingJoin_witness.lean) ·
[Proof guide](../PROOF.md)

At an isolated isodynamic surface of zero pairing, equality to all
orders with a rotation extends to nearby surfaces on both sides.
The same setting is used in the [nonzero pairing case](IsodynamicNonzeroPairingJoin.md).

## Common setting

Let $V,B,p,s,I$ form a [regular band](JointBoozerAtlas.md#setting) and
write $S_t=\{x\in V:s(x)=t\}$. Fix $t_0\in I$ and put $S=S_{t_0}$.
Take an action $(\Phi,K,\Psi,A,a)$ satisfying **all the action conditions**
of [RegularAngularAction](RegularAngularAction.md#theorem) on $V$. In particular
$B\cdot K=A(s)$ and $\nabla\Psi=B\times K=a(s)\nabla s$.
The orbit and orientation requirements there apply to every primitive
representation and every family with a common primitive phase, respectively.
They do not require existence of a primitive representation on $S$.

Fix $o,e\in\mathbb R^3$, $|e|=1$, and $R(x)=e\times(x-o)$. Require
$K-R$ to be [flat on $S$](ZeroPairingJoin.md#theorem), including order zero.

The **isodynamic join** condition on the leaves is the following.

* For each $t\in I\setminus\{t_0\}$ there is a
  [primitive representation](JointBoozerAtlas.md#setting) of the strength
  on the full leaf $S_t$. The chart, primitive pair and nonconstant
  profile may be chosen separately on each leaf.
* $S$ admits a joint chart, and $|B|$ is constant on $S$.

## Theorem

Assume the common setting, the isodynamic join condition and $A(t_0)=0$.
For every open interval $D$ with $t_0\in D\subseteq I$ there exists an
open interval $E$ with $t_0\in E\subseteq D$ such that $K=R$ on every
$S_t$ for $t\in E$. No transverse order, one-sided agreement, pressure
gradient or restriction on the other zeros of $A$ is required.

## Witness

There are such data with $t_0=0$, $D=I$, $p=0$, $A=0$, $a=1$,
$\Psi=s$, $K=R$ throughout $V$ and $|B|^2=1$ on $S$.
Use the [circular vacuum collar](FiniteOrderFrontier.md#witness).
The construction below also gives the nonzero-pairing witness.

### A pair of vacuum collars

In cylindrical coordinates take the circle of radius one about $(3,0)$
in the $(\rho,z)$ plane with outward unit normal $\nu$. For $m=0$ or $1$
solve

$$
 s_{\rho\rho}-s_\rho/\rho+s_{zz}=0,\qquad
 s=0,\quad \partial_\nu s=\sqrt{\rho^2-m^2}
 \quad\text{on the circle}
$$

where the differential equation holds in a neighbourhood. The data are
analytic and the circle is noncharacteristic. Local analytic Cauchy
solutions agree by uniqueness and give a full collar by compactness.
Revolve it about the vertical axis and set

$$
 R=\partial_\phi,\qquad B=(R\times\nabla s+mR)/\rho^2.
$$

This is a nonvanishing solenoidal vacuum field, $B\times R=\nabla s$,
$B\cdot R=m$. Its squared strength $F=(|\nabla s|^2+m^2)/\rho^2$
is one on $S$. Write $G=|\nabla s|$. On $S$ the unit meridian tangent
is $T=R\times\nabla s/(\rho G)$, with curvature vector $-\nu$.
Taking the normal component of $\nabla_B B=\nabla F/2$ gives

$$
 dF=r\,ds,\qquad
 r=-\frac{2}{G}\left(\frac{G^2}{\rho^2}
                +\frac{m^2\nu_\rho}{\rho^3}\right).
$$

At $\rho=2,4$ these values differ for each $m$. Thus in any smooth joint
family the first label derivative varies on $S$ and every sufficiently
close punctured leaf has varying strength.

For joint angles use oriented meridian arclength $l$ and azimuth $\phi$.
The two forms of [JointBoozerAtlas](JointBoozerAtlas.md#setting) are
$b=(G/\rho)\,dl+m\,d\phi$ and $c=d\phi-m\,dl/(\rho G)$.
Normalize the integral of $b-mc$ to give the first angle $\theta$ of
period $2\pi$. Its density is strictly positive. Subtract from $c$
its meridian period times $d\theta/(2\pi)$ to obtain the differential
of the second angle. These choices vary smoothly on a thin band.
The strength is a function of $\theta$ alone and the rotation translates
the second angle at unit speed. The integral affine changes of joint
chart in [JointBoozerAtlas](JointBoozerAtlas.md#theorem) give the action conditions
in all markings, since a nonconstant profile has only one continuous
translation line and the sign in a fixed family is locally constant.
