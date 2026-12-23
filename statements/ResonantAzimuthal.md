# The field on a resonant band

[Lean statement](../QS/Statements/ResonantAzimuthal.lean) ·
[Proof](../QS/Proofs/ResonantAzimuthal.lean) ·
[Example](../QS/Proofs/ResonantAzimuthal_witness.lean) ·
[Proof guide](../PROOF.md)

On an interval of zero phase speed, the magnetic field is parallel to
the symmetry field. Both fields then have an explicit description in
terms of one oriented rotation line.

## Setting and orientation

Take an [angular regular band](JointBoozerAtlas.md#setting) with domain
$V$, field $B$, current $J=\operatorname{curl}B$, pressure $p$, regular
label $s$, interval $I=s(V)$ and full tori $S_t=\{x\in V:s(x)=t\}$.
Give it any action
$(\Phi,K,\Psi,A,a)$ satisfying [RegularAngularAction](RegularAngularAction.md#theorem).
In particular $K$ has least period $2\pi$ on each orbit, and

$$
 B\cdot K=A(s),\qquad B\times K=\nabla\Psi=a(s)\nabla s.
$$

Here $A$ is the pairing and $a$ is the phase speed in the given label.
Resonance means $a(t)=0$, equivalently the magnetic direction is parallel
to $K$ on $S_t$. In joint angles with phase $M\theta-N\phi$ and
finite rotational transform $\iota=d\theta/d\phi$ along the magnetic
lines, this is $M\iota=N$. Pressure may be constant throughout.
No current profile is prescribed.

For $o\in\mathbb R^3$ and a unit vector $e$, orient the line
$o+\mathbb R e$ by $e$. Its right-handed rotation of unit angular speed has
generator and azimuthal gradient

$$
 R_{o,e}(x)=e\times(x-o),\qquad
 \nabla\phi_{\rm az}(x)=\frac{R_{o,e}(x)}{|R_{o,e}(x)|^2}
 \quad (x\notin o+\mathbb R e).
$$

The latter is the gradient of any local determination of the azimuth.
Write $T_v$ for the [spatial rotation](AngularRigidity.md#the-rotation-conclusion)
through angle $v$ about this oriented line.

## Theorem

Let $D\subseteq I$ be any nonempty open interval, possibly $I$ itself,
such that $a(t)=0$ for **every** $t\in D$. There exist one point $o$,
one unit vector $e$ and one real constant $c\ne0$ with the following
properties on the whole band over $D$.

For every $t\in D$, $A(t)=c$ and $T_v(S_t)=S_t$ for every real $v$.
Every $x\in S_t$ lies off the line and satisfies

$$
 K(x)=R_{o,e}(x),\qquad B(x)=c\,\nabla\phi_{\rm az}(x),\qquad
 \operatorname{curl}B(x)=0,\qquad dp_x=0.
$$

The orientation follows $K$. Thus $c$ may have either sign.

## Witness

Use the [resonant example](AngularRigidity.md#witnesses) on
$V=U\setminus\Gamma$ with $D=I=(0,1/4)$, $B=e_\varphi/R$ in cylindrical
coordinates and arbitrary constant pressure $p_0$. Take the action through
angle $-v$ about the positive vertical axis at time $v$, so
$K(x)=-e_z\times x$, $\Psi=0$, $A=-1$ and $a=0$. The whole open interval is resonant, with negative pairing and strength
varying on every torus.
