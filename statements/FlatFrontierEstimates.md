# Estimates at a flat frontier

[Lean statement](../QS/Statements/FlatFrontierEstimates.lean) ·
[Proof](../QS/Proofs/FlatFrontierEstimates.lean) ·
[Example](../QS/Proofs/FlatFrontierEstimates_witness.lean) ·
[Proof guide](../PROOF.md)

Measure the departure from rotation by the maximum of $|Z-R|$ on a
thin strip next to the join. The estimates below describe which
operations preserve bounds in powers of that maximum.

## Setting

Use [FlatFrontier](FlatFrontier.md) with $Z=R$ given below $t_0$.
Let $S=S_{t_0}$, $v=Z-R$, and use the rotations $T_\phi$ with linear
parts $Q_\phi$ of [RotationIsTranslation](RotationIsTranslation.md).
Use the [translation speed](FamilyTranslation.md#theorem) $w$, oriented and
restricted so that $w>0$ on $I$. Take

$$
 \Psi=\int_{t_0}^{s} w(t)\,dt,\qquad \nabla\Psi=B\times Z,\qquad
 A(\Psi)=B\cdot Z,
$$

where $A$ is smooth on the flux range. Use the smooth coefficient
$\lambda$ of $ds$ in the [Lie derivative of the magnetic form](TranslationDefect.md)
and put
$\sigma_a=Z\log|B|^2$, $h_a=-\lambda/(w\circ s)$.
On a rotation-invariant open neighbourhood of $S$ in $V$, off the
rotation axis, put

$$
 \psi(y)=\frac1{2\pi}\int_0^{2\pi}\Psi(T_\phi y)\,d\phi,\qquad
 B_* = \frac{R\times\nabla\psi+A(\psi)R}{|R|^2}.
$$

Use a smooth product chart $\chi(r,m,\phi)$ over $[-\epsilon,\epsilon]$,
$\epsilon>0$, in this neighbourhood. Its differential is invertible,
$\psi\circ\chi=r$, and the only identifications are the periods $L>0$
in $m$ and $2\pi$ in $\phi$. At $r=0$ it covers $S$. At $r=\phi=0$
the curve in $m$ is a unit-speed meridian in a fixed open half-plane
through the axis. Increasing $\phi$ acts by $T_\phi$ and the $r$-curves
follow $\nabla\psi/|\nabla\psi|^2$, with $\nabla\psi\ne0$.
Let $D_\tau$ be the image of $0\le r\le\tau$ with both angles unrestricted.
Set $F_\tau=\max_{D_\tau}|v|$ for $0<\tau\le\epsilon$.

## Estimates and classes

Write $\|f\|_{j,\tau}$ for the supremum of the absolute values of all
coordinate derivatives through order $j$ on this strip, including order
zero. Take physical functions in the product chart, vector functions
componentwise, and use only $(r,m)$ for a mode. For smooth scalar
functions, real or complex, the classes $\mathfrak L$ and $\mathfrak Q$
mean, respectively, the following bound with $k=1$ and $k=2$,

$$
 \|f\|_{j,\tau}\le C F_\tau^{k-\gamma}.
$$

For $\mathfrak E^k$, $k>0$, the bound on a family of modes is

$$
 |n|^a\|f_n\|_{j,\tau}\le C F_\tau^{k-\gamma}\qquad(n\in\mathbb Z\setminus\{0\}).
$$

For every $j,a\ge0$ integral and $0<\gamma<1$ there must be a constant
$C$ and $0<\eta\le\epsilon$ giving the bound for **all** $0<\tau\le\eta$.
At $F_\tau=0$ the bound requires vanishing. For $k<1$ it suffices to
use $\gamma<k$, since $F_\tau\le1$ on small strips. For a family of
functions or sequences use common constants and thresholds. Smoothness
is needed near the join, on strips of some fixed positive width, with
smooth extensions across their ends.

## Theorem

1. For every integer $M\ge0$, $F_\tau\le C_M\tau^M$ on $0<\tau\le\epsilon$.
2. $v\in\mathfrak L$.
3. $\Psi-\psi,B-B_*,\sigma_a,h_a\in\mathfrak L$.
4. The following six rules hold.
5. For each $0<\gamma<1$, uniformly for all sufficiently small $\tau>0$
   and all $y\in D_\tau$,
   $$
   \left|\frac1{2\pi}\int_0^{2\pi}Q_{-\phi}v(T_\phi y)\,d\phi\right|
    \le C_\gamma F_\tau^{2-\gamma}.
   $$

## Closure rules

1. The three classes are closed under addition, multiplication by smooth
   coefficients with bounded derivatives of every order on the fixed
   strip, and coordinate differentiation. For modes these operations
   are in $(r,m)$, with coefficients independent of $n$.
2. $\mathfrak L\cdot\mathfrak L\subseteq\mathfrak Q\subseteq\mathfrak L$.
3. For finitely many real $f_i\in\mathfrak L$ and $\Xi(y,u)$ smooth with
   bounded derivatives of every order for strip coordinates $y$ and
   $u$ near zero, $\Xi(y,0)=0$ implies $\Xi(y,f(y))\in\mathfrak L$.
   If also $D_u\Xi(y,0)=0$, it belongs to $\mathfrak Q$.
4. Taking azimuthal Fourier coefficients of periodic functions takes
   $\mathfrak L$ into $\mathfrak E^1$ and $\mathfrak Q$ into $\mathfrak E^2$.
   Use $e^{-in\phi}$ and measure $d\phi/(2\pi)$ on one turn.
5. Multiplication by any fixed power of $|n|$ preserves $\mathfrak E^k$.
6. If $g-\mathrm{id}\in\mathfrak L$ and $f\in\mathfrak L$ in physical
   space and $f$ has bounded derivatives of every order on a fixed open
   neighbourhood of the slab, then $f\circ g-f\in\mathfrak Q$.

The bounds apply uniformly to families when the input bounds are
uniform. In rule 3 the same smooth function is used throughout.

## Witness

Use the [unit-strength shell](FlatFrontier.md#witness) centered
at zero, with nonzero pairing. Take the positive flux as label, the
given rotation for the translation, and the product chart obtained by
following the normalized gradient flow from an arclength meridian and
rotating it. Here $v=0$ and every slab has $F_\tau=0$.
