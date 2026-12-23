# Rigidity of quasisymmetric equilibria with nested flux surfaces

[Lean statement](../QS/Statements/Rigidity.lean) ·
[Proof](../QS/Proofs/Rigidity.lean) · [Guide to the proof](../PROOF.md)

A *quasisymmetric filling* has a closed magnetic axis and nested flux
surfaces around it. The field strength on each surface depends on just
one integer combination of its Boozer angles. These angles and integers
are chosen one surface at a time. The theorem finds a single axis of
rotation in Euclidean space that works for all the surfaces at once.

## Theorem

Let $U,\Gamma,\mathbf B,p,s$ be a [quasisymmetric filling](#quasisymmetric-fillings).
Put $V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$ for $t\in J$.
There are a point $o$, a unit vector $e$ and a radius $r>0$ with all
six of the following properties.

1. **Circular axis.** The axis is the entire circle
   $\Gamma=\{x:(x-o)\cdot e=0,\ |x-o|=r\}$.
2. **Rotation symmetry.** For every real angle $v$, the [rotation](#the-rotation)
   $T_v$ about the line $o+\mathbb R e$ maps $U$ onto itself, satisfies
   $\mathbf B(T_vx)=Q_v \mathbf B(x)$ for every $x\in U$ and maps $S_t$ onto itself for
   every $t\in J$. Here $Q_v$ is its linear part.
3. **Variation near the axis.** There is $t_0\in J$ such that $|\mathbf B|$ is
   nonconstant on every $S_t$ with $t\in J$ and $t\le t_0$.
4. **Helicity where strength varies.** If $|\mathbf B|$ is nonconstant on $S_t$,
   the surface admits a [primitive representation](#primitive-representations)
   in the [preferred marking](#windings-and-the-preferred-marking).
   In **every** primitive representation $(X,M,N,b)$ the winding pair
   of $W_e$ on the ordered coordinate loops of $X$ is $\pm(M,-N)$,
   with one overall sign. In every preferred representation
   $(M,N)=\pm(1,0)$.
5. **Angles where strength is constant.** If $|\mathbf B|$ is constant on $S_t$,
   there are Boozer angles $X$ with the preferred marking in which
   $|\mathbf B(X(\vartheta,\varphi))|=b(\vartheta)$ for a $2\pi$-periodic function $b$.
   This function is then constant.
6. **Force-free multiplier.** If a function $\lambda$ satisfies
   $\nabla\times \mathbf B=\lambda \mathbf B$ everywhere on $U$, there is a smooth
   function $L$ on $J$ such that $\lambda(x)=L(s(x))$ for every $x\in V$.
   This holds for every such $\lambda$, without a regularity assumption on it.

A constant profile works with every coprime pair, so the helicity assertion
applies only to varying profiles. The theorem leaves open whether a filling
with even one constant-strength surface exists. It also makes no assertion
about fields that vanish somewhere in $U$.

## Quasisymmetric fillings

We work in oriented Euclidean three-space with the right-handed cross product.
Smooth means $C^\infty$. Lean represents fields and real functions by total
maps on space. Only their restrictions to the indicated sets enter the
conditions below. The definition
[`IsQuasisymmetricFilling`](../QS/Defs/QuasisymmetricFilling.lean) has six parts.

**Solid torus.** The set $U$ is the image of a smooth embedding of
$S^1\times D^2$, where $D^2$ is the open unit disk. More precisely, a
smooth map from $\mathbb R\times D^2$ onto $U$ has invertible differential
everywhere, and two inputs have the same image exactly when their disk
coordinates agree and their first coordinates differ by an integer multiple
of $2\pi$. This parametrization need not follow the axis or the flux surfaces.

**Equilibrium.** The set $U$ is open. The field $\mathbf B$ and scalar pressure $p$
are smooth on $U$ and satisfy

$$
 \operatorname{div} \mathbf B=0,\qquad (\operatorname{curl} \mathbf B)\times \mathbf B=\nabla p.
$$

Pressure may be constant. That it is constant on each $S_t$ follows from
the equations and the charts, as shown in [FillingBand](FillingBand.md).

**Nonzero field.** We require $\mathbf B(x)\ne0$ for every $x\in U$.

**Axis.** The set $\Gamma\subset U$ is the image of a $C^1$ curve
$\gamma:\mathbb R\to\mathbb R^3$ of period $P>0$, injective on $[0,P)$,
with $\gamma'(u)=\mathbf B(\gamma(u))\ne0$ for every $u$.

**Regular flux surface label.** On $V$ the function $s$ is smooth, positive and
bounded above, with

$$
 \nabla s\ne0,\qquad \mathbf B\cdot\nabla s=0.
$$

For each $t\in J$ the entire level $S_t$ is compact and connected. The set

$$
 D_t=\Gamma\cup\{x\in V:s(x)\le t\}
$$

is compact and contains a neighbourhood of $\Gamma$. The label takes
values below every $\varepsilon>0$. For every open $W\supset\Gamma$ there
is $\varepsilon>0$ such that $x\in V$ and $s(x)<\varepsilon$ imply $x\in W$.
There is no regularity condition on $s$ at the axis.

**Quasisymmetry.** On each $S_t$ there are Boozer angles $X$, integers
$M,N$ with $\gcd(|M|,|N|)=1$ and a smooth $2\pi$-periodic
$b:\mathbb R\to\mathbb R$ such that

$$
 |\mathbf B(X(\vartheta,\varphi))|=b(M\vartheta-N\varphi)
 \qquad ((\vartheta,\varphi)\in\mathbb R^2).
$$

The function $b$ may be constant (an isodynamic surface) and $2\pi$ need
not be its least period.
The angles, pair and profile may depend on $t$ in any way. Closed field
lines and phases constant along field lines are allowed.

## Boozer angles

A system of [Boozer angles](../QS/Defs/LeafAngles.lean) on $S_t$ is
specified by its inverse, lifted to the plane. This is a $C^1$ map
$X:\mathbb R^2\to\mathbb R^3$ with image exactly $S_t$, independent
partial derivatives everywhere and

$$
 X(u)=X(v)\quad\Longleftrightarrow\quad u-v\in(2\pi\mathbb Z)^2.
$$

Thus every surface is an embedded torus. Writing $u=(\vartheta,\varphi)$ and
$X_i=\partial_iX$ for $i=\vartheta,\varphi$, we require the four functions

$$
 b_i=\mathbf B(X)\cdot X_i,\qquad
 c_i=\frac{\nabla s(X)\cdot(\mathbf B(X)\times X_i)}{|\nabla s(X)|^2}
$$

to be constant in both angles. Equivalently, the pullbacks of the two
one-forms $\beta=\mathbf B\cdot dx$ and
$\gamma=|\nabla s|^{-2}(\nabla s\times \mathbf B)\cdot dx$ have constant coefficients,

$$
 X^*\beta=I\,d\vartheta+G\,d\varphi,\qquad
 X^*\gamma=O\,d\varphi-R\,d\vartheta.
$$

In terms of the coefficients above, $I=b_\vartheta$, $G=b_\varphi$,
$O=c_\varphi$ and $R=-c_\vartheta$. There is no meridian or longitude
condition on the input angles. In the Lean files the two angles are often
written $\theta,\phi$ and the label value is written $t$.

## Primitive representations

On a surface where the strength varies, a *primitive representation* is
a quadruple $(X,M,N,b)$ satisfying the same angle and phase equations
with a coprime pair and a nonconstant $2\pi$-periodic profile. The
quantifier in the helicity conclusion does **not** require $b$ to be
smooth. The chart equations give smoothness of $X$, and with
$d=M^2+N^2>0$ the profile can be recovered as

$$
 b(z)=|\mathbf B(X(Mz/d,-Nz/d))|.
$$

## The rotation

For the common centre $o$ and unit normal $e$, the [linear and spatial
rotations](../QS/Defs/Rotation.lean) are

$$
 Q_vy=(\cos v)y+(\sin v)(e\times y)+(1-\cos v)(y\cdot e)e,\qquad
 T_vx=o+Q_v(x-o).
$$

## Windings and the preferred marking

A continuous planar loop $h$ on $[0,2\pi]$ that avoids zero has winding
$k$ if a continuous real argument $a$ satisfies

$$
 h(u)=\rho(u)(\cos a(u),\sin a(u)),\qquad \rho(u)>0,\qquad
 a(2\pi)-a(0)=2\pi k.
$$

For a planar map $w$ the *winding pair* in the chart $X$ is the pair of
windings of $u\mapsto w(X(u,0))$ and $u\mapsto w(X(0,u))$, in that order.
For $f=\pm e$ put $y=x-o$ and

$$
 W_f(x)=\big(|y-(y\cdot f)f|-r,\ y\cdot f\big).
$$

This pair vanishes exactly on $\Gamma$. The windings about the core in
the helicity conclusion use $W_e$. Reversing $e$ negates both windings.

For the [preferred marking](../QS/Defs/Marking.lean), orient the core
by $\mathbf B$. Choose $f=\pm e$ and a unit vector $d\perp f$ with
$\mathbf B(o+rd)\cdot(f\times d)>0$. The azimuthal projection is

$$
 Z_{f,d}(x)=\big(y\cdot d,\ y\cdot(f\times d)\big).
$$

A chart has the preferred marking if for such a choice its winding pairs are

$$
 W_f:\ (-1,0),\qquad Z_{f,d}:\ (0,1).
$$

The first angle runs around the positive meridian and makes no turn about
the rotation line. The second runs along a longitude with zero linking
number with the core and turns once about the line in the direction of
the field on the core.

## Witness

In cylindrical coordinates $(R,\varphi,z)$ put $q=R^2$ and take

$$
 \begin{gathered}
 s=(q-1)^2+qz^2,\quad U=\{s<1/4\},\\
 \Gamma=\{q=1,\ z=0\},\quad \mathbf B=e_\varphi/R,\quad p=p_0.
\end{gathered}
$$

For any real constant $p_0$ this is a quasisymmetric filling with
$J=(0,1/4)$. Its axis is the unit circle centred at the origin with normal
$e_z$. The strength varies on every flux surface and depends only on the
first angle in a preferred chart on each surface. See the [definitions](../QS/Defs/FillingExamples.lean),
[statement](../QS/Statements/Rigidity_witness.lean) and [proof](../QS/Proofs/Rigidity_witness.lean).
