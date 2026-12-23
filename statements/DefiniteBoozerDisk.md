# A Boozer disk at a definite critical orbit

[Lean statement](../QS/Statements/DefiniteBoozerDisk.lean) ·
[Proof](../QS/Proofs/DefiniteBoozerDisk.lean) ·
[Example](../QS/Proofs/DefiniteBoozerDisk_witness.lean) ·
[Proof guide](../PROOF.md)

At rank two, flux through a meridian gives a radial variable on a smooth
disk. In the resulting coordinates, the symmetry acts by translation in
longitude and the strength depends only on the two disk coordinates.

## Theorem

Take any [smooth angular filling](AngularRigidity.md#angular-fillings)
and [oriented core data](CoreActionExtension.md#core-data) with action
$\Phi$, generator $K$, primitive $\Psi$, axial values $F_0,A_0,\Psi_0$
of $|B|^2,B\cdot K,\Psi$ and label interval $I_s$. Suppose the
[signature of the primitive](PrimitiveRanks.md#theorem) has rank two
and sign $\epsilon$, so $\epsilon D^2\Psi$ is positive definite on each
normal plane. Either sign is allowed. Pressure may be constant.

There are positive constants $b_0,d$ with $b_0^2=F_0$. Write $T(x)=d\,x$.
There is a normalized Boozer disk as defined below for the equilibrium
on $T(U)$ with

$$
 B'(T(x))=B(x)/b_0,\qquad p'(T(x))=p(x)/b_0^2 .
$$

The corresponding action, generator and primitive in the new units are

$$
 \Phi'_t(T(x))=T(\Phi_t(x)),\qquad K'(T(x))=d\,K(x),\qquad
 \Psi'(T(x))=d^2\Psi(x)/b_0 .
$$

The axis of the disk has image $T(\Gamma)$ and $g=d A_0/b_0$.
For every disk point $X(l,z)$ and every real $t$,

$$
\begin{aligned}
 X(l+gt,z)&=\Phi'_t(X(l,z)),& K'(X)&=g X_l,\\
 \mathrm d(\Psi'\circ X)&=w(\psi)\,\mathrm d\psi,& \epsilon w(\psi)&>0 .
\end{aligned}
$$

In particular $G=B'(X)\cdot K'(X)/g$. There is $t_0\in I_s$ and a
strictly increasing bijection from $(0,\delta)$ onto
$I_s\cap(-\infty,t_0)$ taking $h$ to $t(h)$ such that the image of
$\psi=h$ is the dilation by $d$ of the **entire** given leaf $s=t(h)$.

## Normalized Boozer disk

Use the notation $B,p,U$ for a smooth nowhere vanishing equilibrium
in the chosen units, with force $(\operatorname{curl}B)\times B=\nabla p$
and $\operatorname{div} B=0$. For $z=(u,v)$ write

$$
 q=u^2+v^2,\qquad \psi=q/2,\qquad R=u\partial_v-v\partial_u,\qquad
 l=g\phi,\qquad D=\partial_l .
$$

Here $\delta,g>0$. On $\mathbb R\times\{\psi<\delta\}$ the smooth
position $X(l,z)$ takes values in $U$ and identifies precisely equal
$z$ and longitudes differing by multiples of $2\pi g$. Its Jacobian
$S=\det(X_u,X_v,X_l)$ is positive. The core $\gamma(l)=X(l,0)$ is a
smooth embedded unit-speed curve of period $2\pi g$ and positive
curvature. Thus $2\pi g$ is the full axial length.

There are smooth real profiles $G,I,J,\omega,p_{\rm phys}$ of $\psi$
on $[0,\delta)$, smooth up to zero, with

$$
 G(0)=1,\qquad I=qJ,\qquad I(0)=0,\qquad
 w=g\omega\ne0,\qquad n=\omega(0).
$$
$J$ here is the smooth coefficient of the angular covector in Cartesian
coordinates. There are a positive smooth disk strength $b(z)$ and a
smooth real $2\pi g$-periodic radial coefficient $\beta(l,z)$ with

$$
 b(0)=1,\quad db(0)=du,\quad |B(X)|=b(z),\quad p(X)=p_{\rm phys}(\psi).
$$

Throughout the disk put $W=(D+\omega R)X$. Require

$$
 B(X)=W/S,\qquad S=(G+\omega I)/b^2,\qquad B(X)\cdot X_l=G,
$$

$$
 B(X)\cdot X_u=u\beta-vJ,\qquad B(X)\cdot X_v=v\beta+uJ .
$$

Off the center these are the covariant and contravariant Boozer forms

$$
 X^*B^\flat=G\,dl+I\,d\theta+\beta\,d\psi,\qquad
 X^*(\iota_B\Omega)=d\psi\wedge(d\theta-\omega\,dl),
$$

where $\Omega$ is oriented Euclidean volume and $\theta=\arg(u+iv)$.
In particular the positive meridian disk carries flux $2\pi\psi$.
The longitude at fixed $\theta$ follows the primitive action. In
preferred angles $\phi=\varphi_B,\ \theta=\vartheta_B-N\varphi_B$,
up to translations, so $w=\iota-N$. This convention uses only the
relative transform and leaves the initial angular origins free.

## Witnesses

Take the [varying-pressure example](AngularRigidity.md#witnesses)
for every additive pressure constant. For sign $-1$ take its field
and for sign $+1$ reflect the field in $z=0$ (reverse the two poloidal
components). Keep the same solid, circle, $s$ and pressure. In both
cases the positive azimuthal rotation gives the core data with
$F_0=A_0=1$, $\Psi=\epsilon s$, $\Psi_0=0$, $A=1$ and $a=\epsilon$.
The transverse Hessian has rank two with the asserted sign.
