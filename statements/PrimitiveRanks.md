# The three transverse Hessian ranks

[Lean statement](../QS/Statements/PrimitiveRanks.lean) ·
[Proof](../QS/Proofs/PrimitiveRanks.lean) ·
[Example](../QS/Proofs/PrimitiveRanks_witness.lean) ·
[Proof guide](../PROOF.md)

The Hessian of the action primitive $\Psi$ has one rank and one sign
along the whole magnetic axis. This splits the proof of circularity into
the cases of [rank zero](ZeroHessianCircle.md), [rank one](RankOneCircle.md)
and [rank two](DefiniteCircle.md).

## Setting

Take any [angular filling](AngularRigidity.md#angular-fillings) and action
with the [core data](CoreActionExtension.md#core-data), including
$F_0,A_0,\Psi_0$. Use the spatial $A=B\cdot K$, $Y=B/F$, $F=|B|^2$,
$\lambda=(\operatorname{curl} B)\cdot B/F$ and its
[action mean](AngularDefect.md#given-data-and-averages) $\bar\lambda$.
Write $Bf=df(B)$ and use Euclidean norms for differentials.

At a critical point of $\Psi$, write $H_x=D(\nabla\Psi)(x)$, identifying
the Hessian with its symmetric operator by the Euclidean metric. Since
$\Psi$ is constant along the action, $H_x K(x)=0$ there. Its transverse
form is the restriction of $v\cdot H_x w$ to the plane perpendicular
to $K(x)$, which on the core is the normal plane of $\Gamma$. The rank
therefore equals the rank of $H_x$.

## Theorem

**Rank and signature.** There are a single $d\in\{0,1,2\}$ and a sign
$\sigma\in\{1,-1\}$ such that on all of $\Gamma$ the Hessian kills $K$,
has rank $d$ and satisfies $\sigma\,v\cdot H_xv\ge0$ for all vectors $v$.
In rank two this inequality is strict for every nonzero normal vector.
Thus the transverse form is zero, of rank one with fixed sign, or definite.

**Quotient area.** For every [orbit product](CoreActionExtension.md#local-product-and-one-turn)
$X$ based at any point of $\Gamma$, there are smooth functions $q,j$ and
a smooth planar field $U_d$ on the open unit disk $D$ with

$$
 Y(X(v,z))=DX(v,z)(q(z),U_d(z)),\qquad
 U_d(0)=0,\qquad q(0)=1/A_0 .
$$

Here the subscript on $U_d$ denotes the disk. Let
$P(z)=\Psi(X(0,z))$. Then $\Psi(X(v,z))=P(z)$. For the standard plane
basis $e_1,e_2$ and $X_i=DX(v,z)(0,e_i)$,

$$
 j(z)=F(X(v,z))\,K(X(v,z))\cdot(X_1\times X_2)\ne0 .
$$

These formulas hold for all $v\in\mathbb R$ and $z\in D$. The signed area
form $\omega_z(u,w)=j(z)(u_1w_2-u_2w_1)$ is the quotient of $F$ times
Euclidean volume by contraction with $K$. Its Hamiltonian equation is

$$
 \omega_z(U_d(z),w)=-dP_z(w) \qquad (z\in D,\ w\in\mathbb R^2).
$$

**Uniform estimates.** There are $t_*\in I$ and $C>0$ with

$$
 |dp|+|dA|\le C|d\Psi|,\qquad |B\lambda|\le C|BF|
 \quad\text{on }D_{t_*}=\Gamma\cup\{x\in U\setminus\Gamma:s(x)\le t_*\}.
$$

For $t\in I$ with $t\le t_*$ and $a(t)\ne0$, any two points $x,y$ of
$S_t$ satisfy

$$
 |\bar\lambda(x)-\bar\lambda(y)|\le C\,|1/F(x)-1/F(y)|.
$$

The differential estimates include all zeros of $a$.

**Rank zero.** $D^3\Psi$ vanishes on $\Gamma$. With $r$ the distance
to $\Gamma$, on some open neighborhood of the whole core in $U$ one has
$A>0$ and

$$
 |d\Psi|+|dp|+|dA|+|BF|+|B\lambda|+|Y-K/A|\le C' r^3
$$

for a constant $C'>0$. The transverse linear magnetic return is the
identity. Explicitly, for every magnetic-time parametrization $\gamma$
of $\Gamma$ with least period $L$ as in the [definition of an angular filling](AngularRigidity.md#angular-fillings)
and every initial vector $w$, there is a solution on $\mathbb R$ of

$$
 \xi'=DB(\gamma)\xi,\qquad \xi(0)=w,\qquad
 \xi(L)-w\in\mathbb R B(\gamma(0)).
$$

**Ranks one and two.** For some $t_1\in I$ the signed difference
$u=\sigma(\Psi-\Psi_0)$ is positive and regular on $D_{t_1}\setminus\Gamma$.
There it equals $g(s)$ with $g$ strictly increasing on
$I\cap(-\infty,t_1]$ and $\sigma a(t)>0$ throughout this interval.
In particular the same tori are its full levels in that region, and
$u$ has its strict minimum transverse to $\Gamma$. There are $\delta>0$
and real profiles $\mathcal A,\mathcal P$ smooth on $[0,\delta)$, with
all derivatives continuous up to the endpoint from the right, such that
on all of $D_{t_1}$,

$$
 0\le u<\delta,\qquad A=\mathcal A(u),\qquad p=\mathcal P(u).
$$

## Witnesses

In the two [examples](AngularRigidity.md#witnesses) use the [corresponding actions](AngularDefect.md#witnesses). The resonant example has rank zero,
and the varying-pressure example with $\Psi=-s$ has rank two.

Two rank-one examples distinguish the vertical and radial directions
of the nonzero part of the Hessian. In cylindrical coordinates
with $t=R^2>0$, set

$$
\begin{aligned}
 \Psi_v&=(t-1)^4+(t/2-24t(t-1)^2)z^2+(48t^2-32t)z^4-64tz^6/5,\\
 \Psi_r&=(t-1)^2/8+\tfrac32[(t^2/2+t)\log t-5t^2/4+t+1/4]\\
       &\hspace{1.6em}{}-3(t\log t-t+1)z^2+z^4 .
\end{aligned}
$$

For each $\Psi=\Psi_v,\Psi_r$ there is a solid $U$ in $R>0$ about the
horizontal unit circle $\Gamma$ with an angular filling of label $\Psi$,
interval $(0,b)$ for some $b>0$, rotation generator $K=e_z\times x$ and

$$
 B=(K\times\nabla\Psi+K)/t,\qquad p=p_0-\Psi,\qquad A=a=1 .
$$

On the core $H_x$ is respectively orthogonal projection on the vertical
line or on the radial line $\mathbb R x$. All four examples have the
core data with $F_0=A_0=1,\ \Psi_0=0$ and allow any real $p_0$.
