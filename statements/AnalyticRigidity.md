# Rigidity from accumulating quasisymmetric surfaces

[Lean statement](../QS/Statements/AnalyticRigidity.lean) ·
[Proof](../QS/Proofs/AnalyticRigidity.lean) ·
[Example](../QS/Proofs/AnalyticRigidity_witness.lean) ·
[Guide to the proof](../PROOF.md#a-accumulating-surfaces-and-an-analytic-label)

The [rigidity theorem](Rigidity.md) assumes quasisymmetry on every flux
surface. If the field and the flux label are real analytic, far less is
needed: infinitely many quasisymmetric surfaces whose labels accumulate at
the label of some flux surface. Then every flux surface is quasisymmetric, and
the conclusions of the rigidity theorem hold.

## Theorem

Let $U,\Gamma,\mathbf B,p,s$ be an
[equilibrium with nested flux surfaces](#equilibria-with-nested-flux-surfaces).
Put $V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$ for $t\in J$.
Suppose that

- $\mathbf B$ is real analytic on $U$,
- $s$ is real analytic on $V$,
- some $t_0\in J$ is an [accumulation point](#accumulating-surfaces) of the
  labels $t\in J$ for which $S_t$ is
  [quasisymmetric](#quasisymmetric-surfaces).

Then

1. $S_t$ is quasisymmetric for every $t\in J$,
2. there are a point $o$, a unit vector $e$ and a radius $r>0$ with
   $\Gamma=\{x:(x-o)\cdot e=0,\ |x-o|=r\}$,
3. for every real angle $v$ the [rotation](Rigidity.md#the-rotation) $T_v$
   about the line $o+\mathbb Re$, with linear part $Q_v$, satisfies

$$
 T_v(U)=U,\qquad \mathbf B(T_vx)=Q_v\mathbf B(x)\quad(x\in U),\qquad
 T_v(S_t)=S_t\quad(t\in J).
$$

With all surfaces quasisymmetric, the other conclusions of
[`QS.Rigidity`](Rigidity.md#theorem) hold as well. They are not repeated in
this statement.

## Equilibria with nested flux surfaces

The definition
[`IsNestedEquilibrium`](../QS/Defs/NestedEquilibrium.lean) consists of the
first five parts of a
[quasisymmetric filling](Rigidity.md#quasisymmetric-fillings), with the same
conventions. Quasisymmetry is left out.

- $U$ is an open solid torus in oriented Euclidean three-space.
- $\mathbf B$ and the scalar pressure $p$ are smooth on $U$ and satisfy
  $\operatorname{div}\mathbf B=0$ and
  $(\operatorname{curl}\mathbf B)\times\mathbf B=\nabla p$.
- $\mathbf B(x)\ne0$ for every $x\in U$.
- The axis $\Gamma\subset U$ is a closed field line.
- On $V$ the label $s$ is smooth, positive and bounded above, with
  $\nabla s\ne0$ and $\mathbf B\cdot\nabla s=0$. Each level $S_t$, $t\in J$,
  is compact and connected. The set $D_t=\Gamma\cup\{x\in V:s(x)\le t\}$ is
  compact and contains a neighbourhood of $\Gamma$. The label takes
  arbitrarily small values, and every open set that contains $\Gamma$
  contains all points of $V$ with sufficiently small label.

Pressure may be constant, and no hypothesis ties it to the label. The label
is not defined on the axis. It follows from these conditions that $J$ is an
interval $(0,c)$.

Real analytic on an open set means that each of its points has a
neighbourhood on which the function is the sum of its Taylor series. That
$s$ is analytic restricts the flux surfaces as well as the choice of the
label. For a label that is only smooth see
[AnalyticOpenLine](AnalyticOpenLine.md) and
[AnalyticAxisymmetry](AnalyticAxisymmetry.md).

## Quasisymmetric surfaces

A surface $S_t$ is quasisymmetric
([`IsQuasisymmetricOn`](../QS/Defs/QuasisymmetricFilling.lean)) if it has
[Boozer angles](Rigidity.md#boozer-angles) $X$ for $\mathbf B$ and $s$, coprime
integers $M,N$ and a smooth $2\pi$-periodic function $b$ with

$$
 |\mathbf B(X(\vartheta,\varphi))|=b(M\vartheta-N\varphi)
 \qquad((\vartheta,\varphi)\in\mathbb R^2).
$$

The angles, the integers and the profile are chosen separately on each
surface. A constant profile is allowed.

## Accumulating surfaces

Let $Q\subset J$ be the set of labels of the quasisymmetric surfaces
(`quasisymmetricLabels`). The hypothesis is that every neighbourhood of
$t_0$ contains a point of $Q$ other than $t_0$. The labels may approach
$t_0$ from one side. Nothing is assumed about $S_{t_0}$ itself. The limit
$t_0$ must be the label of a flux surface: labels that tend to $0$, that is
to the axis, or to the upper end of $J$ do not meet the hypothesis. For
labels that tend to the axis see [AnalyticOpenLine](AnalyticOpenLine.md).

A nonempty open interval of quasisymmetric surfaces is a special case,
stated separately as
[AnalyticIntervalRigidity](AnalyticIntervalRigidity.md).

## Proof

On a quasisymmetric surface the current $\operatorname{curl}\mathbf B$ is
tangent to the surface, and certain determinants built from the derivatives
of $|\mathbf B|^2$ along the surface, the ratio defects, vanish. Both are
analytic functions on $V$. They vanish on surfaces whose labels accumulate
at $t_0$, so by the identity theorem they vanish on $V$, which is connected.
Conversely, a flux surface on which the current is tangent has Boozer
angles, and if the ratio defects vanish on it as well, it is quasisymmetric.
So every surface is quasisymmetric, and the
[rigidity theorem](Rigidity.md) applies. The
[guide](../PROOF.md#a-accumulating-surfaces-and-an-analytic-label) gives the
twelve steps and their Lean lemmas. The implication from the statement of
`QS.Rigidity` is
[`QS.AnalyticRigidity_of`](../QS/Proofs/AnalyticRigidityReduction.lean).

## Witness

The [Lean witness](../QS/Statements/AnalyticRigidity_witness.lean) says that
the following field satisfies all hypotheses, for every real $p_0$. In
cylindrical coordinates $(R,\varphi,z)$ put $q=R^2$ and

$$
\begin{gathered}
 s=(q-1)^2+qz^2,\qquad U=\{s<1/4\},\qquad \Gamma=\{q=1,\ z=0\},\\
 \mathbf B=-2Rz\,e_R+R^{-1}e_\varphi+(4(q-1)+2z^2)\,e_z,\qquad p=p_0-10s .
\end{gathered}
$$

In Cartesian coordinates the label is a polynomial, and the field is a
rational function whose only denominator is $q$. On $U$ one has $q>1/2$, so
both are analytic there. Here $J=(0,1/4)$ and every surface is
quasisymmetric, so $t_0=1/8$ is an accumulation point.
The witness also records that $\nabla p\ne0$ on $V$. This is the
[varying-pressure example](FillingBand.md#witness), which is a
quasisymmetric filling.
