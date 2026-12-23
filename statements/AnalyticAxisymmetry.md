# Axisymmetry of an analytic field with a smooth flux label

[Lean statement](../QS/Statements/AnalyticAxisymmetry.lean) ·
[Proof](../QS/Proofs/AnalyticAxisymmetry.lean) ·
[Example](../QS/Proofs/AnalyticAxisymmetry_witness.lean) ·
[Guide to the proof](../PROOF.md#c-all-field-lines-closed)

Let an analytic equilibrium be quasisymmetric on an open interval of flux
surfaces, for a flux label that need only be smooth. Then the field is
axisymmetric: it commutes with the generator of the rotations about some
line.

## Theorem

Let $U,\Gamma,\mathbf B,p,s$ be an
[equilibrium with nested flux surfaces](AnalyticRigidity.md#equilibria-with-nested-flux-surfaces).
Put $V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$. Suppose that
$\mathbf B$ is real analytic on $U$. The label $s$ need only be smooth on
$V$. Let $I\subset J$ be a nonempty open interval such that $S_t$ is
[quasisymmetric](AnalyticRigidity.md#quasisymmetric-surfaces) for every
$t\in I$. Then there are a point $o$ and a unit vector $e$ such that the
rotation field $R(x)=e\times(x-o)$ satisfies

$$
 D\mathbf B(x)\,R(x)=e\times\mathbf B(x)\qquad(x\in U).
$$

Since $DR(x)\,y=e\times y$, this says that the Lie bracket
$[R,\mathbf B]=D\mathbf B\,R-DR\,\mathbf B$ vanishes on $U$. It is the
definition [`IsAxisymmetric`](../QS/Defs/NestedEquilibrium.lean), a
condition at each point. It implies
$\mathbf B(T_vx)=Q_v\mathbf B(x)$ whenever the arc of rotation from $x$ to
$T_vx$ stays in $U$. This consequence is not part of the Lean statement.

Quasisymmetry uses the given label, with Boozer angles, coprime integers and
a periodic profile chosen separately on each surface of $I$. Constant
profiles are allowed. The interval is as in
[AnalyticIntervalRigidity](AnalyticIntervalRigidity.md#theorem).

## What the theorem does not claim

The conclusion concerns the field alone. It does not say that $\Gamma$ is a
circle, that the rotations preserve $U$, or that they preserve any flux
surface. With an analytic label all this holds
([AnalyticIntervalRigidity](AnalyticIntervalRigidity.md)), and also if some
field line is not closed ([AnalyticOpenLine](AnalyticOpenLine.md)). When all
field lines are closed, the field does not determine the flux surfaces, and
a smooth label can choose them freely away from $I$.

The following example shows this. It is not part of the Lean development.
Let $r=|x|$, let $\varphi$ be the azimuth about the $z$ axis, and on the
solid torus $\{w<1/2\}$, $w=(r-1)^2+z^2$, put

$$
 \mathbf B=\tfrac12\nabla w\times\nabla\varphi+\sqrt{1-2w}\,\nabla\varphi,
 \qquad p=\text{const} .
$$

This field is analytic and invariant under the rotations about the $z$
axis, and $(\mathbf B\cdot\nabla)\mathbf B=-x/r^3$. So its field lines are
Kepler ellipses with a focus at the origin and semi-major axis $1$, all
closed. The eccentricity vector $A=(\tfrac1r-1)x+z\mathbf B$ is horizontal
and constant on each line, and $x\mapsto A(x)$ maps the solid torus onto a
disk with the field lines as fibres. Any smooth family of nested closed
curves in this disk that shrinks to a point therefore gives a flux label on
the part of the solid torus over the region they fill.
Take circles whose centres are at the origin for the radii in an interval
and slightly off the origin for small and for large radii. Over the
interval the flux surfaces are tori of revolution and the field is
quasisymmetric on them. But the axis is the field line over the centre of
the small circles, an ellipse and not a circle, and a rotation about the
$z$ axis turns the off-centre circles, so it preserves neither these
surfaces nor the domain.

## Proof

If some field line is not closed, [AnalyticOpenLine](AnalyticOpenLine.md)
gives the rotations, and differentiating
$\mathbf B(T_vx)=Q_v\mathbf B(x)$ at $v=0$ gives the claim.

Let all field lines be closed. The period of the lines and the Fourier
coefficients of $|\mathbf B|^2$ along them are analytic functions on $U$.
From them the proof builds analytic functions that are constant on the
quasisymmetric surfaces, called invariants. If the strength is constant
along the field lines over $I$, the lines over a smaller interval are
circles about a common line, and the claim follows by analytic continuation.
Otherwise some invariant is not constant, by an argument with Brouwer's
fixed point theorem. Suitable nested level surfaces of such an invariant
shrink to a single closed field line, and near that line the squared modulus of one
Fourier coefficient is an analytic flux label for which a small solid torus
is a quasisymmetric filling. The [rigidity theorem](Rigidity.md) applies to
this filling, whose axis need not be $\Gamma$, and gives rotations that
preserve the field there. Their generator commutes with the field on the
small solid torus, hence on $U$ by analyticity. The
[guide](../PROOF.md#c-all-field-lines-closed) has all steps. The
implication from the statement of `QS.Rigidity` is
[`QS.AnalyticAxisymmetry_of`](../QS/Proofs/AnalyticAxisymmetryReduction.lean).

## Witness

The [Lean witness](../QS/Statements/AnalyticAxisymmetry_witness.lean) keeps
$U,\Gamma,\mathbf B,p$ of the
[varying-pressure example](AnalyticRigidity.md#witness), for every real
$p_0$, and replaces its label $s$ by $\sigma=h\circ s$, where

$$
 h(t)=t+
 \begin{cases}
 0 & t\le 1/8,\\
 \exp(-1/(t-1/8)) & t>1/8 .
 \end{cases}
$$

The function $h$ is smooth with $h'\ge1$, so the level sets are unchanged
and the second Boozer form on the old level $t$ is divided by $h'(t)$. The
hypotheses hold with $I=(0,h(1/4))$, the set of all labels, and
$\nabla p\ne0$ on $V$. The witness also states that $\sigma$ is not real
analytic on $V$: on the segment $(1,0,z)$, $0<z<1/2$, it agrees with $z^2$
near $z=0$ and differs from it where $z^2>1/8$.
