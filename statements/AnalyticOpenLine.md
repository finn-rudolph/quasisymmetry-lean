# Rigidity when some field line is not closed

[Lean statement](../QS/Statements/AnalyticOpenLine.lean) ·
[Proof](../QS/Proofs/AnalyticOpenLine.lean) ·
[Example](../QS/Proofs/AnalyticOpenLine_witness.lean) ·
[Guide to the proof](../PROOF.md#b-a-field-line-that-is-not-closed)

[Rigidity from accumulating surfaces](AnalyticRigidity.md) needs an analytic
flux label. If one field line of the analytic field is not closed, a smooth
label suffices, and the quasisymmetric surfaces may also shrink to the axis.

## Theorem

Let $U,\Gamma,\mathbf B,p,s$ be an
[equilibrium with nested flux surfaces](AnalyticRigidity.md#equilibria-with-nested-flux-surfaces).
Put $V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$. Suppose that

- $\mathbf B$ is real analytic on $U$,
- some point of $U$ lies on no [closed field line](#closed-field-lines),
- some $t_0\in J\cup\{0\}$ is an accumulation point of the labels $t\in J$
  for which $S_t$ is
  [quasisymmetric](AnalyticRigidity.md#quasisymmetric-surfaces).

The label $s$ need only be smooth on $V$. Then

1. $S_t$ is quasisymmetric for every $t\in J$,
2. the axis $\Gamma$ is a circle, with centre $o$, unit normal $e$ and radius
   $r>0$,
3. every [rotation](Rigidity.md#the-rotation) $T_v$ about the line
   $o+\mathbb Re$ maps $U$ onto itself, satisfies
   $\mathbf B(T_vx)=Q_v\mathbf B(x)$ on $U$, and maps each $S_t$, $t\in J$,
   onto itself.

As in [AnalyticRigidity](AnalyticRigidity.md#accumulating-surfaces), the
labels may approach $t_0$ from one side, and for $t_0\in J$ nothing is
assumed about $S_{t_0}$. The case $t_0=0$ means that every neighbourhood of
the axis contains a quasisymmetric surface. All assertions of quasisymmetry
use the given label $s$.

## Closed field lines

The field line through $x$ is closed
([`OnClosedLine`](../QS/Defs/NestedEquilibrium.lean)) if $x$ lies on a set
$\Lambda\subset U$ that is the image of a periodic solution of
$\gamma'=\mathbf B(\gamma)$, with the conventions used for the
[axis](Rigidity.md#quasisymmetric-fillings). The hypothesis asks for one
point of $U$ that lies on no such set. So the hypothesis fails only if
every field line in $U$ is closed. For that case see
[AnalyticAxisymmetry](AnalyticAxisymmetry.md).

## Proof

With a smooth label the ratio defects of the
[analytic case](AnalyticRigidity.md#proof) are not analytic. The proof uses
functions that are: the squared strength after a fixed time along the field
line, for the flow of $\mathbf B/|\mathbf B|^2$. If one line is not closed,
lines that never return exist in every open set, the current is tangent to
every flux surface, and a surface through such a line has dense lines. On a
quasisymmetric surface any three gradients of the analytic functions are
linearly dependent, and by accumulation this holds everywhere. An argument
with the lowest point that has a given history of the strength then shows
that every surface with dense lines is quasisymmetric, and continuity gives
all surfaces. The
[guide](../PROOF.md#b-a-field-line-that-is-not-closed) has the thirteen
steps. The implication from the statement of `QS.Rigidity` is
[`QS.AnalyticOpenLine_of`](../QS/Proofs/OpenLineReduction.lean).

## Witness

The [Lean witness](../QS/Statements/AnalyticOpenLine_witness.lean) uses the
[smoothly relabelled example](AnalyticAxisymmetry.md#witness) for every real
$p_0$: the field and pressure of the
[varying-pressure example](AnalyticRigidity.md#witness) with the label
$\sigma=h\circ s$. This label is smooth and not analytic on $V$. The
hypotheses hold with $t_0=1/8$, and $\nabla p\ne0$ on $V$.

A field line that is not closed is found as follows. On the surface
$s=r^2$, $0<r<1/2$, write $R^2=1+r\cos\alpha$ and $Rz=-r\sin\alpha$. Along a
field line, $\dot\alpha=-4R$ and $\dot\varphi=R^{-2}$. Counted in full
turns, the azimuth $\varphi$ advances during one turn of $\alpha$ by

$$
 A(r)=\frac1{8\pi}\int_0^{2\pi}(1+r\cos\alpha)^{-3/2}\,d\alpha .
$$

This extends continuously to $r=0$ with $A(0)=1/4$. For $r>0$ the integrand
lies above its tangent line $1-\tfrac32r\cos\alpha$, strictly where
$\cos\alpha\ne0$, so $A(r)>1/4$. Hence $A(r)$ is irrational for some $r$,
and on that surface no field line returns to its starting point.
