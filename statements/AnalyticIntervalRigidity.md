# Rigidity from an interval of quasisymmetric surfaces

[Lean statement](../QS/Statements/AnalyticIntervalRigidity.lean) ·
[Proof](../QS/Proofs/AnalyticIntervalRigidity.lean) ·
[Example](../QS/Proofs/AnalyticIntervalRigidity_witness.lean) ·
[Guide to the proof](../PROOF.md#a-accumulating-surfaces-and-an-analytic-label)

An analytic equilibrium with an analytic flux label that is quasisymmetric
on an open interval of flux surfaces is quasisymmetric on all of them, and
is rotationally symmetric.

## Theorem

Let $U,\Gamma,\mathbf B,p,s$ be an
[equilibrium with nested flux surfaces](AnalyticRigidity.md#equilibria-with-nested-flux-surfaces).
Put $V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$. Suppose that
$\mathbf B$ is real analytic on $U$ and $s$ is real analytic on $V$. Let
$I\subset J$ be a nonempty open interval such that $S_t$ is
[quasisymmetric](AnalyticRigidity.md#quasisymmetric-surfaces) for every
$t\in I$. Then

1. $S_t$ is quasisymmetric for every $t\in J$,
2. the axis $\Gamma$ is a circle, with centre $o$, unit normal $e$ and radius
   $r>0$,
3. every [rotation](Rigidity.md#the-rotation) $T_v$ about the line
   $o+\mathbb Re$ maps $U$ onto itself, satisfies
   $\mathbf B(T_vx)=Q_v\mathbf B(x)$ on $U$, and maps each $S_t$, $t\in J$,
   onto itself.

The interval may be all of $J$. In Lean it is a set $I\subset J$ that is
open, nonempty and order connected
([`IsBandInterval`](../QS/Defs/RegularBand.lean)). On each surface of $I$
the Boozer angles, the coprime integers and the periodic profile are chosen
separately, and constant profiles are allowed.

## Proof

Every $t_0\in I$ is an accumulation point of labels of quasisymmetric
surfaces. So this is a special case of
[rigidity from accumulating surfaces](AnalyticRigidity.md). The implication
is
[`QS.AnalyticIntervalRigidity_of`](../QS/Proofs/AnalyticIntervalReduction.lean).

## Witness

The [Lean witness](../QS/Statements/AnalyticIntervalRigidity_witness.lean)
uses the [varying-pressure example](AnalyticRigidity.md#witness) for every
real $p_0$. Its label is a polynomial and its field a rational function
without poles on $U$, so both are analytic. The hypotheses hold with
$I=J=(0,1/4)$, and $\nabla p\ne0$ off the axis.
