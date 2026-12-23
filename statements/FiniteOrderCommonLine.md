# Persistence of the translation line

[Lean statement](../QS/Statements/FiniteOrderCommonLine.lean) ·
[Proof](../QS/Proofs/FiniteOrderCommonLine.lean) ·
[Example](../QS/Proofs/FiniteOrderCommonLine_witness.lean) ·
[Proof guide](../PROOF.md)

When the first nonconstant transverse derivative has finite order,
the same angle direction preserves strength on both sides of the
joining surface.

Assume the [finite-order hypotheses](FiniteOrderFrontier.md) with the match
$Z=R$ given below $t_0$. Thus $f_0$ is constant but some $f_j$ is
nonconstant in the [given family](VaryingFrontier.md#common-setting).

There exists $\delta>0$ with $(t_0-\delta,t_0+\delta)\subseteq I$ such
that each $S_t$ with $0<|t-t_0|<\delta$ has nonconstant strength, and

$$
 F(\Phi_v x)=F(x)
 \quad(x\in V,\ |s(x)-t_0|<\delta,\ v\in\mathbb R).
$$

Moreover $Z-R$ and all its ambient derivatives vanish on $S_{t_0}$.

## Witness

Take the [zero-pairing vacuum collar](FiniteOrderFrontier.md#witness).
The match holds below zero, the squared strength is one at zero and the
first transverse derivative varies there.
