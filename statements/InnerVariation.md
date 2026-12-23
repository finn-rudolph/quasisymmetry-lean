# Variation of strength near the axis

[Lean statement](../QS/Statements/InnerVariation.lean) ·
[Proof](../QS/Proofs/InnerVariation.lean) ·
[Example](../QS/Proofs/InnerVariation_witness.lean) ·
[Proof guide](../PROOF.md)

The strength varies on all sufficiently small enclosing surfaces.
The proof uses the field and the label before making any choice of
angles.

**Theorem.** Let $U$ be open in Euclidean three-space. Let $B$ be a smooth
nowhere-zero field and $p$ a smooth real function on $U$ with

$$
 \operatorname{div}B=0,\qquad (\operatorname{curl}B)\times B=\nabla p.
$$

Take a magnetic axis $\Gamma$ and a regular flux label $s$ as in the
[axis and label conditions of `QS.Rigidity`](Rigidity.md#quasisymmetric-fillings).
Thus $\Gamma$ is an embedded periodic orbit of $B$ and the label includes
the compact enclosing neighbourhood and shrinking conditions. Put
$V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$.
Suppose $p$ is constant on each $S_t$, $t\in J$. No solid parametrization,
angles or phase condition is required.

Then there exists $t_0\in J$ such that for every $t\in J$ with $t\le t_0$
there are $x,y\in S_t$ with $|B(x)|\ne |B(y)|$.

## Witness

For every $p_0\in\mathbb R$ the [example](FillingBand.md#witness)
satisfies these hypotheses, including constant pressure on each surface, and has
$\nabla p\ne0$ everywhere off the axis in $U$.
