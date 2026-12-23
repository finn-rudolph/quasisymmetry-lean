# Continuation at a varying surface

[Lean statement](../QS/Statements/VaryingFrontier.lean) ·
[Proof](../QS/Proofs/VaryingFrontier.lean) ·
[Example](../QS/Proofs/VaryingFrontier_witness.lean) ·
[Proof guide](../PROOF.md)

At a possible endpoint of the interval of rotation symmetry, first
ask whether the squared strength varies on that surface. The notation
also applies to the [finite-order](FiniteOrderFrontier.md) and
[flat](FlatFrontier.md) cases.

## Common setting

Take a [regular band and a translation](FamilyTranslation.md#setting)
$(\Phi,Z)$ by $(N,M)$ in one smooth joint family $X_t$ over $I$.
Each $S_t$ is [quasisymmetric](Rigidity.md#quasisymmetric-fillings).
Its chart, coprime pair and smooth periodic profile can be chosen separately
on each surface. The profile may be constant.

Fix $o\in\mathbb R^3$, a unit $e$, $R(x)=e\times(x-o)$ and $t_0\in I$.
Assume one of the following holds.

* $Z=R$ on every $S_t$ with $t\in I$ and $t<t_0$.
* $Z=R$ on every $S_t$ with $t\in I$ and $t>t_0$.

For $j\ge 0$ put

$$
 f_j(u)=\left.\frac{d^j}{dt^j}|B(X_t(u))|^2\right|_{t=t_0},
 \qquad u\in\mathbb R^2.
$$

Order zero is the value. The strength jet through $n$ is a **flux jet**
if each $f_j$ for $0\le j\le n$ is independent of $u$.
**Continuation** means there exists a nonempty open interval
$t_0\in E\subseteq I$ such that $Z=R$ everywhere on $S_t$ for every
$t\in E$. It concerns the same oriented generator in the given family.

## Theorem

In this setting, if $f_0$ is nonconstant, continuation holds.

## Witness

Use the [resonant band](FamilyTranslation.md#witness) at any constant
pressure with $o=0$ and $e=e_z$. In a single family with translation
by $(0,1)$ given by positive vertical rotation, every $t_0\in I$ satisfies
the hypotheses, with agreement on both sides and $f_0$ nonconstant.
