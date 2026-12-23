# A rotation acts by a fixed translation

[Lean statement](../QS/Statements/RotationIsTranslation.lean) ·
[Proof](../QS/Proofs/RotationIsTranslation.lean) ·
[Example](../QS/Proofs/RotationIsTranslation_witness.lean) ·
[Proof guide](../PROOF.md)

In a smooth joint family, a spatial rotation preserving the field and
each flux surface has a single primitive integer direction on the band.

Let $V,B,p,s,I$ be a [regular band](JointBoozerAtlas.md#setting) and
$X_t$ any smooth joint family on $I$. Fix $o\in\mathbb R^3$ and a unit
vector $e$. Use [positive rotations](Rigidity.md#the-rotation) $T_v$ about
$o+\mathbb R e$, with linear part $Q_v$ and generator $R(x)=e\times(x-o)$.
Assume rotational symmetry on the band. This means that for all real $v$

$$
 T_v(V)=V,\qquad B(T_v x)=Q_v B(x)\quad(x\in V),\qquad
 T_v(S_t)=S_t\quad(t\in I).
$$

Then there are coprime integers $M,N$ such that $(T,R)$ is a
[translation](FamilyTranslation.md#setting) by $(N,M)$ in the given family
throughout $I$. In particular the action is free. The pair may depend on
the family.

## Witness

On the [resonant band](FamilyTranslation.md#witness) for every $p_0$,
take $o=0$ and $e=e_z$. There is a smooth joint family on the full
interval. The unit direction and all three symmetry conditions hold,
and on every surface in this family $\partial_\phi X_t=q(X_t)B(X_t)$.
