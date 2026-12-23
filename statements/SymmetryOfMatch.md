# Agreement of generators implies rotation symmetry

[Lean statement](../QS/Statements/SymmetryOfMatch.lean) ·
[Proof](../QS/Proofs/SymmetryOfMatch.lean) ·
[Example](../QS/Proofs/SymmetryOfMatch_witness.lean) ·
[Proof guide](../PROOF.md)

The pointwise equality of a translation generator and a rotation
generator gives the finite symmetry statements for every angle.

On a [regular band with a translation](FamilyTranslation.md#setting)
$(\Phi,Z)$ fix $o$ and a unit $e$, and let $T_v,Q_v,R$ be as in
[RotationIsTranslation](RotationIsTranslation.md). Suppose $E$ is a band interval and
$Z=R$ at every point of every $S_t$ for $t\in E$.

Then for all real $v$,

$$
 T_v(V_E)=V_E,\qquad B(T_vx)=Q_v B(x)\quad(x\in V_E),\qquad
 T_v(S_t)=S_t\quad(t\in E).
$$

Moreover $\Phi_v x=T_v x$ for every $x\in V_E$ and every real $v$.

## Witness

On the [resonant band](FamilyTranslation.md#witness) with arbitrary
constant pressure, use its translation by $(0,1)$, $o=0$, $e=e_z$ and
$E=(1/16,3/16)$. The match holds on this interior interval even though
$B\times Z$ vanishes everywhere on the band.
