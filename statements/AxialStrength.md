# Strength on the magnetic axis

[Lean statement](../QS/Statements/AxialStrength.lean) ·
[Proof](../QS/Proofs/AxialStrength.lean) ·
[Example](../QS/Proofs/AxialStrength_witness.lean) ·
[Proof guide](../PROOF.md)

Force balance relates the transverse gradient of the squared strength on
the axis to the curvature vector of the axis. The result also controls
the pairing of the field and the action generator on nearby tori.

## Theorem

Take any [angular filling](AngularRigidity.md#angular-fillings)
$(U,\Gamma,B,p,s,I)$. On $V=U\setminus\Gamma$ let
$\Phi,K,\Psi,A,a$ be any [regular angular action data](RegularAngularAction.md#theorem).
In particular $B\cdot K=A(s)$ on $V$. No limit of the action or of the
label on $\Gamma$ is assumed.

Write $F=|B|^2$, $T=B/|B|$ and $c=DT\,T$ for the curvature vector
of a field line in arclength. At a curved point $\kappa=|c|>0$ and the
principal normal is $N_f=c/\kappa$.

There are constants $F_0>0$ and $p_0$ such that everywhere on $\Gamma$

$$
 F=F_0,\qquad p=p_0,\qquad dp=0,\qquad \nabla F=2F_0 c .
$$

The pressure differential vanishes in all spatial directions. There is
at least one curved point on $\Gamma$. Call these conclusions the axial
strength data at $F_0$.

Moreover, there is $t_*\in I$ such that $A(t)\ne0$ for every
$t\in I$ with $t<t_*$. This assertion concerns whole tori at the inner end
of the interval.

## Witnesses

Take both [fillings](AngularRigidity.md#witnesses) with arbitrary
pressure constant $p_0$ and the [actions](AngularDefect.md#witnesses)
restricted to $V$. Rotation about the vertical axis has pairing $1$.
For the resonant field take $\Psi=0$, $a=0$ and constant pressure. For
the other take $\Psi=-s$, $a=-1$ and $p=p_0-10s$ with $dp$ nowhere zero on
$V$. Both have $F_0=1$ and the curvature vector at every point $x$ of
the unit circle is $-x$.
