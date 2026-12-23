# Continuation of a rotation across constant-strength levels

[Lean statement](../QS/Statements/IsodynamicContinuation.lean) ·
[Proof](../QS/Proofs/IsodynamicContinuation.lean) ·
[Example](../QS/Proofs/IsodynamicContinuation_witness.lean) ·
[Proof guide](../PROOF.md)

A rotation symmetry on an open interval persists through the entire
connected band. Unlike [propagation on an angular band](PropagateRotation.md),
this statement allows isodynamic surfaces, including intervals of them.

**Theorem.** Let $V,B,p,s,I$ be a
[regular band](JointBoozerAtlas.md#setting). Thus $V$ is open, $B$ is
nowhere zero, $I=s(V)$ is a nonempty open interval, and the pressure
is constant on each compact connected regular surface
$S_t=\{x\in V:s(x)=t\}$, $t\in I$. Assume that $B$ is
[quasisymmetric](Rigidity.md#quasisymmetric-fillings) on each
$S_t$. The Boozer angles, coprime pair and smooth periodic profile can
be chosen separately on each surface. An *isodynamic* surface is one on
which $|B|$ is constant. Such surfaces are allowed without restriction
on their set of labels.

Fix $o\in\mathbb R^3$ and a unit vector $e$. Use the
[rotations](Rigidity.md#the-rotation) $T_v$ about $o+\mathbb R e$
and their linear parts $Q_v$. Take a nonempty open interval $D\subseteq I$
and put $V_D=\{x\in V:s(x)\in D\}$. Suppose that for every real $v$,

$$
 T_v(V_D)=V_D,\qquad B(T_v x)=Q_v B(x)\quad(x\in V_D),\qquad
 T_v(S_t)=S_t\quad(t\in D).
$$

Then for the same $o,e$ and every real $v$,

$$
 T_v(V)=V,\qquad B(T_v x)=Q_v B(x)\quad(x\in V),\qquad
 T_v(S_t)=S_t\quad(t\in I).
$$

The initial interval may itself consist entirely of isodynamic surfaces.

## Witness

Use the [resonant example](AngularRigidity.md#witnesses).
With $q=R^2$, $s=(q-1)^2+qz^2$, take $V=\{0<s<1/4\}$,
$B=e_\varphi/R$ and any constant pressure $p_0$. These data give the
regular band $I=(0,1/4)$ with quasisymmetry on every surface. The initial
symmetry holds for $o=0$, $e=e_z$ and the interior interval
$D=(1/16,3/16)$. On every surface there is a primitive representation
with pair $(1,0)$ and $X_\phi=q(X)B(X)$. Thus the field lines close with
the strength constant along each line and varying across the surface.
