# Continuation through a torus of zero pairing

[Lean statement](../QS/Statements/ZeroPairingJoin.lean) ·
[Proof](../QS/Proofs/ZeroPairingJoin.lean) ·
[Example](../QS/Proofs/ZeroPairingJoin_witness.lean) ·
[Proof guide](../PROOF.md)

At zero pairing, agreement to every order on the torus suffices.
The conclusion holds on a full collar on both sides, even if the
pairing has a zero of infinite order.

## Theorem

Take an [angular regular band](JointBoozerAtlas.md#setting) on an open
set $V\subset\mathbb R^3$, with field $B$, pressure $p$, label $s$,
interval $I=s(V)$ and full tori $S_t=\{x\in V:s(x)=t\}$. Give it any
[action](RegularAngularAction.md#theorem) with data
$(\Phi,K,\Psi,A,a)$. In particular

$$
 B\cdot K=A(s),\qquad B\times K=\nabla\Psi=a(s)\nabla s.
$$

Fix $o\in\mathbb R^3$ and a unit vector $e$. Write
$R_{o,e}(x)=e\times(x-o)$ for the generator of right-handed rotation
at unit angular speed about $o+\mathbb R e$.

Let $D\subseteq I$ be a nonempty open interval and let $t_0\in D$.
Suppose $A(t_0)=0$ and $K-R_{o,e}$ is **flat on $S_{t_0}$**. This means

$$
 D^m(K-R_{o,e})(x)=0\qquad (x\in S_{t_0},\ m=0,1,2,\ldots)
$$

for the full spatial derivatives, including the value at order zero.
No agreement on either side is assumed.

Then there is an open interval $E$ with $t_0\in E\subseteq D$ such that

$$
 K(x)=R_{o,e}(x)\qquad(t\in E,\ x\in S_t).
$$

Thus one collar contains the whole joining torus and full tori on
both sides. The action conditions imply $a(t_0)\ne0$. There is no
restriction on the order of the zero of $A$ or on its other zeros.
Pressure may be constant throughout, and no current profile is assumed.

## Witness

Take the [poloidal band](RegularAngularAction.md#witness) with
$V=U\setminus\Gamma$, $D=I=(0,1/4)$ and $p=p_0-10s$ for any real $p_0$.
The pressure gradient is nowhere zero on $V$. With the positive vertical
rotation, $\Psi=-s$, $A=0$ and $a=-1$, every $t_0\in I$ gives a joining
torus. The generator is $e_z\times x$, so the flatness condition holds
for $(o,e)=(0,e_z)$ on each such torus.
