# Extension of the action across the axis

[Lean statement](../QS/Statements/CoreActionExtension.lean) ·
[Proof](../QS/Proofs/CoreActionExtension.lean) ·
[Example](../QS/Proofs/CoreActionExtension_witness.lean) ·
[Proof guide](../PROOF.md)

After one choice of orientation, the action extends smoothly through the
magnetic axis. The axis becomes a single orbit, with a transverse disk
on which one can study the primitive $\Psi$.

## Theorem

Take any [angular filling](AngularRigidity.md#angular-fillings) and any
[regular action data](RegularAngularAction.md#theorem)
$(\Phi^*,K^*,\Psi^*,A^*,a^*)$ on $V=U\setminus\Gamma$.

There is a single sign $\epsilon\in\{1,-1\}$ and there are smooth
$\Phi,K,\Psi$ on the solid (with all real times for $\Phi$) such that
on $V$, for every $v\in\mathbb R$,

$$
 \Phi_v=\Phi^*_{\epsilon v},\qquad K=\epsilon K^*,\qquad
 \Psi=\epsilon\Psi^* .
$$

Set $A=\epsilon A^*$ and $a=\epsilon a^*$ on $I$. The resulting objects
have the core data and the local product properties below for some real
$F_0,A_0,\Psi_0$. Write $A(x)$ also for the spatial pairing $B(x)\cdot K(x)$,
equal to $A(s(x))$ on $V$. No value of $s$ or $a$ on the axis is required.

## Core data

* On $V$ the new data satisfy the [regular action conditions](RegularAngularAction.md#theorem).
  On $U$ the action is free with generator $K$ and least period $2\pi$,
  and $\nabla\Psi=B\times K$. Call these conditions an **extended angular
  action**. They include smoothness of the action, generator and primitive
  across the axis.
* On all of $U$, for every $v$, the action preserves $F=|B|^2$, pushes
  $B$ to itself and has spatial Jacobian determinant one. Also
  $[K,B]=0$ and $\operatorname{div}K=0$, where $[K,B]=DB\,K-DK\,B$.
* The [axial strength data](AxialStrength.md#theorem) hold at $F_0$.
  Curvature is positive at **every** point of $\Gamma$. The axis is one
  orbit of the action and on it
  $$
    B\cdot K=A_0>0,\qquad K=(A_0/F_0)B,\qquad
    \Psi=\Psi_0,\qquad d\Psi=0 .
  $$

## Local product and one turn

For an action $\Phi$ on $U$, an **orbit product** based at $x\in U$
is a smooth parametrization $X:\mathbb R\times D\to W$ of an open
neighborhood $W\subset U$ of that orbit, where $D$ is the open unit disk
in $\mathbb R^2$. It has invertible differential everywhere, is onto $W$,
and satisfies

$$
 \begin{gathered}
 X(0,0)=x,\quad X(v+t,z)=\Phi_t(X(v,z)),\\
 X(v,z)=X(w,y)\ \Longleftrightarrow\
 z=y\ \text{and}\ v-w\in 2\pi\mathbb Z .
\end{gathered}
$$

The section is $X(0,D)$.

At each $x\in\Gamma$ there is such a product with $A>0$ on $W$ and a
smooth real $\rho$ on $W$ with

$$
 d\Psi=A\,d\rho,\qquad \rho|_\Gamma=0,\qquad d\rho|_\Gamma=0.
$$

The normalized field $K/A$ is smooth there. Its trajectory from
$y\in W$ is $t\mapsto\Phi_{t/A(y)}y$ and has least positive period
$2\pi A(y)$. Thus one positive turn takes a smooth time, including on the
axis. In this product each orbit winds once along the core oriented by
$B$, since $v$ advances by $2\pi$ while $z$ stays fixed and the central
orbit traverses $\Gamma$ once in that direction. This longitude count
does not prescribe a marking of the supplied angle charts.

## Witness

Use the varying-pressure [example](AngularRigidity.md#witnesses)
with arbitrary $p_0$, replacing its regular label by $s^2$ on $V$, with
interval $(0,1/16)$. Keep $p=p_0-10s$. Take the input action to be
rotation by $-v$ about the positive vertical axis, $K^*(x)=-e_z\times x$,
$\Psi^*=s+C$ for any real $C$, $A^*=-1$ and
$a^*(t)=1/(2\sqrt t)$. These are regular action data with unbounded speed
coefficient at the inner end. Reversal gives an extended angular action
with the core data and products above for $F_0=A_0=1,\ \Psi_0=-C$,
rotation by $v$ and primitive $-s-C$.
