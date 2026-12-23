# Smooth joint Boozer charts and the primitive line

[Lean statement](../QS/Statements/JointBoozerAtlas.lean) ·
[Proof](../QS/Proofs/JointBoozerAtlas.lean) ·
[Example](../QS/Proofs/JointBoozerAtlas_witness.lean) ·
[Proof guide](../PROOF.md)

On a regular band, charts given separately on each torus can be chosen
to vary smoothly near any one of them. When the strength varies on
every torus, the primitive phase is fixed up to sign in a continuously
transported marking.

## Setting

Use the Euclidean conventions, joint charts and primitive representations of
[an angular filling](AngularRigidity.md#angular-fillings). A **regular band** has an open
domain $V\subset\mathbb R^3$, a smooth nowhere vanishing magnetic field $B$,
and smooth real functions $p,s$ on $V$ satisfying

$$
 \operatorname{div} B=0,\qquad
 (\operatorname{curl} B)\times B=\nabla p,\qquad
 \nabla s\ne0,\qquad B\cdot\nabla s=0.
$$

The image $I=s(V)$ is a nonempty open interval, possibly unbounded.
Every full level $S_t=\{x\in V:s(x)=t\}$, $t\in I$, is compact and connected
and carries a single value of $p$. Pressure can be constant throughout.
No axis or behavior at an end of $I$ is prescribed.

Assume each $S_t$ admits a joint chart. Thus these are embedded tori with
$C^1$ parametrizations $X$ from $\mathbb R^2$ onto $S_t$, with independent
partials everywhere and exact identifications by $(2\pi\mathbb Z)^2$.
In each chart the two forms

$$
 b(w)=B\cdot w,\qquad
 c(w)=\frac{\nabla s\cdot(B\times w)}{|\nabla s|^2},\qquad w\in TS_t,
$$

have constant coefficients. Call the band **angular** if on every $S_t$
some joint chart gives a primitive representation of the strength,

$$
 |B(X(\theta,\phi))|=f(M\theta-N\phi).
$$

Here $M,N$ are coprime integers and $f$ is nonconstant and $2\pi$-periodic.
All choices may depend on $t$ independently. Smaller waveform periods and
closed magnetic lines are allowed.

A smooth family of joint charts on a nonempty open subinterval $D\subseteq I$
is a smooth map $(t,u)\mapsto X_t(u)$ on $D\times\mathbb R^2$ giving a joint
chart of $S_t$ for every $t\in D$. The ordered cycles of the two angles
specify the marking. In a smooth family these cycles are transported
continuously.

## Theorem

1. Every $t_0\in I$ belongs to an open subinterval carrying a smooth family
   of joint charts.
2. For any two joint charts of the same leaf there are $L\in GL(2,\mathbb Z)$
   and $d\in\mathbb R^2$ with $Y(u)=X(Lu+d)$ for every $u$.
   For two smooth families on the same $D$, a single $L$ works throughout
   $D$. Near each $t_0\in D$ one can choose a smooth translation $d(t)$
   with $Y_t(u)=X_t(Lu+d(t))$. The matrix acts on column vectors and may
   have either determinant sign. Keeping the marking fixes $L$ to the identity.
3. Suppose in addition that the band is angular. In **any** smooth family on
   **any** such $D$, there is one pair $(M,N)$ giving a primitive representation
   in $X_t$ for every $t\in D$, with a possibly different waveform on each
   leaf. Every primitive pair in any of these $X_t$ is $(M,N)$ or $(-M,-N)$.
   Thus the primitive line is locally constant in transported markings.

## Witness

Use the [resonant filling](AngularRigidity.md#witnesses) with
$V=U\setminus\Gamma$, $B=e_\varphi/R$ and arbitrary constant $p_0$.
This angular regular band admits a smooth family $X_t$ on all of $I$.
For each $t$ there is one waveform $f_t$ such that for every integer $m$
the chart $(\theta,\phi)\mapsto X_t(\theta-m\phi,\phi)$ gives a primitive
representation with pair $(1,m)$ and waveform $f_t$. In particular,
independent choices of marking can change the pair even on closed-line tori.
