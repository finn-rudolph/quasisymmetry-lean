# Translating one joint family

[Lean statement](../QS/Statements/FamilyTranslation.lean) ·
[Proof](../QS/Proofs/FamilyTranslation.lean) ·
[Example](../QS/Proofs/FamilyTranslation_witness.lean) ·
[Proof guide](../PROOF.md)

Any primitive integer direction in one smooth family of joint charts
defines a free circle action. Its generator $Z$ is useful even when
translation changes the field strength.

## Setting

Let $V,B,p,s,I$ be a [regular band](JointBoozerAtlas.md#setting).
Write $S_t=\{x\in V:s(x)=t\}$, $V_E=\{x\in V:s(x)\in E\}$ and
$F=|B|^2$. A band interval $E$ is a nonempty open subinterval of $I$,
possibly $I$ itself. Fix a smooth [joint family](JointBoozerAtlas.md#setting)
$X_t$ on all of $I$ and coprime integers $M,N$. Put $k=(N,M)$ in the
ordered angles $(\theta,\phi)$.

A **translation** in this family by $k$ is a
[smooth free circle action](RegularAngularAction.md#theorem) $\Phi$ on $V$
with smooth nowhere zero generator $Z$, of least period $2\pi$ at every
point, satisfying for all $t\in I$, $u\in\mathbb R^2$ and $v\in\mathbb R$

$$
 Z(X_t(u))=DX_t(u)k,\qquad \Phi_v(X_t(u))=X_t(u+vk).
$$

The pair need have no relation to the strength. No quasisymmetry is required.

## Theorem

There exists such a translation. For **every** such translation, put $Y=B/F$.
For all $x\in V$ and $v\in\mathbb R$,

$$
 \begin{gathered}
 s(\Phi_v x)=s(x),\quad Ds(x)Z(x)=0,\\
 D\Phi_v(x)Y(x)=Y(\Phi_v x),\quad
 \det D\Phi_v(x)=\frac{F(x)}{F(\Phi_v x)}.
\end{gathered}
$$

For each translation there are smooth real functions $A,w$ on $I$ such that

$$
 B\cdot Z=A\circ s,\qquad B\times Z=(w\circ s)\nabla s
 \quad\text{on }V,\qquad A(t)^2+w(t)^2>0\quad(t\in I).
$$

## Witness

Use the [resonant band](JointBoozerAtlas.md#witness) with $p=p_0$
for every real $p_0$. Here $q=x_1^2+x_2^2$, $s=(q-1)^2+q x_3^2$,
$I=(0,1/4)$, $V=\{s\in I\}$ and $B=(-x_2,x_1,0)/q$.
There is one joint family on $I$ in which translation by $(0,1)$ is
positive rotation about the vertical axis through the origin, with
generator $e_z\times x$. In this family each surface has a nonconstant
$2\pi$-periodic strength profile in $\theta$ alone.
