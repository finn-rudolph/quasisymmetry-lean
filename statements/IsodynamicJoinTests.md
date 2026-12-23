# Four tests for the high modes

[Lean statement](../QS/Statements/IsodynamicJoinTests.lean) ·
[Proof](../QS/Proofs/IsodynamicJoinTests.lean) ·
[Example](../QS/Proofs/IsodynamicJoinTests_witness.lean) ·
[Proof guide](../PROOF.md)

Four scalar functions control the high azimuthal modes. At each point
on the join, some finite derivative of each function is nonzero. The
directions of differentiation can vary from one test to another.

## Hypotheses

Take the [common setting](IsodynamicZeroPairingJoin.md#common-setting)
through flatness. No primitive representations off the joining leaf are
required for these tests. Require $a(t_0)\ne0$ and a joint chart $Y$ on
$S$ with integers $M,N$ such that, writing $k_0=(N,M)$,

$$
 K(Y(u))=DY(u)k_0,\qquad \Phi_v(Y(u))=Y(u+vk_0)
 \quad(u\in\mathbb R^2,\ v\in\mathbb R).
$$

Let $\Psi=c$ on $S$. Use an
[adapted reference and its frame](IsodynamicJoinInputs.md#reference-and-variables)
with $\alpha(c)\ne0$. At every point of $S$ require $\Psi,\psi$ to have
identical spatial derivatives of all orders, including their values,
and likewise $B,B_*$.

Put $\Lambda=b^2(1+\eta)$. Fix an integer $j\ge1$ such that $X^i\Lambda$
is constant on $S$ for every $0\le i<j$ and $X^j\Lambda$ is nonconstant
there. Here $X^i$ denotes repeated differentiation along $X$.
In particular the strength is constant on $S$.

## Test functions

Use real scalar functions of the reference. Write

$$
 \begin{aligned}
 k&=N\cdot DT[T], & q&=N\cdot DT[N],& t&=T\rho/\rho,\\
 z&=N\rho/\rho, & g&=Tb/b, & m&=X\omega-\ell k\omega,\\
 \beta&=k-\eta z,& H&=\rho(g-\eta t),& B_0&=-\rho^{-2},\\
 c_0&=-\ell,& f&=-\ell(1+\eta),& p_d&=-2\omega z,\\
 p_u&=2\eta t,& j_d&=\ell q,& j_u&=XL+\ell k L .
\end{aligned}
$$

Define the pivots and auxiliary quantities by

$$
 \begin{aligned}
 J&=(-b\rho)\beta f,& \gamma&=A_* H c_0,\\
 \Delta&=\beta J-\gamma^2 B_0,& I'&=(-\ell\rho)B_0,\\
 M_0&=(-b\rho)(-m-j_uB_0),& V_1&=B_0 j_u+p_d f-m,\\
 C&=B_0 j_d-T(c_0 B_0)+p_u c_0 B_0,\\
 C_y&=-T(f B_0)-(Tf+f p_u)B_0,& C_e&=M_0 c_0-(f p_d+m)-m .
\end{aligned}
$$

The fast quadratic is

$$
 \begin{aligned}
 x_f&=JC+HA_* V_1 c_0 B_0+C_y\beta+C_e\gamma B_0,\\
 z_f&=JV_1+HA_* C f+C_y\gamma+C_e J,\\
 Q&=J x_f^2-\beta B_0 z_f^2 .
 \end{aligned}
$$

For the slow test put $d_1=\gamma A_* H$, $d_2=-\beta A_* H$ and

$$
 \begin{aligned}
 a_s &= C d_1+V_1 d_2+p_u\Delta,\\
 b_s &= A_*(V_1 c_0 B_0 d_1+C f d_2+(V_1-m)\Delta),\\
 i_s &= I'\Delta,\qquad t_s=p_u\Delta,\qquad m_s=-A_* m\Delta .
 \end{aligned}
$$

Obtain $q_1,q_2,q_3$ from $q_0=(J,H,0,0)$ by applying successively

$$
 (s,w,u,r)\longmapsto
 (\Delta Ts+s a_s+w b_s,\ \Delta Tw+w t_s,\
  \Delta Tu+s i_s+r m_s,\ \Delta Tr+w i_s).
$$

For two such rows $p,q$ use component subscripts to define

$$
 \begin{aligned}
 L(p,q)&=p_u(Jq_w-Hq_s)-q_u(Jp_w-Hp_s),\\
 D(p,q)&=J(p_u q_r-q_u p_r),\\
 O&=L(q_1,q_2)D(q_1,q_3)-D(q_1,q_2)L(q_1,q_3).
 \end{aligned}
$$

Here $p_u$ in the last display means the third entry of the row $p$.

## Theorem

At every $x\in S$, each of $J,\Delta,Q,O$ has a nonzero derivative
there along some finite word in $T,X$. The word may depend on the
point and on the function. The empty word tests the value itself.

## Witness

Use the [nonzero-pairing vacuum collar](IsodynamicNonzeroPairingJoin.md#witness).
Here $t_0=c=0$, $A=a=1$, $\Psi=s$, $K=R$, $p=0$, and $|B|^2=1$ on $S$.
Take $\alpha=1$ and the chart on $S$ with $M=1,N=0$.
Rotation invariance gives $\psi=\Psi$ and $B_*=B$ near $S$.
Since $X\psi=1$, the displayed normal derivative in the
[collar construction](IsodynamicZeroPairingJoin.md#a-pair-of-vacuum-collars)
gives $j=1$.
