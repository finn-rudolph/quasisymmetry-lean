# Angular filling on a strict inner sublevel

[Lean statement](../QS/Statements/InnerFilling.lean) ·
[Proof](../QS/Proofs/InnerFilling.lean) ·
[Example](../QS/Proofs/InnerFilling_witness.lean) ·
[Proof guide](../PROOF.md)

Restricting to the levels below a cutoff gives an open solid torus
with the same axis. If strength varies on these levels, this is the
domain on which [angular rigidity](AngularRigidity.md) applies.

**Theorem.** Let $U,\Gamma,B,p,s$ be a
[quasisymmetric filling](Rigidity.md#quasisymmetric-fillings). Write
$V=U\setminus\Gamma$, $J=s(V)$ and $S_t=\{x\in V:s(x)=t\}$. Let $t_1\in J$
and suppose $|B|$ is nonconstant on $S_t$ for every $t\in J$ with $t<t_1$.
Set

$$
 U_1=\Gamma\cup\{x\in V:s(x)<t_1\},\qquad I_1=J\cap(-\infty,t_1).
$$

Then $U_1,\Gamma,B,p,s,I_1$, with the fields and label restricted to their
respective domains, form an [angular filling](AngularRigidity.md#angular-fillings).
In particular $U_1$ is a smooth open solid torus. The value of the strength
on $S_{t_1}$ is unrestricted.

## Proof of the restriction, including the topology of the inner solid

By [FillingBand](FillingBand.md), $J=(0,c)$ with $0<t_1<c$, and the punctured
filling is a regular band with leafwise pressure. Write
$D_t=\Gamma\cup\{x\in V:s(x)\le t\}$. The strict sublevel is open in $V$.
Each $D_a$ for $0<a<t_1$ contains a neighbourhood of $\Gamma$ and lies in
$U_1$, so $U_1$ is open.

On $V$ the smooth field $W=\nabla s/|\nabla s|^2$ increases $s$ at unit speed.
For $0<a<b<c$ the band $a\le s\le b$ in $V$ is compact. It is the closed
subset defined by these inequalities in the compact set
$D_b\setminus\operatorname{int}D_{a/2}\subset V$. Consequently the flow
$\Phi_\tau(x)$ of $W$ exists whenever $s(x)+\tau\in(0,c)$. Indeed the entire
label segment from $s(x)$ to $s(x)+\tau$ lies in such a compact band of
labels, so continuation of solutions in the corresponding compact subset
of $V$ precludes an earlier endpoint in either time direction. The flow
is smooth in time and initial point.

Choose a smooth nondecreasing function $\chi$ on $(0,t_1)$ equal to zero
near $0$ and one near $t_1$, for example by integrating a nonnegative smooth
bump of integral one supported in $(t_1/3,2t_1/3)$. Then

$$
 h(t)=t+(c-t_1)\chi(t)
$$

is a diffeomorphism $(0,t_1)\to(0,c)$ since $h'\ge1$ and its endpoint
limits are $0,c$. On $U_1\setminus\Gamma$ send $x$ to
$\Phi_{h(s(x))-s(x)}(x)$. This map takes the label to $h(s(x))$ and has
smooth inverse on $V$ given by the same formula with $h^{-1}$. Both maps
are the identity at small labels, hence on a punctured neighbourhood of
$\Gamma$ by the enclosure condition. Extending by the identity on $\Gamma$
gives a diffeomorphism $U_1\to U$. Composing the given solid parametrization
of $U$ with its inverse gives the required parametrization of $U_1$.

The magnetic axis and equilibrium restrict unchanged. The label on
$U_1\setminus\Gamma$ has image $I_1=(0,t_1)$. For every $t\in I_1$ both
$S_t$ and $D_t$ are unchanged. Any open neighbourhood of $\Gamma$ contains
some such $D_t$ by shrinking and the availability of arbitrarily small
positive labels. Each supplied periodic profile on $S_t$ must be nonconstant
because the chart covers $S_t$ and strength varies there. These are precisely
the remaining requirements of an angular filling.

## Witness

For the [varying-pressure example](FillingBand.md#witness), for every
$p_0\in\mathbb R$ the filling satisfies the hypotheses of [`QS.Rigidity`](Rigidity.md),
has $J=(0,1/4)$, and has varying strength on every surface. Thus every
$t_1\in(0,1/4)$ meets the cutoff hypothesis.
