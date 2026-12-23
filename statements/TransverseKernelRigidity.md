# Periodic rigidity for the transverse kernel

[Lean statement](../QS/Statements/TransverseKernelRigidity.lean) ·
[Proof](../QS/Proofs/TransverseKernelRigidity.lean) ·
[Example](../QS/Proofs/TransverseKernelRigidity_witness.lean) ·
[Proof guide](../PROOF.md)

In the transverse case, the disk equations determine the free binormal
coefficient algebraically. Periodicity of curvature, torsion and tilt
then rules out every solution with varying curvature or torsion.

## Theorem

Use the [rank-one disk recurrence](RankOneDisk.md) in gauge V. Thus $h=0,b=1$,
$a_3=d_3=H_{31}=0$, $H_{40}\ge0$, with $H_{50}=0$ if $H_{40}=0$.
Take any one set of real constants in that recurrence. Let
$k>0,\tau,s$ be smooth real functions on $\mathbb R$ with a common
positive period. Assume the tilt equation and the vanishing of the
six rows after the algebraic solves,

$$
 R_{20}=R_{32}=R_{30}=R_{43}=R_{42}=R_{40}=0 .
$$

Then $k$ and $\tau$ are constant. No spatial closure is required here.

### Relation to the four reduced equations

Write $K=k^2$, $X=-s$, $p=Dk/k+X$, $T=\tau-I+1/K$, $G=p^2+T^2$.
Then $DX=X^2+2T/K-1/K^2$. In the order displayed above the first
four equations yield [four differential combinations](../QS/Proofs/TransverseInvCorrect.lean)
on arcs with $G>0$. Write $b_{20}=e/4$, $b_{11}=j/3$,
$D_4=H_{40}-d_3^2/8$ and $E_P=P(3-2b_{20})/4$. The additions to the
four weight components of orders $4,5,4,7$ are respectively

$$
 0,\quad 0,\quad 6K D_4+2E_P,\quad
 -12K^2XD_4/5-2K(X+2p)E_P/5 .
$$

The analysis at bounded poles also uses $R_{42}$ and $R_{40}$.

On a moving arc with $G>0$ the algebraicity argument concerns the
state over $\mathbb C(k)$. On an open $G=0$ arc the tilt equation
gives $D^2k=k^{-3}$. Both enter the affine or repeated-root cubic
law for $(DK)^2$ as a function of $K$ on components of $DK\ne0$.
The proof uses periodicity and the separate constant-curvature argument.
There is no analyticity assumption on the field or on the inputs.

## Witnesses

The vertical primitive of [RankOneDisk](RankOneDisk.md#witnesses) gives periodic
data with $G=1/4$ and positive $D_4$. For the separate zero-state
calculation take $k=\sqrt{1+l^2}, s=l/(1+l^2), \tau=-1/(1+l^2)$,
$I=P=P_1=A_1=0$, $e=2,j=0$, $H_{22}=1/2$ and all other higher
coefficients zero. This nonperiodic example satisfies the tilt equation
and $G=0$ everywhere. It has $Dk>0$ on $l>0$, $R_{20}=R_{32}=0$
and $R_{30}=2/K$. Thus the lower equations alone allow nonconstant curvature.
