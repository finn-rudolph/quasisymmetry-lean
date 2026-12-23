# Fixed nonzero modes at a nonzero pairing

[Lean statement](../QS/Statements/IsodynamicJoinFixedModes.lean) ·
[Proof](../QS/Proofs/IsodynamicJoinFixedModes.lean) ·
[Example](../QS/Proofs/IsodynamicJoinFixedModes_witness.lean) ·
[Proof guide](../PROOF.md)

For a fixed nonzero azimuthal frequency, the five quantities below
satisfy a bound on either side of the join. The dependence of the
constants on the frequency is important.

Use the [common setting and isodynamic join condition](IsodynamicZeroPairingJoin.md#common-setting).
Suppose $A(t_0)\ne0$. Let $c$ be the value of $\Psi$ on $S$ and take
any [adapted reference](IsodynamicJoinInputs.md#reference-and-variables).
Use its variables $y,d,u,e_v=Pd,h$ and the
[closed slabs and departure supremum](IsodynamicJoinInputs.md#slabs-and-bounds).
For a scalar $g$ on $U$ set

$$
 g_n(x)=\frac{1}{2\pi}\int_0^{2\pi}g(Q_\phi x)\exp(-in\phi)\,d\phi .
$$

Here $i^2=-1$ and the rotations are the spatial rotations of the
reference. The absolute value of a coefficient is the complex modulus.

There exists $r_0>0$ such that for each $0<r\le r_0$ we have
$C_r\subseteq U$ and the following bound on either side. For each
fixed $n\in\mathbb Z\setminus\{0\}$ and each real $\tau>0$ there
exist $C>0$ and $\epsilon_0>0$ such that for $0<\epsilon\le\epsilon_0$
and every $x\in D_\epsilon$,

$$
 |y_n(x)|+|d_n(x)|+|u_n(x)|+|(e_v)_n(x)|+|h_n(x)|
 \le C F_\epsilon^{3/2-\tau}.
$$

When $F_\epsilon=0$ all five modes vanish. The constants may depend on
the radius and side. No uniformity over frequencies or assumption of
finite transverse order, shear or nonresonance is required.

## Witness

Take the [nonzero-pairing collar](IsodynamicNonzeroPairingJoin.md#witness).
Here $t_0=c=0$, $A=a=1$, $\Psi=s$ and $|B|^2=1$ on $S$.
One can use $\alpha=1$ on a rotation-invariant neighbourhood of the join.
