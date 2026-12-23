# Magnetic shear at a rotational join

[Lean statement](../QS/Statements/IsodynamicJoinShear.lean) ·
[Proof](../QS/Proofs/IsodynamicJoinShear.lean) ·
[Example](../QS/Proofs/IsodynamicJoinShear_witness.lean) ·
[Proof guide](../PROOF.md)

When the squared strength is angle-independent to second transverse
order at the join, the magnetic direction in joint angles has nonzero
shear there.

Use the [common frontier setting](VaryingFrontier.md#common-setting)
with the match given below $t_0$. Suppose the strength jet through
order **two** is a flux jet. Let $c_1(t),c_2(t)$ be the coefficients
of the [second joint form](JointBoozerAtlas.md#setting) on the ordered
coordinate vectors of $X_t$. Explicitly, at $y=X_t(0)$,

$$
 c_i(t)=\frac{\nabla s(y)\cdot (B(y)\times DX_t(0)e_i)}{|\nabla s(y)|^2},
 \qquad e_1=(1,0),\quad e_2=(0,1).
$$

Then the direction of this row changes to first order at the join,

$$
 c_1(t_0)c_2'(t_0)-c_2(t_0)c_1'(t_0)\ne0.
$$

Derivatives are with respect to the given label $t$.

## Witness

Use the [unit-strength shell](FlatFrontier.md#witness)
with nonzero pairing, centered at $t_0=0$ and with the match below zero.
Its jet through order two is a flux jet.
