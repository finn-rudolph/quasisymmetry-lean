# Geometry of a rotational join

[Lean statement](../QS/Statements/IsodynamicJoinGeometry.lean) ·
[Proof](../QS/Proofs/IsodynamicJoinGeometry.lean) ·
[Example](../QS/Proofs/IsodynamicJoinGeometry_witness.lean) ·
[Proof guide](../PROOF.md)

If the squared strength and its first transverse derivative are flux
functions at the join, the meridian has two turning points. Its shape
and the nonvanishing quantities below constrain the possible joins.

Use the [common frontier setting](VaryingFrontier.md#common-setting)
with the match given below $t_0$. Assume the strength jet through order
one is a flux jet. Write $S=S_{t_0}$, $F=|B|^2$, $G=B\times Z$,
$\rho(y)=|R(y)|$, $x=\rho^2$, $z(y)=\langle y-o,e\rangle$.
Use $G$ for the gradient of poloidal flux. Its radial and vertical
components are $G_\rho=G\cdot\nabla\rho$ and $G_z=G\cdot e$.
Take $T=(R/\rho)\times(G/|G|)$, the unit meridian tangent on $S$.
Write $T^2\rho$ for two successive derivatives along this field.

On $S$ the radius is positive, and there are constants
$w_0,P_0,A_0\ne0$, $\Phi_0>0$ and $K_0$ such that

$$
 G=w_0\nabla s,\qquad \nabla(p+F/2)=P_0 G,\qquad
 B\cdot Z=A_0,\qquad F=\Phi_0,
$$

$$
 G_\rho=\rho(K_0-P_0 x/2),\qquad
 G_z^2=c(x),\qquad c(r)=r\Phi_0-A_0^2-r(K_0-P_0r/2)^2.
$$

Also $A_0(2K_0\Phi_0-A_0^2P_0)\ne0$.
The cubic has three simple real roots

$$
 x_0<0<x_-<2K_0/P_0<x_+,\qquad x_-\Phi_0>A_0^2,
 \qquad x(S)=[x_-,x_+].
$$

In the $(x,z)$ plane the meridian consists of two arcs reflected
across a line $z=z_c$. More precisely, for a continuous function $h$
on $[x_-,x_+]$, positive in the interior and zero at the ends, the
image of $S$ is exactly the two graphs $z=z_c\pm h(x)$.
The only two turns ($G_z=0$ on the meridian) are the endpoints of
these graphs. At either turn,

$$
 T^2\rho=\frac{\rho c'(x)}{x\Phi_0-A_0^2}\ne0.
$$

## Witness

Take the [unit-strength shell](FlatFrontier.md#witness)
with nonzero pairing, centered at $t_0=0$ and with the match below zero.
Its jet through order one is a flux jet.
