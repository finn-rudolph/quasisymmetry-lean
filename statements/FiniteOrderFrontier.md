# Continuation at a finite-order isodynamic surface

[Lean statement](../QS/Statements/FiniteOrderFrontier.lean) ·
[Proof](../QS/Proofs/FiniteOrderFrontier.lean) ·
[Example](../QS/Proofs/FiniteOrderFrontier_witness.lean) ·
[Proof guide](../PROOF.md)

An isodynamic torus can have an angle-dependent derivative of strength
in the transverse direction. If this happens at any finite order, the
given rotation continues across the torus.

Use the [common frontier setting](VaryingFrontier.md#common-setting).
Suppose $f_0$ is constant but $f_j$ is nonconstant for some finite
$j\ge1$. Thus the strength is constant on $S_{t_0}$ and the strength
jet fails to be a flux jet through some order. Then continuation holds.
Neither the pairing $B\cdot Z$ nor the order of the first such $j$ is
specified.

## Witness

There are such data with $t_0=0$, $p=0$, $B\cdot Z=0$ throughout the
band, $f_0=1$ and $f_1$ nonconstant.

For an example, take a circle of radius $a>0$ in the meridional
half-plane $\rho>0$, with outward normal $n$. Solve
$s_{\rho\rho}-s_\rho/\rho+s_{zz}=0$ with $s=0$ and $\partial_n s=\rho$
on the circle. The analytic Cauchy theorem applies along the entire
noncharacteristic circle by local uniqueness and compactness. Revolve a
thin collar, take $Z=\partial_\phi$ and $B=Z\times\nabla s/\rho^2$.
This field is solenoidal and curl free, with $B\times Z=\nabla s$.
Use azimuth and the normalized integral of $B\cdot dx$ along each
oriented meridian for joint angles. Their two rows are constant since
$B\cdot Z=0$, $B\times Z=\nabla s$ and the meridian tangent is parallel
to $B$. The strength depends only on the meridian angle. On the central
circle the speed is one, so $\nabla(F/2)=\nabla_B B=-n/a$ and
$f_1=-2/(a\rho)$, which varies around the circle.
