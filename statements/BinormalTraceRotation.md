# Rotation from a nonzero binormal Hessian entry

[Lean statement](../QS/Statements/BinormalTraceRotation.lean) ·
[Proof](../QS/Proofs/BinormalTraceRotation.lean) ·
[Example](../QS/Proofs/BinormalTraceRotation_witness.lean) ·
[Proof guide](../PROOF.md)

A nonzero binormal entry of the Hessian at just one point lets the
proof pass from equality of spatial derivatives along the circle to
equality of generators in a whole neighbourhood.

## Theorem

Take any [circular core data](FormalRotation.md#circular-core-data).
Fix the normal $e$ of the given circle and put $R(x)=e\times(x-o)$.
Assume agreement to all orders,

$$
 D^m(K-R)(x)=0\qquad(x\in\Gamma,\ m=0,1,2,\ldots),
$$

including the value and all spatial derivatives. In particular, on the
circle the field tangent $T=B/|B|$ points along $K=R$. The inward
normal is $N=(o-x)/r$ and the binormal is $L=T\times N=e$.
For the [Hessian](PrimitiveRanks.md#setting) put
$H_x=D(\nabla\Psi)(x)$.

Suppose there exists **one** $x\in\Gamma$ with

$$
 D^2\Psi(x)[L,L]=L\cdot H_xL\ne0.
$$

Then there is an open set $W$ with $\Gamma\subseteq W\subseteq U$ such
that $K=R$ everywhere on $W$. This includes either sign of a definite
transverse form and rank one with kernel different from the binormal
line. No separate condition on the phase speed or the defect is required.
Pressure may be constant.

The trace argument concerns the variations
$(B\cdot R)/(B\cdot K)\,K-R$ and $[R,B]=DB\,R-DR\,B$
near the axis, where $B\cdot K>0$. Their differential estimates are
steps of the proof.

## Witnesses

For every $p_0$ use two [fillings](PrimitiveRanks.md#witnesses),
both with the horizontal unit circle, $o=0$, $e=e_z=(0,0,1)$ and
generator $K(x)=e_z\times x$. In each case all orders agree.

* The [varying-pressure example](AngularRigidity.md#witnesses) has $\Psi=-s$, transverse rank
  two and $e_z\cdot H_x e_z=-2$ everywhere on the circle.
* In the example with primitive $\Psi_v$ the Hessian has rank one
  and is orthogonal projection onto $\mathbb R e_z$. Thus the entry
  is $1$ everywhere on the circle, although the radial direction
  belongs to the kernel.
