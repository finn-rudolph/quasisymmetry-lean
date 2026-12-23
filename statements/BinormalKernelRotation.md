# Rotation with a rank-one Hessian and binormal kernel

[Lean statement](../QS/Statements/BinormalKernelRotation.lean) ·
[Proof](../QS/Proofs/BinormalKernelRotation.lean) ·
[Example](../QS/Proofs/BinormalKernelRotation_witness.lean) ·
[Proof guide](../PROOF.md)

If the binormal spans the kernel on the normal plane, the
[nonzero entry argument](BinormalTraceRotation.md) does not apply.
The rank-one conclusion here allows an arbitrarily flat minimum in
the remaining direction.

## Theorem

Take any [circular core data](FormalRotation.md#circular-core-data)
with $R(x)=e\times(x-o)$ and the [agreement](BinormalTraceRotation.md#theorem),

$$
 D^m(K-R)(x)=0\qquad(x\in\Gamma,\ m=0,1,2,\ldots).
$$

Order zero gives equality on the circle and the higher orders include
all spatial derivatives. Write $T=B/|B|$, $N=(o-x)/r$ and $L=T\times N=e$
on $\Gamma$.

Suppose that at **every** $x\in\Gamma$ the Hessian of $\Psi$ on the
normal plane $T^\perp$ has rank one and kernel $\mathbb R L$. Equivalently,
the [symmetric operator](PrimitiveRanks.md#setting)
$H_x=D(\nabla\Psi)(x)$ has rank one and $H_xL=0$, since $H_xT=0$
along the critical circle.

Then there is an open set $W$ with $\Gamma\subseteq W\subseteq U$
on which $K=R$. Either sign of the nonzero eigenvalue is allowed.
There is no restriction on the mixed cubic or the order of the remaining
minimum after choosing the sign and completing the square. The result
allows globally constant pressure and requires no additional condition
on speed or current.

## Witness

For every $p_0$ take the [radial example](PrimitiveRanks.md#witnesses)
with $\Psi=\Psi_r$, $p=p_0-\Psi_r$ and the horizontal unit circle
centered at the origin. The generator $K(x)=e_z\times x$ gives agreement
to every order for $e=e_z=(0,0,1)$. At each core point $x$ the Hessian
is orthogonal projection onto $\mathbb R x$, so it has rank one and
kills $e_z$. The primitive on the unit cylinder is $z^4$.
