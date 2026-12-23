# Rotation at a circular core with zero primitive Hessian

[Lean statement](../QS/Statements/ZeroHessianRotation.lean) ·
[Proof](../QS/Proofs/ZeroHessianRotation.lean) ·
[Example](../QS/Proofs/ZeroHessianRotation_witness.lean) ·
[Example (quartic)](../QS/Proofs/ZeroHessianRotation_witness_quartic.lean) ·
[Proof guide](../PROOF.md)

Even with no quadratic part of the primitive, agreement with rotation
to all orders on the circular axis implies actual agreement nearby.
The statement includes locally constant primitives.

## Theorem

Take any [circular core data](FormalRotation.md#circular-core-data).
Thus we have a smooth angular filling, its oriented primitive action
with generator $K$, and a circle $\Gamma$ of center $o$, unit normal $e$
and radius $r>0$. Let $R(x)=e\times(x-o)$.
Assume agreement to every order along the circle,

$$
 D^m(K-R)(x)=0 \qquad (x\in\Gamma,\ m=0,1,2,\ldots).
$$

These are all spatial derivatives, including equality in value at order zero.

For the primitive $\Psi$ defined by $\nabla\Psi=B\times K$, suppose the
[transverse Hessian](PrimitiveRanks.md#setting) has rank zero at
every $x\in\Gamma$.
Equivalently $D(\nabla\Psi)(x)=0$ there, since this operator is symmetric
and kills the tangent to the critical circle.

Then there exists an open set $W$ with $\Gamma\subseteq W\subseteq U$
such that $K(x)=R(x)$ for every $x\in W$.

A nonzero quartic, higher order of vanishing, flatness of $\Psi-\Psi_0$
and a locally constant primitive are all allowed. Pressure may be constant
throughout. There is no condition on the phase speed, the shear or the
current profile on closed magnetic lines.

## Witnesses

In both cases take the horizontal unit circle, $o=0$ and $e=e_z=(0,0,1)$,
with rotation through angle $\theta$ at time $\theta$ and $K(x)=e_z\times x$.
These give agreement to every order. Write $R_c$ for cylindrical radius.

* **Zero speed.** For every $b>0$ and $p_0,c\in\mathbb R$, take
  [the constant primitive](ZeroHessianCircle.md#witnesses) on the solid and
  label of the [resonant filling](AngularRigidity.md#witnesses). The field is
  $b e_\varphi/R_c$, $p=p_0$, $\Psi=c$, $A=b$ and $a=0$.
  The core values are $(F_0,A_0,\Psi_0)=(b^2,b,c)$, with zero Hessian.
* **Nonzero quartic.** For each $p_0\in\mathbb R$ and $\epsilon=\pm1$,
  use [the signed examples](ZeroHessianMoments.md#witnesses).
  There exist a solid $W$ in $R_c>0$, a number $b>0$ and a smooth label
  $v$ on $W$ with regular interval $(0,b)$ off the core, giving an angular
  filling and the oriented core data above with
  $$
    \begin{gathered}
 \Psi=\epsilon v^2,\quad B=\frac{K\times\nabla\Psi+K}{R_c^2},
    \quad p=p_0-32v^3/3,\\
 A(t)=1,\quad a(t)=2\epsilon t,
    \qquad (F_0,A_0,\Psi_0)=(1,1,0).
\end{gathered}
  $$
  At every $x\in\Gamma$ the Hessian vanishes and there is a direction
  $w\in\mathbb R^3$ with $D^4\Psi(x)[w,w,w,w]=24\epsilon$.
  Here the speed is nonzero on every regular torus and tends to zero at the core.
