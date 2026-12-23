# Two periodic moments at a zero primitive Hessian

[Lean statement](../QS/Statements/ZeroHessianMoments.lean) ·
[Proof](../QS/Proofs/ZeroHessianMoments.lean) ·
[Example](../QS/Proofs/ZeroHessianMoments_witness.lean) ·
[Proof guide](../PROOF.md)

With unit strength on the axis, the geometry at rank zero yields two
periodic differential equations. Their forcing terms use the actual
quartic of $\Psi$ and its period averages. The quartic may vanish.

## Setting

Take any [angular filling](AngularRigidity.md#angular-fillings) with the
[oriented core data](CoreActionExtension.md#core-data). In particular,
$F=|B|^2$, $A=B\cdot K$, $\nabla\Psi=B\times K$, and $F,A,\Psi$ on the
closed magnetic axis $\Gamma$ have values $F_0,A_0,\Psi_0$, with $A_0>0$.
Assume $F_0=1$ and [rank zero](PrimitiveRanks.md#setting).
Thus the transverse Hessian of the action primitive $\Psi$ vanishes on
$\Gamma$. There is no restriction on the order of the supplied leaf label,
on pressure variation, or on the first nonzero order of $\Psi-\Psi_0$.

Let $\eta$ be any one-turn magnetic parametrization of $\Gamma$ of period
$P>0$ as in the [axis hypothesis](AngularRigidity.md#angular-fillings). It is a regular
$C^1$ curve, injective on $[0,P)$, with $\eta'=B(\eta)$. Write $l$ for
its parameter and primes for differentiation in $l$. Use the
[Frenet convention](ClosedFrenetCircle.md#theorem), with curvature
$k$, normal $N$, binormal $L=\eta'\times N$, and torsion $\tau=N'\cdot L$.

In the solid define the fields

$$
 T=B/|B|,\qquad V=T\times D_TT,\qquad
 \lambda=\frac{(\operatorname{curl}B)\cdot B}{F}.
$$

On the curve $V=kL$. Put $W=N/k$ there. For a scalar $f$ and direction
$D$, write $Df=df(D)$. In particular $V^2\lambda$ is $V(V\lambda)$,
with the inner $V\lambda$ a spatial function on the solid.

## Theorem

The cubic $D^3\Psi$ vanishes on $\Gamma$, and the
[transverse linear magnetic return](PrimitiveRanks.md#theorem) is the identity.
There are real constants $E>0,\lambda_0,\gamma$ common to the whole axis.
For every parametrization above, $\eta$ is smooth and of unit speed, $k>0$
everywhere, and on the axis

$$
 \lambda=\lambda_0,\qquad W\lambda=\gamma,\qquad V\lambda=0.
$$

Define

$$
 w=k^2,\qquad x=k'/k,\qquad y=\tau-\lambda_0/2.
$$

For every real $h$ there is a smooth $m$ with $m(0)=h$ such that all
four functions $w,x,y,m$ are $P$-periodic and

$$
 w'=2wx,\qquad m'=2y/w,\qquad E=x^2+y^2+w/4.
$$

The additive constant in $m$ is free.

There are five real constants $a_4,b_4,c_4,d_4,e_4$ giving the actual
homogeneous quartic of $\Psi-\Psi_0$ along this entire parametrization.
At any $l$ and any normal displacement $d=a_1N+b_1L$, put
$u=ka_1$, $v=b_1/k+mu$. Then

$$
 \frac{D^4\Psi(\eta(l))[d,d,d,d]}{24}
 =a_4u^4+4b_4u^3v+6c_4u^2v^2+4d_4uv^3+e_4v^4 .
$$

All five coefficients may vanish. Put $Z=W-mV$ on the axis. The quantities

$$
 \alpha=V(V\lambda)/8,\qquad \beta=Z(V\lambda)/8
$$

are constant along it as well.

The functions solve the [periodic moment system](PeriodicMomentRigidity.md#theorem) with constants

$$
 \begin{gathered}
 g=2E^2-\lambda_0^2 E/2,\qquad \lambda_{\rm moment}=\lambda_0,\qquad
 C=\lambda_0-\gamma/2,\\
 (p_0,p_1,p_2,p_3)=\frac{3}{A_0}(b_4,c_4,d_4,e_4).
\end{gathered}
$$

Here $\lambda_{\rm moment}$ denotes the parameter called $\lambda$ in
that system. With $S$ and $\mathcal T$ as defined there, put

$$
 D(a,b,c)=w\big[a+2bm+c(m^2+w^{-2})\big],\qquad
 \langle f\rangle=\frac1P\int_0^P f(l)\,dl .
$$

Then on the whole real line

$$
 \begin{aligned}
 S'' &= D(p_1,p_2,p_3)-\alpha,
 &\alpha&=\langle D(p_1,p_2,p_3)\rangle,\\
 \mathcal T' &= D(p_0,p_1,p_2)-\beta,
 &\beta&=\langle D(p_0,p_1,p_2)\rangle .
 \end{aligned}
$$

For example, the first equation gives
$S''=(3/A_0)(D(c_4,d_4,e_4)-\langle D(c_4,d_4,e_4)\rangle)$.

## Witnesses

The following rotational examples work for both signs $\epsilon=\pm1$.
For each real $p_*$ there is a small open solid in cylindrical $R>0$
around the horizontal unit circle with a smooth label $s$ there, regular
off the core with interval $(0,b)$ for some $b>0$. Rotation about the
upward vertical has generator $K=e_z\times X$ at position $X$. Take

$$
 \Psi=\epsilon s^2,\quad B=(K\times\nabla\Psi+K)/R^2,\quad
 p=p_*-32s^3/3,\quad A(t)=1,\quad a(t)=2\epsilon t .
$$

These give an angular filling with the stated core data, $F_0=A_0=1$,
$\Psi_0=0$ and rank zero. The parametrization
$\eta(l)=(\cos l,\sin l,0)$ has period $2\pi$. For $m\equiv1$ the
moment data are $E=1/4$, $\lambda_0=\gamma=0$, and

$$
 (a_4,b_4,c_4,d_4,e_4)=\epsilon(4,-2,4/3,-1,1),\qquad
 (\alpha,\beta)=(4\epsilon,-4\epsilon).
$$

Indeed the quartic is $\epsilon(u^2+(v-u)^2)^2$. The
[constant-primitive example](ZeroHessianCircle.md#witnesses)
at unit strength realizes the zero quartic.
