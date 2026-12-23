# Rigidity of two periodic moments

[Lean statement](../QS/Statements/PeriodicMomentRigidity.lean) ·
[Proof](../QS/Proofs/PeriodicMomentRigidity.lean) ·
[Example](../QS/Proofs/PeriodicMomentRigidity_witness.lean) ·
[Proof guide](../PROOF.md)

Periodicity of all four unknowns, including $m$, forces $x=y=0$.
In the [geometric application](ZeroHessianMoments.md#theorem), the
forcing coefficients come from the quartic of $\Psi$. Here any four
real coefficients are allowed.

## Theorem

Let $w,x,y,m:\mathbb R\to\mathbb R$ be smooth with a common period
$L>0$, so each of the four functions has the same value at $s+L$ as
at $s$ for every $s$. Primes denote differentiation with respect to $s$.
Suppose that $w>0$ everywhere and that for some constant $E>0$,

$$
 w'=2wx,\qquad m'=2y/w,\qquad r:=x^2+y^2=E-w/4.
$$

For arbitrary real constants $g,\lambda,C,\alpha,\beta,p_0,p_1,p_2,p_3$
define

$$
 \begin{aligned}
 S&=xy'-yx'+(E+r)y,\\
 G&=g+w^2/16-(x'-2y^2)^2-(y'+2xy)^2-\lambda S,\\
 \mathcal T&=G/w-Cy-mS'.
 \end{aligned}
$$

Assume on the whole real line that

$$
 \begin{aligned}
 S''&=w\big[p_1+2p_2m+p_3(m^2+w^{-2})\big]-\alpha,\\
 \mathcal T'&=w\big[p_0+2p_1m+p_2(m^2+w^{-2})\big]-\beta .
 \end{aligned}
$$

Then $x(s)=y(s)=0$ for every $s$. In particular the hypotheses admit
points with $r=0$. The two independent subtractions allow the forcing
terms to have nonzero means.

## Witnesses

Take any $L,E>0$ and any $g,\lambda,C,p_0,p_1,p_2,p_3,h\in\mathbb R$.
Put $W=4E$, $w\equiv W$, $x=y\equiv0$, $m\equiv h$ and take

$$
 \alpha=W[p_1+2p_2h+p_3(h^2+W^{-2})],\qquad
 \beta=W[p_0+2p_1h+p_2(h^2+W^{-2})].
$$

These data satisfy all the hypotheses. For instance, with $E=1/4$,
$h=1$ and $(p_0,p_1,p_2,p_3)=(-6,4,-3,3)$ one gets
$(\alpha,\beta)=(4,-4)$. Setting all four coefficients to zero gives
the vanishing forcing case as well.
