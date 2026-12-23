# Local rigidity for the binormal kernel with mixed cubic

[Lean statement](../QS/Statements/BinormalMixedRigidity.lean) ·
[Proof](../QS/Proofs/BinormalMixedRigidity.lean) ·
[Example](../QS/Proofs/BinormalMixedRigidity_witness.lean) ·
[Proof guide](../PROOF.md)

In the binormal case a nonzero mixed cubic coefficient makes one of the
equations determine $f_2$ itself. Its prescribed derivative supplies an
extra compatibility condition, strong enough for local rigidity.

## Theorem

Use the [disk recurrence](RankOneDisk.md) on any nonempty open
real interval, allowing the whole line. All coefficients are real.
Take L with $e=H_{xyy}(0)\ne0$ in the constant shear with $d_3=0$,
so $h=1,b=j=0$ and $v=H_{04}\ge e^2/8$.
Assume smooth $k>0,\tau,s,f_2,f_3,f_4$, the tilt equation and the rows

$$
 R_{20}=R_{21}=R_{30}=R_{31}=R_{32}=R_{42}=R_{43}=0 .
$$

Then $k$ and $\tau$ are constant throughout the interval.
Here $R_{20},R_{30}$ prescribe $Df_2,Df_3$. The two last columns
tested are independent of the free degree-four coefficient. No
period condition or spatial curve is needed.

To specify the reduction, write $w=k^2,\ m=-s,\ x=Dk/k,\ y=\tau-I$,
$G=x^2+y^2,\ E=G+w/4$. These $x,y$ are state variables.
The tilt equation and $R_{21},R_{32}$ give the undivided equations

$$
\begin{aligned}
 Dm&=1+2y/w,\qquad DE=-ewm/2,\\
 S&=xDy-yDx+(E+G)y,\qquad a=DS+(3e/2)(wmy-x),\\
 Da&=w(H_{22}/2+3H_{13}m/2+3vm^2)+3v/w\\
   &\quad+e(2wy+w(2I+P/2-1/2)-I^2+G)/4 .
\end{aligned}
$$

They apply also at $G=0$. On moving arcs $x\ne0$, put
$T=(S-wy/2)/G$, $A=DS$. In this six-variable system
$R_{31}=0$ fixes $f_2$ by the coefficient $-6we$. Its derivative
must still agree with $R_{20}$. The projection and the surface and
curve tests use this compatibility with $R_{43},R_{42}$. At constant
$w$ the undivided equations alone give constant $y$, then $m=0$
and $y=-w/2$.

## Witness

Here is a rotational example at equality $v=e^2/8$.
Use [the field construction and notation](PrimitiveRanks.md#witnesses),
including $t=R^2$ and the radial primitive $\Psi_r$. Put $u=t-1$,

$$
 C_2(t)=\int_1^t (t-a)\frac{45(a-1)^2}{4a}\,da,\qquad
 C_0(t)=-\int_1^t (t-a)\frac{C_2(a)}{2a}\,da
$$

and take

$$
 \begin{aligned}
 \Psi&=\tfrac12\big(\Psi_r+u^2/8+uz^2-u^2/4+(t\log t-t+1)/2\big)\\
 &\qquad{}+4(tz^6-15u^2z^4/4+C_2(t)z^2+C_0(t)).
\end{aligned}
$$

For each pressure offset this gives a rank-one filling with radial
Hessian and the [disk normalization](RankOneDisk.md) in the original
units. It has
$e=-2,H_{04}=1/2$, with $I=1/2,P=-1,k=1,\tau=s=0$.
Indeed $4t\Psi_{tt}+\Psi_{zz}=t$ and $\Psi_{tt}(1,0)=1/4$.
At the transverse minimum $u=-2z^2+O(z^4)$ the reduced value is
$4z^6/3+O(z^8)$. With weight two for $u$ and one for $z$, the
leading terms of the strength and area coordinates are $-u/2,z$.
The weighted leading part of $H$ in disk coordinates is therefore
$(x-y^2)^2/2$. One may take the area coordinate odd in height.
