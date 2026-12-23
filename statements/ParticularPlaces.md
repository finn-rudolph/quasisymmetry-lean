# Places of moving algebraic P5 data

[Lean statement](../QS/Statements/ParticularPlaces.lean) ·
[Proof](../QS/Proofs/ParticularPlaces.lean) ·
[Proof guide](../PROOF.md)

At zeros and poles of the curvature germ the differential equations
restrict the leading coefficients of the lower state. Comparing all
places of one function field, with the same real profile coefficients,
excludes four of the five local possibilities at a pole.

## The curve and its places

Use the [notation and arclength data](ParticularAlgebraicity.md).
Suppose $k,\tau,\sigma$ are real analytic, $k$ moves, the first three
degrees are particular and P5 holds. Fix any real center in the
interval at which the lower state is algebraic. Let $F$ be the field
generated over $\mathbb C$ by the eight lower germs at that center.
This is a finite extension of $\mathbb C(k)$. Work at **every** place
of this complex function field over $\mathbb C$, including ramified
places. A place means a nontrivial discrete valuation trivial on
$\mathbb C^\times$, up to rescaling its order. Write $f=O(1)$ or
*regular* for nonnegative order, $f=o(1)$ for positive order, and
$f\to z$ for $f-z=o(1)$ with $z\in\mathbb C$. The zero function has
order $+\infty$. Write $f=O(K)$ for $f/K=O(1)$ and $f\sim zk$ for
$f/k\to z\ne0$.

Use $D$ in arclength units. On the curve it acts as
$Lk\,d/dk$. If the independent variable is rescaled from $l$ to $nl$, the
corresponding derivative is $D/n$, the tilt and logarithmic rate
are $x/n,L/n$ and the unshifted spin is $Y/n-1/K$.
The sign $J$ in a limit below is local to that place and satisfies
$J^2=-1$. The profiles are common and real. Residues need not be real.

## Theorem

Over a finite nonzero value of $k$, all of $x,p_d,Y$ are regular.

At a zero of $k$ there is a sign $J$ such that

$$
 Kx\to Jn,\qquad x-Jn/K=O(1),\qquad p_d-JY=o(1),\qquad G_c=O(1).
$$

The limit $b=\lim KY/n$ exists in $\mathbb C$.
If $b=0$, both $p_d,Y$ are regular and $G_c=O(K)$.
If $b\ne0$, then $p_d-JY=O(K)$.

At a pole of $k$, $\gamma=\lim G_c/K$ exists. There are five possible local behaviors. Lowercase $y,t$ denote complex
leading coefficients.

| Type | Behavior | Restriction |
|---|---|---|
| Bounded | $x,L,Y$ regular | $\gamma=0$ |
| Fast | $x,Y$ regular, $L\sim yk$ | $y^2=\gamma=-1/4$ |
| Divergent spin | $x\to Jn$, $L\to Jnr$, $Y\sim tk$ | $\gamma=t^2\ne0$ and either $r=-1$ or $(r,\gamma)=(-2/3,-1),(-7/16,1/32)$ |
| Linear tilt with bounded spin | $x\sim yk$, $L\sim yk$, $Y$ regular | $y^2\in\{-1/9,5/583\}$, $\gamma=4y^2$ |
| Linear tilt and spin | $x\sim yk$, $L\sim yk$, $Y\sim tk$ | $\gamma=29/16$, $y^2=-3711/57904$, $t^2=\gamma-4y^2$ |

The common real data force **every** pole to be of bounded type.
More precisely $x\to Jn$, $B_{11}=0$ and, with
$E=B_{02}-B_{20}$ in the [strength convention](PressureRows.md#the-data-and-source-polynomials),
one of the following holds at each pole.

$$
 \begin{array}{c|cc}
 E & \lim L & Y\\ \hline
 -1/2 & -Jn & Y\to 0\\
 0 & -Jn/2 & Y=O(1)
 \end{array}
$$

Thus the ratio is common while the sign can vary. The five cases
describe necessary leading behavior before the global comparison.
In particular no exclusion of the bounded case at P6 is used.

## Witnesses

The [half-speed P5 example](ParticularConics.md#witnesses) gives moving
analytic data on the whole line with $G_c>0$ and algebraic lower
state at $l=0$. In this one field $k$ has a pole, a place over a
finite nonzero value and zeros with **both** residues $Kx\to\pm i n$.
For this example $\omega_*=n/2$ and
$(Dk)^2=\omega_*^2(2A-K-1/K)$ with $A>1$.
The two sheets at zero have $kDk\to\pm i\omega_*$ and
$Kx=-2kDk$.

At P4 alone there are moving analytic data on an open interval
containing zero, particular through degree three, with algebraic lower
state at zero and a pole of $k$ where both $x$ and $L$ have poles
while $Y$ remains regular. In this local example $Y=t\ne0$, $p_d(0)=0$ and

$$
 c=\frac{t(t^2-4n^2)}{8n}>0,\qquad K=\frac{p_d^2+t^2}{c},
 \qquad x=\frac{p_d}2+\frac{ncp_d}{t(p_d^2+t^2)} .
$$

At a pole of $p_d$, both $x/p_d$ and $L/p_d$ tend to $1/2$.
