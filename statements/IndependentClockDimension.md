# Dimension with an independent clock

[Lean statement](../QS/Statements/IndependentClockDimension.lean) ·
[Proof](../QS/Proofs/IndependentClockDimension.lean) ·
[Example](../QS/Proofs/IndependentClockDimension_witness.lean) ·
[Proof guide](../PROOF.md)

If an early transported pair is active, the pressure equations already
restrict the transcendence degree of the field of Taylor series. In the
independent case only two dimensions remain for the
[exclusion argument](IndependentClockExclusion.md).

## Data and clocks

Use the [real Taylor data](ActiveClockField.md#real-taylor-data)
at any center $s$ in an open arclength set. Thus $k>0$, $\tau$ and
$\sigma$ are smooth real curvature, torsion and tilt. Use one set of
[real profile coefficients and gauges](PressureRows.md#the-data-and-source-polynomials)
with length scale $g>0$, signed $n\ne0$ and $B_{03}=0$. All pressure
jets may vanish. Write $D=d/dl$ and

$$
 x=-n\sigma,\qquad p_d=Dk/k+x,\qquad
 Y_c=\tau-I_2+n/k^2,\qquad G_c=p_d^2+Y_c^2 .
$$

Here $p_d$ is the shifted logarithmic derivative. Physical pressure
enters through its profile alone.

Keep all six [transport slots](ActiveClockField.md#real-taylor-data) with both smooth real phases and
$D(a_{jm},b_{jm})=mn(-b_{jm},a_{jm})$. An **early pair** is
$(1,1)$ or $(2,2)$. It is active at $s$ if
$a_{jm}(s)^2+b_{jm}(s)^2>0$. Use the same selection rule. When any
tested pair is present, $j_2=j_4=0$ and $w=gn=p_*/h$ in lowest
terms, $p_*\ne0$, $h>0$. Only $h\mid m$ is allowed.

Read all equations below as identities of entire Taylor series in
$z=l-s$, in $\mathbb C((z))$ with its formal derivative. In particular
a zero of $G_c$ means the zero series when we write $G_c=0$.
P4 requires Riccati and exactly three reconstructed rows of
[PressureRows](PressureRows.md#reconstruction-and-equations),

$$
 2\tau+k^2 D\sigma+n\big(k^{-2}+k^2(1+\sigma^2)\big)=2I_2,
 \qquad Q_2=C_{32}=Q_3=0 .
$$

The definitions and Riccati give
$Dk=k(p_d-x)$ and $Dx=x^2+n^2(1-k^{-4})+2nY_c/k^2$.
No analyticity or return condition is imposed.

Use the two clocks

$$
 u=\exp(i(s+z)/g),\qquad
 \xi=\exp(i|n|(s+z)),\qquad I_*=i\,\operatorname{sgn}(n).
$$

Thus $D\xi=I_*n\xi$. The oscillator convention in this clock is

$$
 a_{jm}=A_{jm}\xi^m+\overline{A_{jm}}\xi^{-m},\qquad
 b_{jm}=-I_*\big(A_{jm}\xi^m-\overline{A_{jm}}\xi^{-m}\big)
$$

with $A_{jm}\in\mathbb C$. A nonzero real pair has both Laurent
terms. Both clocks are transcendental over $\mathbb C$.

## Theorem

Suppose P4 holds and at least one early pair is active at $s$.
Then the reduced speed has $h=1$ or $2$, and

$$
 \xi^h=u^{|p_*|},\qquad
 k\text{ transcendental over }\mathbb C(u)
 \quad\Longleftrightarrow\quad
 k\text{ transcendental over }\mathbb C(\xi).
$$

Suppose further that $k,\xi$ are algebraically independent over
$\mathbb C$. Form the differential field

$$
 E=\mathbb C\big(\xi,D^a k,D^a x,D^a p_d,D^a Y_c\mid a\ge0\big),
 \qquad r=\operatorname{trdeg}_{\mathbb C} E .
$$

This is ordinary transcendence degree. Exactly one of the following
holds.

* $r=2$ and $E$ is finite over $\mathbb C(k,\xi)$.
* $r=3$, the triple $k,\xi,x$ is algebraically independent over
  $\mathbb C$, and $E$ is finite over $\mathbb C(k,\xi,x)$.

If $G_c=0$, only the first alternative can hold.

## Witnesses

* There are analytic P4 data on $\mathbb R$ with $n>0$, $gn=1$,
  all pressure jets zero, $G_c>0$ throughout, and a first pair active
  everywhere with $a_{11}(0)=0$. The quadratic pair is absent and
  $k$ is algebraic over $\mathbb C(\xi)$ at zero.
  The [first example](../QS/Proofs/IndependentClockDimension_witness.lean)
  uses $A^2=112/85$. For a quadratic P4 example with $G_c=0$ and
  $gn=-1/2$ see [ActiveClockField](ActiveClockField.md#witness).
* Independence can hold together with Riccati and **all six** pairs
  of squared amplitude one. There are analytic data on $\mathbb R$
  with $g=1$, $n=-1$, all pressure jets zero and $k,\xi,x$ jointly
  algebraically independent at zero. Take $k=e^l$, $\sigma=l$,
  $I_2=0$, determine $\tau$ by Riccati and use
  $(\cos(ml),-\sin(ml))$ in each slot. The exponentials with
  exponents $a+ib$ for distinct nonnegative integer pairs $(a,b)$
  are linearly independent over $\mathbb C[l]$.
  This second example imposes no reconstructed row.
