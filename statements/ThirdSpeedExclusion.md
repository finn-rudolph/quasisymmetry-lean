# Excluding the index-three cubic on a conic of type 4/3

[Lean statement](../QS/Statements/ThirdSpeedExclusion.lean) ·
[Proof](../QS/Proofs/ThirdSpeedExclusion.lean) ·
[Proof guide](../PROOF.md)

Of the two possible frequencies for a first cubic, the type $4/3$
frequency is incompatible with P5. The definitions below also specify
the full-speed and half-speed cases used in the fifth-order tests.

## Conics and lower waves

Use the [smooth real arclength data](ParticularAlgebraicity.md#arclength-data)
on a nonempty connected open interval $J$ in the real line, possibly the whole line.
Write $D=d/dl$, $K=k^2$ with $k>0$, $n\ne0$ for the signed transform per unit length
and $I_2$ for the coefficient of $q$ in [PressureRows](PressureRows.md).
A **conic of type** $a\in\{1,2,4/3\}$ has real constants $A>1$, $\omega\ne0$,
$l_0\in\mathbb R$ with $n=a\omega$ and, throughout $J$,

$$
 K=A+\sqrt{A^2-1}\cos(2\omega(l-l_0)),\qquad
 \sigma=\frac{Dk}{k\omega},\qquad
 \tau=I_2+(1-a)A\omega-\frac{\omega}{K}.
$$

The square root is positive. For $a=1,2$ this is precisely
the [particular conic geometry](ParticularConics.md). The arc may include turns and need not contain $l_0$.

Write $b=kDk/\omega$, $Z=K-A-i b$ and $z_{jm}=a_{jm}+i b_{jm}$ for the centered
transport pair of degree $j$ and index $m$, with $Dz_{jm}=imn z_{jm}$.
An **allowed lower wave** with real constants $U,V$ is given by the following table.
All other pairs through degree three vanish on $J$.

| Type | Pair | Value throughout the interval |
|---|---|---|
| $1$ | $z_{22}$ | $(U+iV)Z$ |
| $2$ | $z_{31}$ | $(U+iV)Z$ |
| $4/3$ | $z_{33}$ | $(U+iV)Z^2$ |

Quartics are outside this definition. The zero wave is allowed.
Indeed $Z=\sqrt{A^2-1}\exp(2i\omega(l-l_0))$, so the displayed waves satisfy
transport. Conversely the quotient of the indicated pair by its power of $Z$
has derivative zero, hence is constant. Activity, meaning positive squared amplitude
somewhere, is equivalent to $U^2+V^2>0$ and gives positive squared amplitude everywhere.

## Theorem

Assume a type $4/3$ conic, its allowed lower wave with $U^2+V^2>0$ and $j_2=0$.
Then [P5](PressureRows.md#reconstruction-and-equations) cannot hold on $J$.
Here P5 consists of Riccati and the identities

$$
 Q_2=C_{32}=Q_3=C_{42}=C_{43}=Q_4=0
$$

throughout $J$, including the cubic in the radial source before the degree-four solve.
There is no selection rule in this exclusion. The strength coefficient $B_{03}$,
$j_4$, both quartic pairs subject to transport, and the pressure jets are unrestricted.

## Witnesses

The simultaneous assumptions before imposing P5 hold even with P4.
On the whole line take

$$
 A=\sqrt{101/89},\quad \omega=\sqrt{27/(4A)},\quad
 n=4\omega/3,\quad g=1/n,\quad l_0=0,\quad I_2=A\omega/3.
$$

Use the positive $k$ of this conic and $U=V=1$, with zero quartics.
Take $B_{02}=989/404$, $B_{20}=545/202$, $B_{12}=-529/6464$,
$B_{30}=-125/6464$, $\mathrm{pp}=-444/101$, $I_4=231I_2/404$,
and all remaining free coefficients zero. Riccati follows from the conic.
Substitution in the [reconstruction](PressureRows.md#reconstruction-and-equations)
gives $Q_2=C_{32}=Q_3=0$.
The cubic first enters at the next level.

P5 itself is attained with a first cubic on the type 2 conic of
the [cubic example](CubicFirstConic.md#witnesses). For type 1 with an active
quadratic see the [active quadratic](PressureP5Rigidity.md#active-quadratic).
