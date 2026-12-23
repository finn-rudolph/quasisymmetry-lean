# Identifying the fifth-row tests on a conic

[Lean statement](../QS/Statements/ConicFifthSlots.lean) ·
[Proof](../QS/Proofs/ConicFifthSlots.lean) ·
[Proof guide](../PROOF.md)

A conic relation reduces each of three fifth-order rows to two
polynomials in $K$. Particular linear combinations of their coefficients
are independent of the highest inputs. These are the tests $H,L,B$ used
in [interval rigidity](PressureP5Rigidity.md).

## Representation and tests

Use the [smooth real data](PressureP5Rigidity.md#interval-data) on a nonempty
connected open interval $J$, possibly the real line. Take any
[conic of type 1 or 2 with its allowed lower wave](ThirdSpeedExclusion.md#conics-and-lower-waves).
In particular $K=k^2$, $b=kDk/\omega$, $n=a\omega$ and $Z=K-A-i b$.
Write $Q_5,C_{52},C_{53}$ for the three functions of $l$ defined by the
[full reconstruction](PressureRows.md#reconstruction-and-equations).
The curl at this degree is divided by six and $Q_5=4n C_{50}$.

For each of those three functions $F$, a representation gives two real polynomials
$p_F,q_F$ such that throughout $J$

$$
 K^{10}F=p_F(K)-b q_F(K).
$$

Thus the coefficients $F[j]$ of $K^j$ and $F[j,1]$ of $K^j b$ are the
coefficients of degree $10+j$ in $p_F$ and $-q_F$, respectively, taken as zero
for $j<-10$.
Here $b^2=2AK-K^2-1$. The representation is unique when it exists.
Indeed $K$ takes infinitely many values on the interval. Squaring a nontrivial
linear relation would make $2AK-K^2-1$ a rational square, impossible at its
two simple roots.

Define the test numbers by

$$
\begin{aligned}
 a=1:\qquad H&=Q_5[-2],\\
 L&=Q_5[0]-2\omega C_{52}[0]+\tfrac43 A\omega C_{52}[1]\\
  &\quad{}-4A\omega C_{53}[0,1]+\tfrac83(3A^2+1)\omega C_{52}[2],\\
 a=2:\qquad B&=C_{52}[2]-(5A^2+1)C_{52}[4].
\end{aligned}
$$
[PressureP5Rigidity](PressureP5Rigidity.md) defines Π by requiring their vanishing
on every such subinterval and representation.

## Theorem

Assume [P5](ParticularAlgebraicity.md#arclength-data) and
the full [selection rule](PressureP5Rigidity.md#interval-data), including
$B_{03}=0$. This permits either sign of $n$, zero pressure slope and a zero
lower wave. Then the three rows admit a representation on $J$ in which the
numbers for that type are equal to the following fixed polynomials evaluated
at the data of the conic.

The [three polynomials](../QS/Defs/ConicFifthValues.lean) are specified
before using any lower equations to eliminate coefficients.
For their evaluation take $V_1=(u,v,0)$ in the frame
$(N_f/k+k\sigma L_f,kL_f,T_f)$. Use the [pressure recurrence](PressureRows.md) through
degree four in that frame, with the given lower pair $(U+iV)Z$ in the
radial source. The [linear fifth step](../QS/Proofs/FifthLinear.lean)
separates the unknown displacement from the four forcing terms.
[Transposing the response](../QS/Proofs/FifthTransfer.lean) applies the
linear functionals above to the forcing terms, including the factor
$1/6$ in the curl. The resulting polynomials have rational
coefficients in $A,\omega,\omega^{-1},U,V,I_2,I_4,j_2,\mathrm{pp},\mathrm{pp2}$
and the strength coefficients of degrees two through four other than $B_{03}$.
Fifth strength, $I_6,j_4,\mathrm{pp4}$ and both quartic pairs are absent from
these polynomials. They remain allowed in the rows under the selection rule.
Indeed, for $m=2,4$ the quartic oscillator divided by $Z^{am/2}$ has zero
derivative, so each quartic is a constant multiple of this power on $J$.

## Witnesses

The [full-speed examples](FullSpeedTest.md#witnesses) and
[half-speed examples](HalfSpeedTest.md#witnesses) satisfy the hypotheses
with zero and nonzero lower wave at each speed. In particular both cases
arise on the whole line, with turns. See [PressureP5Rigidity](PressureP5Rigidity.md#witnesses)
for the distinct question of satisfying Π.
