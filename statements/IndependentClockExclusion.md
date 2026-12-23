# Four rows exclude early transport with an independent clock

[Lean statement](../QS/Statements/IndependentClockExclusion.lean) ·
[Proof](../QS/Proofs/IndependentClockExclusion.lean) ·
[Example](../QS/Proofs/IndependentClockExclusion_witness.lean) ·
[Proof guide](../PROOF.md)

Four of the pressure rows force algebraic dependence between curvature
and the clock as soon as the first or second degree carries a nonzero
transported pair. This leaves the [dependent case](EarlyPairConic.md).

## Theorem

Take the [real data and clocks](IndependentClockDimension.md#data-and-clocks).
At any one real Taylor center $s$ suppose Riccati holds and

$$
                       Q_2=C_{32}=Q_3=C_{43}=0 .
$$

If either early pair is active there, the curvature series $k$ is
algebraic over $\mathbb C(\xi)$ and over $\mathbb C(u)$.
Equivalently, if $k$ is algebraically independent of either clock,
both early pairs vanish at $s$. The oscillator laws then give zero
Taylor series for all four of their phases.

Use the full [reconstruction](PressureRows.md#reconstruction-and-equations).
A first pair changes $Q_2$ and the solved displacement used later.
A second pair adds $-b_{22}/2$ to $C_{32}$ and
$2p_d a_{22}+3n b_{22}$ to $Q_3$ at fixed earlier input. Retain both
cubic indices when allowed. Together they add $(3a_{33}-a_{31})/5$
to $C_{43}$ computed with all earlier changes. Quartics are free
subject to the same selection rule. They first enter one step later.

The equations include all arclength derivatives at $s$. Neither
$C_{42}$ nor $Q_4$ is required. There is no hypothesis about field
dimension, poles of tilt, spatial closure, phase return or the sign
or nonvanishing of any pressure coefficient.

## Witnesses

Both examples have analytic data on $\mathbb R$ with $n>0$,
nonconstant curvature and Riccati plus the four row identities
throughout. At zero the curvature is algebraic over both clocks.

* At $gn=1$ there are data with $\mathrm{pp}>0$, pairs $(1,1)$
  and $(3,1)$ active everywhere and $(2,2),(3,3)$ absent. Each of
  $C_{42},Q_4$ is nonzero somewhere. Use the [first example](../QS/Proofs/IndependentClockExclusion_witness.lean)
  at $A^2=5308912/2419885$ with its index-one cubic.
* At $gn=1/2$ there are data with $\mathrm{pp}=0$,
  $\mathrm{pp2}\ne0$, $G_c=0$ throughout, the quadratic pair active
  everywhere and both quartic pairs of squared amplitude one.
  Use the [active quadratic](PressureP5Rigidity.md#active-quadratic).
  Here the denominator excludes the first and both cubic pairs.

The independent example in [IndependentClockDimension](IndependentClockDimension.md#witnesses)
satisfies Riccati and simultaneous transport before imposing the four rows.
