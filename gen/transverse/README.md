# Calculations for the transverse kernel

The [proof guide](../../PROOF.md#transverse-kernel) follows the identities
used in [transverse kernel rigidity](../../statements/TransverseKernelRigidity.md).
Run [transverse.py](../transverse.py) from the repository root with
python-flint and SymPy installed. Keep Python assertions enabled.

~~~sh
python3 gen/transverse.py --check
~~~

To inspect the output separately, use `--out` with an empty directory in
place of `--check`. The driver generates the equations and proof fragments
in a temporary directory, joins them in dependency order and prints a
SHA-256 digest for each file. It reads no Lean file as a mathematical
input. With `--check` it compares the results with the files in [QS](../../QS/).

The long jet polynomials give each exponent type `ℕ` and each scalar
coefficient the type of the ring where it is evaluated. In the initial
recurrence this is `ℝ` before applying the algebra map. In the solved
rows and the pole tests it is the target field or ring. This lets Lean
resolve the overloaded arithmetic within each monomial.

## Corrected equations and poles

* [disk.py](disk.py) implements the centered transverse disk in gauge V.
  [gen.py](gen.py) specializes the moving-coordinate coefficient rules
  through degree four. [reduce.py](reduce.py) substitutes triangularly and
  divides by $Kr-1$, recording a cofactor for each remainder. A differentiated
  solve uses the rate laws before taking the remainder. Only the four rows
  needed for correction require full expansion. The bounded argument uses
  $R_{40}$ and $R_{42}$ directly from the recurrence.
* [multipliers.json](multipliers.json) holds the differential multipliers in
  disk coordinates. It supplies no proposed values of the corrected equations. [correct.py](correct.py) constructs
  $Q,C,M,N$ in that order, keeping $H_{40}$ and differentiating $Q$ through
  order three and $C,M$ once. Each row, derivative, and cofactor is checked
  against its predecessors. The four jet polynomials go to
  [InvEquations](../../QS/Data/TransverseInvEquations.lean) for use by both
  branches. The construction of [Correct](../../QS/Proofs/TransverseInvConditions.lean)
  from the checks is
  [Flow.correct](../../QS/Proofs/TransverseInvCorrect.lean).
* [fixed.py](fixed.py) and [face.py](face.py) calculate the constant-curvature
  pole equations with $E=1/T$, $A=EX$, $B=E^2 DT$. [polar.py](polar.py)
  separates the highest derivatives for the seven-generator orbit field.
  [signjets.py](signjets.py) uses the sign relation $L^2+1=0$ and retains
  the $E^2 V$ factor. [weighted.py](weighted.py) homogenizes the ordinary
  equations for spin weights one and two. The fifth derivatives are formed
  before specialization.

## Algebraic branch

* [curve/head.py](curve/head.py) and [curve/face.py](curve/face.py) give the
  tilt and signed leading forms. In the signed calculation inner and outer
  products of the paired jets have lower effective degree. `regroupQ` through
  `regroupN` verify this presentation before `Sample.headQ` through
  `Sample.headN` take leading coefficients. [curve/contact.py](curve/contact.py)
  and [curve/at_infinity.py](curve/at_infinity.py) compare contact orders and
  the chart at infinity.
* [curve/early.py](curve/early.py), [curve/table.py](curve/table.py) and
  [curve/late.py](curve/late.py) extract the Laurent coefficients, solve,
  and check the residuals. [curve/fast_higher.py](curve/fast_higher.py)
  computes them through index nine with shifts $2,4,5,5,7$ for Riccati,
  $Q,C,M,N$. For nonzero $j$, the inverse of $L+j$ on the already solved
  terms is the finite sum of $(-L/j)^i/j$. Differentiation lowers the degree
  in $R$ there. The resonant fourth coefficient is kept free. The generator
  checks the triangular equations again after substitution.
* [curve/jacobian.py](curve/jacobian.py) differentiates the angular equation
  from its initial row and velocity. [curve/quartic.py](curve/quartic.py)
  contains the two principal chart polynomials.
  [curve/lifted.py](curve/lifted.py) and [curve/still.py](curve/still.py)
  compute the lifted terms and stationary test.

## Local ends

* [ends/rows.py](ends/rows.py) groups by the exponents of $K$ (net of $r$),
  $X$, differentiation, $p$ and $T$. A separate leading-coefficient bound
  is needed for each weight because the valuation varies. The signed and
  translated rows use the ordinary decompositions and the spin substitution.
  [ends/slow_cert.py](ends/slow_cert.py) checks the slow substitutions and
  the four differentiated relations, including the two extra vanishings
  used for $M$.
* [ends/tie.py](ends/tie.py), [ends/inside.py](ends/inside.py) and
  [ends/corner.py](ends/corner.py) treat the bounded cases. In
  [ends/matched.py](ends/matched.py) the required weights of $R_{40},R_{42}$
  propagate backwards. The forward proof bounds each discarded remainder,
  also after differentiation. The three slice modules follow the disk degrees.
* [ends/fast_cert.py](ends/fast_cert.py) and [ends/localfast.py](ends/localfast.py)
  treat the two speed defects. With $W=p-X$, $B=K+4W^2$ the latter divides
  by $rW^2-rB/4+1/4$. Retain through the second loss before differentiation,
  starting at weights $-2,0,-2,1$ for $Q,C,M,N$. The table in `calc` supplies
  both differentiated combinations and the last residue.
* [ends/mixed.py](ends/mixed.py) and [ends/trial.py](ends/trial.py) handle
  the linear and lifted tests.

Large expressions remain where Lean checks a full substitution, its cofactor, or the bounds
for every monomial of a filtered equation.
