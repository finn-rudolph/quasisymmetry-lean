# From quasisymmetry to rotations

All proofs and all Lean code in this repository were developed by AI.
This proof overview was also produced by AI.

The [hypothesis](statements/Rigidity.md#quasisymmetric-fillings) gives a
translation symmetry of the **strength** in angle coordinates chosen
separately on each torus. The [conclusion](statements/Rigidity.md#theorem)
gives ordinary rotations of **space** that preserve the vector field and
each torus. Two difficulties are that the angle coordinates degenerate at
the magnetic axis and that a constant profile on a torus gives no preferred
direction of translation.

The [top proof](QS/Proofs/Rigidity.lean) supplies six theorems to
[`QS.Rigidity_of`](QS/Proofs/RigidityAssembly.lean). The diagram shows
how their mathematical inputs fit together. Follow the links below for
precise hypotheses, equations and examples. Each statement page links to
its Lean proposition and proof. The [calculation guide](#where-the-large-calculations-enter)
follows selected identities all the way from the disk equations to the
tables that Lean checks.

Four [theorems on analytic fields](#four-theorems-on-analytic-fields) assume
quasisymmetry only on some of the flux surfaces. They are deduced from
`QS.Rigidity`. Their proofs come after the main argument and before the
calculation guide.

~~~mermaid
flowchart TD
  band["Level sets and pressure"]
  inner["Strength varies on an inner solid"]
  charts["Smooth families of Boozer angles"]
  action["Circle action and its defect"]
  core["Extend across the axis"]
  ranks["Transverse Hessian of the primitive"]
  zero["Rank zero<br/>Periodic moments"]
  one["Rank one<br/>Transverse or binormal kernel"]
  disk["Rank two<br/>Flux disk and pressure equations"]
  lower["Classify the lower equations"]
  tests["Fifth-order tests on conics"]
  interval["Constant Frenet data on an interval"]
  circle["The magnetic axis is a circle"]
  local["Rotation on an open tube"]
  prop["Propagation where strength varies"]
  angular["Rotation of the inner solid"]
  extend["Continuation across isodynamic surfaces"]
  full["Rotation of the whole filling"]
  mark["Marking and helicity"]
  force["Force-free profile"]
  result["QS.Rigidity"]

  band --> inner & charts
  inner & charts --> action
  action --> core & prop
  core --> ranks
  ranks --> zero & one & disk
  disk --> lower & tests
  lower & tests --> interval
  zero & one & interval --> circle
  circle & core --> local
  local & prop --> angular
  charts & angular --> extend
  extend & angular --> full
  full --> mark & force
  inner & circle & full & mark & force --> result
~~~

## An inner solid where strength varies

Write $V=U\setminus\Gamma$, $F=|\mathbf B|^2$ and $S_t=\{s=t\}$ in
$V$. The two [Boozer forms](statements/Rigidity.md#boozer-angles)
$\beta,\gamma$ have constant coefficient rows $(I,G)$ and $(-R,O)$ in
each supplied chart $X(\vartheta,\varphi)$. They give a coframe on the
surface. Solving for each partial derivative of $X$ expresses it as a
smooth field evaluated at $X$. This improves a $C^1$ chart to a smooth
one. Since $d(X^*\beta)=0$, the current $\nabla\times\mathbf B$ is
tangent to the surface. Force balance and connectedness then make $p$
constant on it. [FillingBand](statements/FillingBand.md) establishes
the regular band with label interval $s(V)=(0,c)$.

A smooth function constant on each of a sequence of enclosing levels
shrinking to $\Gamma$ has zero differential on $\Gamma$. A nonzero
differential would give opposite directions of strict increase and
decrease meeting the same nearby level. Apply this first to $p$. If
isodynamic levels came arbitrarily close to the axis, the argument would
also apply to $F$. But then

$$
 D\mathbf B\,\mathbf B=\nabla(p+F/2)
$$

would vanish on $\Gamma$, impossible for a regular closed field line.
Thus [InnerVariation](statements/InnerVariation.md) gives an attained
$t_0$ with varying strength on every $S_t$ for $t\le t_0$.

[InnerFilling](statements/InnerFilling.md) cuts out the **open** solid
$W=\Gamma\cup\{x\in V:s(x)<t_0\}$. To see why it is still a solid torus,
one can change the range of the label along the flow of
$\nabla s/|\nabla s|^2$, keeping a neighbourhood of $\Gamma$ fixed.
The proof of [angular rigidity](statements/AngularRigidity.md) on $W$
now has a nonconstant profile on every regular surface.

## The symmetry field and the axis

[Smooth joint charts](statements/JointBoozerAtlas.md) exist locally in
the label. On each overlap the angle change on a torus is affine with
linear part in $\mathrm{GL}(2,\mathbb Z)$. In a continuously transported
marking the primitive line of the phase $M\vartheta-N\varphi$ is locally
constant wherever all the profiles vary. Orienting the resulting tangent
directions consistently gives a [free circle action](statements/RegularAngularAction.md)
of period $2\pi$. Its generator, the paper's symmetry field $\mathbf u$,
is called $K$ in this part of the proof. In a primitive chart it is
$\pm(NX_\vartheta+MX_\varphi)$. One obtains

$$
 \begin{gathered}
 [K,\mathbf B]=0,\qquad \nabla\cdot K=0,\qquad KF=0,\\
 \mathbf B\cdot K=A(s),\qquad \mathbf B\times K=\nabla\Psi=a(s)\nabla s .
\end{gathered}
$$

The pairing $A$ and phase speed $a$ have no common zero. Either can
vanish. There is still a question of whether the action is a Euclidean
rotation. For instance, pushing forward the field and pulling back its
metric dual $\beta$ are different conditions. For
$\lambda=(\nabla\times\mathbf B)\cdot\mathbf B/F$ and the mean
$\bar\lambda$ around each orbit, the [defect identities](statements/AngularDefect.md)
read

$$
 h=\bar\lambda-\lambda,\qquad \mathbf B\cdot\nabla h=0,\qquad
 \mathcal L_K\beta=-h\,d\Psi .
$$

The [axial strength calculation](statements/AxialStrength.md) gives
constant $F_0>0$ on $\Gamma$ and relates $\nabla F$ there to the
curvature vector. After a choice of sign, the action and $\Psi$
[extend smoothly](statements/CoreActionExtension.md) through the axis.
It is a single orbit, with positive curvature, $A_0>0$ and $d\Psi=0$.
This step does not require the original label to extend smoothly.

## Why the axis is a circle

The [transverse Hessian](statements/PrimitiveRanks.md) of $\Psi$ is
semidefinite with one sign and rank along $\Gamma$. The three cases
below all yield constant curvature $k>0$ and torsion $\tau$ in
arclength. To finish, a [closed Frenet curve](statements/ClosedFrenetCircle.md)
with these constants has $\tau=0$. Indeed $\tau T+kL$ is constant for
unit tangent $T$ and binormal $L$, and its scalar product with $T$ is
$\tau$. Integrate over a period. The normal then points to a fixed
centre at distance $1/k$.

### Rank zero

The cubic of $\Psi$ vanishes as well and the transverse linear magnetic
return is the identity. With unit strength on the axis,
[ZeroHessianMoments](statements/ZeroHessianMoments.md) gives periodic
functions

$$
 w=k^2,\quad x=k'/k,\quad y=\tau-\lambda_0/2,\quad
 m'=2y/w,\quad x^2+y^2+w/4=E .
$$

Here $\lambda_0,E$ are constant and $m$ itself is periodic. Two further
equations involve the actual quartic of $\Psi$ with period means
subtracted. [Periodic moment rigidity](statements/PeriodicMomentRigidity.md)
forces $x=y=0$, even if the whole quartic vanishes. This gives
[the circle in rank zero](statements/ZeroHessianCircle.md).

### Rank one

[RankOneDisk](statements/RankOneDisk.md) uses strength and area
coordinates on a transverse disk. A choice of shear separates two
positions of the kernel relative to the binormal.

* In the [transverse case](statements/TransverseKernelRigidity.md)
  six scalar equations constrain the periodic data. On moving arcs the
  [law for squared curvature](QS/Proofs/RankTransverseLaw.lean)
  makes $((k^2)')^2$ an affine function of $k^2$ or a cubic with a
  repeated root. These laws cannot connect two distinct turning values
  of a smooth periodic solution in finite time. The constant-curvature
  case has its own torsion argument.
* With binormal kernel and [nonzero mixed cubic](statements/BinormalMixedRigidity.md),
  one equation fixes a free coefficient $f_2$ algebraically and a
  second prescribes its derivative. Compatibility gives local rigidity.
* With [zero mixed cubic](statements/BinormalSliceRigidity.md) the
  periodic equations still leave a possible travelling wave. On the
  actual strength slice, [three independent tests](QS/Proofs/RankSlicePhysical.lean)
  and an [energy estimate](QS/Proofs/SliceDriftClose.lean) would force
  the disk function $H(0,t)$ to vanish near zero. This contradicts its
  strict minimum. The argument uses [relative bounds on the defect](statements/SingularDefectBounds.md)
  and works even for a minimum flat in the kernel direction.

[RankOneCircle](statements/RankOneCircle.md) combines the cases and
uses closure.

### Rank two

A definite Hessian gives a [smooth Boozer disk](statements/DefiniteBoozerDisk.md)
with flux coordinate $\psi=(u^2+v^2)/2$. The [radial transport equation](statements/RadialTransport.md)
leaves a particular solution and possible oscillating terms. In normalized
arclength $l$, with $D=d/dl$ and signed transform per unit length
$n\ne0$, their cosine and sine coefficients satisfy
$D(a_{jm}+i b_{jm})=imn(a_{jm}+i b_{jm})$. There are six possible
pairs through degree four. Periodicity restricts their frequencies.

The [pressure equations](statements/PressureRows.md) reconstruct the
displacement in the Frenet frame. Each level retains the preceding
equations and uses the same transported pairs. The level number is one
more than the physical order.

| System | Equations added |
| --- | --- |
| P4 | The Riccati equation for the tilt $\sigma$ and $Q_2=C_{32}=Q_3=0$ |
| P5 | $C_{42}=C_{43}=Q_4=0$ |
| P6 | $C_{52}=C_{53}=C_{54}=Q_5=0$ |

[DefiniteCircle](statements/DefiniteCircle.md) uses P5 and just three
tests from the next order. The main work is an
[interval theorem](statements/PressureP5Rigidity.md). It fixes
$k,\tau,\sigma$ **before** using closure of the spatial curve.

## How the interval theorem works

In the disk calculations $K$ now denotes $k^2$ and $A$ is a real conic
parameter. Write $a=n/\omega$. The exceptional [conic arcs](statements/ThirdSpeedExclusion.md#conics-and-lower-waves)
have the form

$$
 \begin{gathered}
 K=A+\sqrt{A^2-1}\cos(2\omega(l-l_0)),\quad
 \sigma=\frac{Dk}{k\omega},\\
 \tau=I_2+(1-a)A\omega-\frac{\omega}{K},\qquad A>1 .
\end{gathered}
$$

The [proof](QS/Proofs/PressureP5Rigidity.lean) distinguishes the first
degree with a nonzero transported pair.

1. **Linear or quadratic.** The clock is the phase $\exp(il/g)$,
   where $2\pi g$ is the period in normalized arclength.
   A [dimension bound](statements/IndependentClockDimension.md) and
   [exclusion of independence](statements/IndependentClockExclusion.md)
   force algebraic dependence of curvature on the clock. The
   [field of the active pair](statements/ActiveClockField.md),
   [classification of early pairs](statements/EarlyPairConic.md) and
   [cubic frequency restriction](statements/ConicCubicFrequency.md)
   lead to full speed, $a=1$, with an active quadratic.
2. **Cubic.** The [cubic classification](statements/CubicPairConic.md)
   also allows $a=4/3$. The [index-three exclusion](statements/ThirdSpeedExclusion.md)
   rules this out using P5 alone. A first cubic thus gives a
   [half-speed subinterval](statements/CubicFirstConic.md), $a=2$.
3. **Particular through degree three.** For moving curvature,
   [algebraicity](statements/ParticularAlgebraicity.md) and the
   [analysis of places](statements/ParticularPlaces.md) give
   [one of the same two conics](statements/ParticularConics.md).
   At fixed curvature the [assembly](QS/Proofs/PressureP5Assembly.lean)
   can remove the quartic pairs while preserving P5, and
   [the fixed-curvature argument](QS/Proofs/QuarticRigidityConstant.lean)
   fixes torsion and tilt.

Why do the two remaining speeds fail? On either conic put
$b=kDk/\omega$. For $F$ now denoting any of $Q_5,C_{52},C_{53}$, the
[fifth-order calculation](statements/ConicFifthSlots.md) supplies
polynomials with

$$
 K^{10}F=p_F(K)-bq_F(K),\qquad b^2=2AK-K^2-1.
$$

This representation is unique on every open subinterval, including
one containing a turn. A nontrivial relation would make the quadratic
with two simple roots a rational square. Hence the vanishing of the
three rows makes **every** coefficient zero. In particular P6
[implies the condition $\Pi$](QS/Proofs/PressureP6Pi.lean) requiring
two coefficient combinations $H,L$ to vanish at full speed and one,
$B$, at half speed. This implication uses no $C_{54}$ equation.
But at [full speed](statements/FullSpeedTest.md) and
[half speed](statements/HalfSpeedTest.md) the indicated tests cannot
all vanish under P5. This eliminates the moving arcs.

There is a [quadratic example](statements/PressureP5Rigidity.md#active-quadratic)
with varying curvature satisfying P5 and failing $\Pi$. It concerns
the interval equations alone. See also the
[checked examples](#examples-of-the-interval-equations).

## From a circle to a rotation

Return to $K$ for the symmetry field. Choose the sign of the unit
normal $e$ so that $K$ agrees on $\Gamma$ with the rotation field
$R(x)=e\times(x-o)$, called $\mathbf v$ in the paper. The
[local rotation theorem](statements/CircleRotation.md) gives $K=R$
on a whole tube of flux surfaces. Its [proof](QS/Proofs/CircleTubeMain.lean)
uses the positive pairing near the axis and distinguishes two possibilities.

* An open interval with $a=0$ gives an [azimuthal field](statements/ResonantAzimuthal.md)
  and an actual rotation there. Continuation at nonzero pairing
  carries it to the inner end, where the orbit $\Gamma$ fixes its axis.
* Otherwise nonzero speed is dense near $\Gamma$.
  [Formal rotation](statements/FormalRotation.md) gives equality of all
  spatial derivatives of $K$ and $R$ along $\Gamma$. For smooth fields
  this still leaves a uniqueness problem. Three arguments address a
  [nonzero binormal Hessian entry](statements/BinormalTraceRotation.md)
  somewhere on the circle, a [binormal kernel](statements/BinormalKernelRotation.md)
  everywhere in rank one, and [rank zero](statements/ZeroHessianRotation.md).

[Propagation on an angular band](statements/PropagateRotation.md)
keeps the same rotation. At [nonzero pairing](statements/NonzeroPairingJoin.md),
strength variation supplies an orbit on the joining torus where
$(\mathbf B\times\nabla F)\cdot\nabla s\ne0$.
A [local uniqueness estimate](QS/Proofs/NonzeroJoinCarleman.lean),
divergence and the least periods give agreement on a patch of orbits.
On a nearby torus with nonzero speed every field line meets the patch,
and [analyticity in magnetic time](statements/MagneticTimeAnalytic.md)
carries agreement along the line. This uses smooth spatial fields.
Open intervals of zero speed are azimuthal. At
[zero pairing](statements/ZeroPairingJoin.md), agreement on one side
gives equality of all derivatives on the joining torus. This suffices
for agreement on a collar on both sides.

The [angular assembly](QS/Proofs/AngularAssembly.lean) now identifies
the action with rotation on the whole inner solid $W$, axis included.

## Crossing isodynamic surfaces

The [continuation theorem](statements/IsodynamicContinuation.md)
extends that rotation to all of $V$. At a possible endpoint of an
interval of symmetry, choose a smooth joint family $X_t$. On the known
side, [the rotation is a translation](statements/RotationIsTranslation.md)
in one primitive direction. Continue this direction across the endpoint.
The [resulting translation](statements/FamilyTranslation.md) with
generator $Z$ preserves $\mathbf B/F$ and the volume form weighted by
$F$. Whether it preserves $F$ itself is part of the problem.

The [continuation argument](statements/IsodynamicContinuation_of.md)
looks at $f_j=\partial_t^j(F\circ X_t)|_{t=t_0}$ as functions of the
two angles at the joining label $t_0$.

* If $f_0$ varies, the [varying case](statements/VaryingFrontier.md)
  returns to angular propagation.
* If $f_0$ is constant but some $f_j$ varies, the
  [first such derivative](statements/FiniteOrderCommonLine.md)
  identifies one direction preserving strength on both sides.
  The [finite-order argument](statements/FiniteOrderFrontier.md)
  [combines](statements/FiniteOrderFrontier_of.md) the two joins at
  [zero pairing](statements/IsodynamicZeroPairingJoin.md) and
  [nonzero pairing](statements/IsodynamicNonzeroPairingJoin.md).
  See the [common reference field](statements/IsodynamicJoinInputs.md),
  [four tests for high modes](statements/IsodynamicJoinTests.md) and
  [fixed-mode estimates](statements/IsodynamicJoinFixedModes.md).
* If every $f_j$ is constant, the [flat case](statements/FlatFrontier.md)
  allows even an interval of isodynamic surfaces. The constants need
  not vanish. The proof uses the [translation defects](statements/TranslationDefect.md),
  [geometry of the joining torus](statements/IsodynamicJoinGeometry.md)
  and [magnetic shear](statements/IsodynamicJoinShear.md).
  [Estimates on a thin strip](statements/FlatFrontierEstimates.md)
  measure the maximum $F_\tau$ of $|Z-R|$ there. [Summing](QS/Proofs/FlatFrontierSum.lean)
  the rotating mean, the high Fourier modes and the remaining fixed
  modes gives $F_\tau\le C F_\tau^{1+\eta}$ with $\eta>0$ at a level
  attaining the maximum. Since $F_\tau\to0$, a sufficiently thin strip
  must have zero departure.

In each case [agreement with the rotation](statements/SymmetryOfMatch.md)
extends the symmetry interval. Thus there is no interior endpoint.
Since $W\cup V=U$, the two symmetries with the same $o,e$ give the
claimed symmetry of the solid.

## The other conclusions

[QuasisymmetricMarking](statements/QuasisymmetricMarking.md) gives
a preferred meridian and longitude. Where strength varies, the
[helicity calculation](statements/PreferredHelicity.md) identifies
the winding pair about the core in every primitive representation as
$\pm(M,-N)$. A constant profile works in the preferred marking as well,
without determining the pair.

For the [force-free conclusion](QS/Proofs/ProfileForceFreeAssembly.lean),
any multiplier $\mu$ must equal
$(\nabla\times\mathbf B)\cdot\mathbf B/F$, so it is smooth.
Divergence of curl gives $\mathbf B\cdot\nabla\mu=0$ and rotation
invariance gives $R\cdot\nabla\mu=0$. These kill both tangential
derivatives wherever the vectors are independent. On open sets where
they are parallel, $\mu=0$. Continuity gives the tangential conclusion
everywhere. Constancy on the connected levels and local sections of
$s$ give a smooth function of the label on $s(V)$.

## Four theorems on analytic fields

[`QS.Rigidity`](statements/Rigidity.md) assumes quasisymmetry on every flux
surface. Four further statements assume it only on some surfaces, for a real
analytic field: [AnalyticRigidity](statements/AnalyticRigidity.md),
[AnalyticIntervalRigidity](statements/AnalyticIntervalRigidity.md),
[AnalyticOpenLine](statements/AnalyticOpenLine.md) and
[AnalyticAxisymmetry](statements/AnalyticAxisymmetry.md). Their proofs are
given here step by step, as Lean has them. The steps carry the labels A1 to
A12, B1 to B13 and C1.1 to C7. The same labels stand in the docstrings of
the Lean files.

Let $U,\Gamma,\mathbf B,p,s$ be an equilibrium with nested flux surfaces.
These are the hypotheses of `QS.Rigidity` without quasisymmetry
([`IsNestedEquilibrium`](QS/Defs/NestedEquilibrium.lean)). So $U$ is an open
solid torus. The field $\mathbf B$ and the pressure $p$ are smooth on $U$,
with $\nabla\cdot\mathbf B=0$, $(\nabla\times\mathbf B)\times\mathbf B=\nabla p$
and $\mathbf B\ne0$. The axis $\Gamma$ is a closed field line. On
$V=U\setminus\Gamma$ the label $s$ is smooth, positive and bounded, with
$\nabla s\ne0$ and $\mathbf B\cdot\nabla s=0$. Its levels $S_t$, $t\in J=s(V)$,
are compact and connected, and the sets $D_t=\Gamma\cup\{s\le t\}$ are compact
neighbourhoods of $\Gamma$ that shrink to it. A surface $S_t$ is
quasisymmetric if it has Boozer angles $(\vartheta,\varphi)$ in which
$|\mathbf B|=b(M\vartheta-N\varphi)$, with coprime integers $M,N$ and a smooth
periodic $b$ that may be constant. Analytic means real analytic.

| Lean statement | Field | Label | Quasisymmetric surfaces | Conclusion |
|---|---|---|---|---|
| [`QS.AnalyticRigidity`](QS/Statements/AnalyticRigidity.lean) | analytic on $U$ | analytic on $V$ | their labels accumulate at some $t_0\in J$ | (R) |
| [`QS.AnalyticIntervalRigidity`](QS/Statements/AnalyticIntervalRigidity.lean) | analytic on $U$ | analytic on $V$ | all $S_t$ with $t$ in a nonempty open interval $I\subset J$ | (R) |
| [`QS.AnalyticOpenLine`](QS/Statements/AnalyticOpenLine.lean) | analytic on $U$, some field line is not closed | smooth | their labels accumulate at some $t_0\in J$ or at $0$ | (R) |
| [`QS.AnalyticAxisymmetry`](QS/Statements/AnalyticAxisymmetry.lean) | analytic on $U$ | smooth | all $S_t$ with $t$ in a nonempty open interval $I\subset J$ | (A) |

(R) Every $S_t$, $t\in J$, is quasisymmetric. The axis $\Gamma$ is a circle,
and every rotation about the normal through its centre preserves $U$, the
field and each flux surface.

(A) There are a point $o$ and a unit vector $e$ such that the rotation field
$R(x)=e\times(x-o)$ commutes with the field on $U$:
$D\mathbf B(x)R(x)=e\times\mathbf B(x)$.

Below, the first statement is called the theorem on accumulating surfaces,
the second its interval form, the third the theorem for a field with an open
line, and the fourth the axisymmetry theorem. With a smooth label and closed field lines the
flux surfaces are not determined by the field, and (A) says nothing about
$\Gamma$, $U$ or the surfaces.

Each statement is deduced from the statement of `QS.Rigidity`, not from its
proof. Lean proves the implications

| Implication | File |
|---|---|
| `AnalyticRigidity_of : Rigidity → AnalyticRigidity` | [AnalyticRigidityReduction](QS/Proofs/AnalyticRigidityReduction.lean) |
| `AnalyticIntervalRigidity_of : AnalyticRigidity → AnalyticIntervalRigidity` | [AnalyticIntervalReduction](QS/Proofs/AnalyticIntervalReduction.lean) |
| `AnalyticOpenLine_of : Rigidity → AnalyticOpenLine` | [OpenLineReduction](QS/Proofs/OpenLineReduction.lean) |
| `AnalyticAxisymmetry_of : Rigidity → AnalyticAxisymmetry` | [AnalyticAxisymmetryReduction](QS/Proofs/AnalyticAxisymmetryReduction.lean) |

and four short modules, [AnalyticRigidity](QS/Proofs/AnalyticRigidity.lean),
[AnalyticIntervalRigidity](QS/Proofs/AnalyticIntervalRigidity.lean),
[AnalyticOpenLine](QS/Proofs/AnalyticOpenLine.lean) and
[AnalyticAxisymmetry](QS/Proofs/AnalyticAxisymmetry.lean), apply them to
`QS.Rigidity.proof`. The proof of the axisymmetry theorem also uses the proofs of
[RegularAngularAction](statements/RegularAngularAction.md) and
[ResonantAzimuthal](statements/ResonantAzimuthal.md) in step C1.5.

~~~mermaid
flowchart TD
  rig["QS.Rigidity"]
  ident["A1–A2 · Connected regular region<br/>Identity theorem for accumulating levels"]
  tests["A3–A5 · Normal current and ratio defects<br/>vanish on quasisymmetric surfaces, analytic"]
  angles["A6–A9 · Commuting frame, frame map<br/>Boozer angles from a tangent current"]
  single["A10–A12 · Quasisymmetry of a single surface<br/>from vanishing ratio defects"]
  first["AnalyticRigidity"]
  interval["AnalyticIntervalRigidity"]
  flow["B1–B4 · Analytic flow, persistent periods<br/>Closed lines spread"]
  dense["B5–B6 · An open line: tangent current<br/>Dense lines on its surface"]
  rank["B7–B8 · Accumulation at a label or at the axis<br/>Rank bound for strength histories"]
  hist["B9–B12 · Quasisymmetry on every surface<br/>with dense lines"]
  open["AnalyticOpenLine"]
  modes["C1 · Period, Fourier coefficients<br/>Invariants and their regular leaves"]
  band["C1.5 · Strength constant along the lines<br/>Resonant band"]
  inner["C2–C3 · Innermost set of an invariant"]
  line["C4 · The innermost set is one closed line"]
  fill["C5 · Quasisymmetric filling around that line"]
  none["C6 · Not all invariants are constant<br/>Brouwer's theorem on a section"]
  axi["AnalyticAxisymmetry"]

  tests & angles --> single
  ident & tests & single & rig --> first
  first --> interval
  flow & angles --> dense
  ident & angles --> rank
  dense & rank --> hist
  hist & tests & single & rig --> open
  flow & angles & single --> modes
  modes --> band & none
  none --> inner
  inner --> line
  line --> fill
  open & band & fill & rig --> axi
~~~

## Notation for the analytic theorems

Write $F=|\mathbf B|^2$ and $\mathbf J=\nabla\times\mathbf B$, and

$$
 Y=\frac{\mathbf B}{F},\qquad Y^\perp=\frac{\nabla s\times\mathbf B}{F},\qquad
 W_v=v_1Y+v_2Y^\perp\quad(v\in\mathbb R^2).
$$

The frame fields $W_v$ (in Lean `frameField B s v.1 v.2`) are tangent to the
flux surfaces. The two Boozer forms $\mathbf B\cdot dx$ and
$|\nabla s|^{-2}(\nabla s\times\mathbf B)\cdot dx$ take the constant values
$v_1$ and $v_2$ on $W_v$. Boozer angles on a surface are given by a joint
chart $X:\mathbb R^2\to S_t$, a covering with period lattice $(2\pi\mathbb Z)^2$
whose partial derivatives are frame fields, $\partial_iX=W_{a_i}(X)$, with
constant independent $a_1,a_2$. The slope of the strength in the direction
$v$ is $W_v(F)$, and the ratio defect is the determinant

$$
 E_v=Y(F)\,W_v\big(Y^\perp(F)\big)-Y^\perp(F)\,W_v\big(Y(F)\big)
$$

of the row of slopes $(Y(F),Y^\perp(F))$ and its derivative along $W_v$. The flow
of $Y$ is written $\Phi_\tau$. Its time is that of the magnetic one-form,
since $\mathbf B\cdot Y=1$. In part C, $T$ is the period of this flow,
$c_n$ are the Fourier coefficients of $F$ along the lines, $G$ is the
innermost set of C3.2 and $Z$ the field of C4.3. In part B, $T$ is a local
function of return times (B2, B3). $T_v$ is always a rotation.

## A. Accumulating surfaces and an analytic label

Here $\mathbf B$ is analytic on $U$, $s$ is analytic on $V$, and the labels of
the quasisymmetric surfaces accumulate at some $t_0\in J$. The surface
$S_{t_0}$ itself need not be quasisymmetric. On a quasisymmetric surface two
kinds of analytic functions vanish, the normal current
$\mathbf J\cdot\nabla s$ and the ratio defects $E_v$. By the identity theorem
they vanish on $V$. Conversely a compact connected surface on which they
vanish is quasisymmetric.

**A1. The regular region is connected.** The label, extended by $0$ on the
axis, is continuous on the connected solid $U$, so $J$ is an interval. The
label is an open map with connected levels, so the part of $V$ over any
interval of labels is connected: an open partition of it would descend to an
open partition of the interval. Only the nesting of the surfaces is used.
[NestedRegion](QS/Proofs/NestedRegion.lean): `isPreconnected_band`,
`isPreconnected_regular`, and the lemmas on the axis and the label that all
four proofs share.

**A2. The identity theorem for accumulating levels.** Let $g$ be analytic on
a connected open set and let $ds\ne0$ at a point $x$. If $g$ vanishes on the
levels of $s$ for values accumulating at $s(x)$, then $g=0$. On each line
through $x$ transverse to the level, $s$ is a local coordinate, so the zeros
of $g$ accumulate at $x$ and $g$ vanishes on the line near $x$. These lines
cover all points near $x$ outside the tangent plane of the level, so $g=0$
near $x$ by continuity, and then everywhere. The label need not be analytic
for this.
[AccumulatingLevels](QS/Lib/AccumulatingLevels.lean):
`zero_of_accumulating_levels`. For a flux label:
`eqOn_zero_of_accPt` in
[AnalyticRigidityReduction](QS/Proofs/AnalyticRigidityReduction.lean).

**A3. The current is tangent to a surface with Boozer angles.** In a joint
chart $X$ the rows $\mathbf B\cdot\partial_\vartheta X$ and
$\mathbf B\cdot\partial_\varphi X$ are constant. Differentiate each in the
other direction and subtract. The second derivatives of $X$ cancel and
$\mathbf J\cdot(\partial_\vartheta X\times\partial_\varphi X)=0$ remains, that
is $\mathbf J\cdot\nabla s=0$ on the surface. The chart is assumed $C^1$ only.
It is smooth because its derivative is a smooth frame field along the chart.
[AnalyticRigidityCurrent](QS/Proofs/AnalyticRigidityCurrent.lean):
`chart_contDiff`, `current_tangent`.

**A4. The ratio defects vanish on a quasisymmetric surface.** In a joint
chart the slopes are, up to a constant change of basis, the partial
derivatives of $f=F\circ X$, and $E_v$ is, up to a constant factor, the
determinant of $df$ and a
directional derivative of $df$. On a quasisymmetric surface $f$ is constant
in the direction $k=(N,M)$, so $df$ and all its derivatives annihilate $k$
and the determinant is zero.
[AnalyticRigidityDefect](QS/Proofs/AnalyticRigidityDefect.lean):
`chart_defect`, `exists_chart_null`, `ratioDefect_eq_zero`.

**A5. Analyticity.** The functions $\mathbf J\cdot\nabla s$ and $E_v$ are
analytic where the field and the label are and $\mathbf B\ne0$. Same file:
`analytic_current`, `analytic_ratioDefect`.

By A1 to A5, $\mathbf J\cdot\nabla s=0$ and $E_v=0$ on all of $V$. The
remaining steps concern a single compact connected level of a regular
function $s$ with $\mathbf B\cdot\nabla s=0$, on which these functions vanish.
They are used again in part C for the levels of other functions.

**A6. The frame commutes.** Where $\nabla\cdot\mathbf B=0$ and
$\mathbf J\cdot\nabla s=0$, any two frame fields commute, $[W_v,W_w]=0$. The
bracket is computed in three components. Differentiating
$W\cdot\nabla s=0$ and $\mathbf B\cdot W=v_1$ gives the components along the
normal and along the field, and the divergence gives the third.
[AnalyticRigidityBracket](QS/Proofs/AnalyticRigidityBracket.lean):
`frame_comm_at`, `frame_comm`.

**A7. The frame map.** Fix a point $x$ of the level and let $\xi(u)$, for
$u\in\mathbb R^2$, be the value at time one of the trajectory of $W_u$ from
$x$. Then $D\xi(u)v=W_v(\xi(u))$ for all $u,v$: the map $\xi$ is a frame
map. Rescaling time gives
this for $v=u$. In the other directions the difference solves a linear
differential equation along each ray, because the frame commutes, and it
vanishes at the origin.
[RadialFrame](QS/Lib/RadialFrame.lean): `fderiv_of_radial`.
[AnalyticRigidityFlow](QS/Proofs/AnalyticRigidityFlow.lean): `IsFrameMap`,
`exists_frameMap_on`.

**A8. The frame map is onto.** A frame map is a local diffeomorphism onto the
level: project by a left inverse of its derivative and adjoin $s$ to get
coordinates of space. Two frame maps that meet agree after a translation of
the plane. So their images are open and pairwise disjoint or equal, and on a
connected level one of them is everything.
[LevelImmersion](QS/Lib/LevelImmersion.lean): `level_immersion`.
[AnalyticRigidityChart](QS/Proofs/AnalyticRigidityChart.lean):
`IsFrameMap.translate_eq`, `range_frameMap`.

**A9. Boozer angles.** The periods of a frame map onto the level form a
discrete subgroup of the plane. A linear form that vanishes on the periods
descends to the compact level, has a maximum there, and is zero because the
frame map is open. So the periods span the plane and form a lattice. A linear
change of the plane takes it to $(2\pi\mathbb Z)^2$, and the frame map becomes
a joint chart. [PlanePeriods](QS/Lib/PlanePeriods.lean): `span_periods`,
`normalize_periods`. AnalyticRigidityChart: `exists_jointChart`.

**A10. A null direction.** Let $f$ be a $C^2$ function on the plane such that
$df$ and each of its directional derivatives are linearly dependent at every
point. Then one fixed nonzero vector is annihilated by $df$ everywhere. Near
a point where $df\ne0$ the kernel of $df$ is constant, by the quotient rule.
By the symmetry of the Hessian, $df$ is then constant along the kernel line
through the point, as far as the line goes. Two such lines in different
directions would meet in a point where $df$ has two kernels.
[ConstantDirection](QS/Lib/ConstantDirection.lean):
`exists_constant_direction`.

**A11. A periodic profile.** A smooth function on the square torus that is
constant along a fixed direction is a smooth periodic function of
$M\vartheta-N\varphi$ for coprime $M,N$. If the slope of the direction is
irrational the function is constant. If it is $N/M$ in lowest terms, the
restriction to a coordinate line has period $2\pi/M$ by Bézout's identity.
[PeriodicProfile](QS/Lib/PeriodicProfile.lean): `exists_periodic_profile`.

**A12. Quasisymmetry on a single surface.** On a compact connected level on
which $\nabla\cdot\mathbf B=0$ and the current is tangent there are Boozer
angles (A6 to A9). If all ratio defects vanish there as well, $F$ in these
angles has a null direction (A10), and $|\mathbf B|$ is a periodic profile in
a primitive phase (A11). So the field is quasisymmetric on the level.
[AnalyticRigiditySurface](QS/Proofs/AnalyticRigiditySurface.lean):
`exists_jointChart_of_current`, `quasisymmetricOn_iff_slope`,
`quasisymmetricOn_of_current_ratio`.

**The theorem on accumulating surfaces.** By A1 to A5 and A12 every flux surface is
quasisymmetric (`quasisymmetric_everywhere`). The equilibrium is then a
quasisymmetric filling, and `QS.Rigidity` gives the circle and the rotations
(`AnalyticRigidity_of`). A label in a nonempty open interval of
quasisymmetric labels is an accumulation point of such labels, which gives
the interval form (`accPt_quasisymmetricLabels`,
`AnalyticIntervalRigidity_of`).

## B. A field line that is not closed

Here $\mathbf B$ is analytic on $U$, the label is smooth, some point of $U$
lies on no closed field line, and the labels of the quasisymmetric surfaces
accumulate at some $t_0\in J$ or at $0$, that is at the axis. The ratio
defects need not be analytic, because they contain the label. Their place
is taken by the functions $F\circ\Phi_i$ for real $i$, the squared strength
after the time $i$ along the line, which are analytic on $U$.

**B1. The flow is analytic.** The flow of an analytic vector field is jointly
analytic in time and initial point. Near time zero a trajectory on $[0,t]$,
written as a path on the unit interval, solves an integral equation in the
space of continuous paths that depends analytically on $t$ and the initial
point, and the analytic inverse function theorem applies at the constant
path. Restarting along a trajectory gives all times. The same argument for
the field $(1,0,H)$ shows that $\int_0^tH(r,a,\Phi_rx)\,dr$ is analytic in
$(t,a,x)$. A trajectory of a field tangent to the flux surfaces stays on the
axis or on one compact surface, so $Y$ and $\mathbf B$ have complete analytic
flows on $U$. [AnalyticFlow](QS/Lib/AnalyticFlow.lean):
`IsFlow.analyticOnNhd`, `analyticOnNhd_intervalIntegral`.
[InvariantFlow](QS/Lib/InvariantFlow.lean): `AnalyticFlow`,
`exists_analyticFlow`. [OpenLineFlow](QS/Proofs/OpenLineFlow.lean):
`exists_Y_flow`, `closed_of_Y_return`.

**B2. Persistent periods.** A return time $t>0$ of $x$ is persistent if there
is an analytic function $T$ near $x$ with $T(x)=t$ and $\Phi_{T(y)}(y)=y$.
Near any return $\Phi_tx=x$ the scalar equation
$(\Phi_\tau y-y)\cdot\mathbf B(x)=0$ has a unique analytic solution
$\tau=T(y)$, and every nearby return has this time. So a positive limit of
persistent periods is persistent, by the identity theorem. If all points of
an open set return, some point has a persistent period: by Baire's theorem
the returns within one short time window are dense in an open subset.
[OpenLinePeriods](QS/Proofs/OpenLinePeriods.lean): `Persistent`,
`period_candidate`, `persistent_closed`, `persistent_start`.

**B3. The variation of a period.** By force balance the derivative of
$\mathbf B\cdot dx$ along $Y$ is $dp/F$, and $p$ is constant on field lines.
So

$$
 \mathbf B(\Phi_\tau x)\cdot D\Phi_\tau(x)v=\mathbf B(x)\cdot v
 +dp(x)v\int_0^\tau\frac{d\sigma}{F(\Phi_\sigma x)} .
$$

At a period this gives $dT=-\big(\int_0^T d\tau/F\big)\,dp$. On a compact
invariant neighbourhood $1/F$ and $dp$ are bounded, so the derivative of
$\log T$ is bounded by a constant that does not depend on the period.
[OpenLineVariation](QS/Proofs/OpenLineVariation.lean): `magnetic_pullback`,
`period_deriv`, `log_period_bound`.

**B4. Closed lines spread.** If one point has a persistent period, every
point of $U$ has one. As $U$ is open and connected, it is enough to pass
along segments in $U$. Follow a segment from the point. Among its points with
a persistent period within the bound of B3 there is a last one, by
compactness and B2, and its own analytic branch reaches further unless it is
the endpoint. So if all lines through some nonempty open set are closed, all
lines are closed. In other words, if one line is not closed, every nonempty open
subset of $U$ contains a point whose trajectory never returns.
[OpenLineSpread](QS/Proofs/OpenLineSpread.lean): `persistent_everywhere`,
`closed_spread`, `exists_injective`.

**B5. The current is tangent.** Force balance gives
$(\mathbf J\cdot\nabla s)\,\mathbf B=\nabla p\times\nabla s$, which is
divergence free, so $\mathbf J\cdot\nabla s$ is constant on field lines.
Where it is not zero, $p$ and $s$ are independent first integrals, and the
points near $x$ with the same values of $p$ and $s$ lie on one short arc of
the line through $x$. A trajectory that never returns comes back near a
limit point at widely separated times, which is impossible on one short arc.
So $\mathbf J\cdot\nabla s=0$ on such trajectories, and by B4 and continuity
on $V$. Every flux surface now has frame maps and Boozer angles (A6 to A9).
[OpenLineCurrent](QS/Proofs/OpenLineCurrent.lean): `current_everywhere`.

**B6. Dense lines.** In the coordinates of a frame map onto a flux surface
the flow of $Y$ is the translation along the first axis. The second
coordinates of the periods form a subgroup of the real line. If one line
never returns, two widely separated visits to a small chart give arbitrarily
small nonzero elements of this subgroup. So it is dense, and every field
line is dense in the surface.
[OpenLineDense](QS/Proofs/OpenLineDense.lean): `frame_flow`,
`dense_of_injective`.

**B7. Accumulation at a label or at the axis.** An analytic function on $U$
that vanishes on flux surfaces whose labels accumulate at an attained label
or at $0$ is zero. At an attained label this is A2. If the labels tend to
zero, take a segment in $U$ from a point of the axis to a regular point. The
label, extended by zero, is continuous on it, so the segment meets infinitely
many of the surfaces, and the identity theorem in one variable applies.
[OpenLineAccumulation](QS/Proofs/OpenLineAccumulation.lean):
`zero_of_accumulation`.

**B8. The rank bound.** In a frame map the flow is a translation, so the
differential of $F\circ\Phi_i$ on a frame vector at $x$ is the slope of $F$
in the same frame direction at $\Phi_ix$. On a quasisymmetric surface one
fixed nonzero frame vector annihilates $F$, hence every $F\circ\Phi_i$. So any
three of the gradients $\nabla(F\circ\Phi_i)$ are linearly dependent there.
Their determinant is analytic on $U$, so by B7 it vanishes on $U$. This is
the only use of the accumulating quasisymmetric surfaces.
[OpenLineRank](QS/Proofs/OpenLineRank.lean): `wave_slope`, `RankBound`,
`rank_of_accumulation`.

**B9. The criterion on a surface with dense lines.** If at one point some
nonzero frame vector annihilates all $F\circ\Phi_i$, the corresponding slope
of $F$ vanishes along the line through the point, hence on the surface, and
the field is quasisymmetric there. Otherwise, at each point of the surface
two of the functions $F\circ\Phi_i$ have independent differentials on the
tangent plane. With the label they are local coordinates of space, and their
values on the surface fill an open set of the plane.
[OpenLineCriterion](QS/Proofs/OpenLineCriterion.lean): `qs_of_common_null`,
`good_of_not_qs`, `pair_has_interior`.

**B10. The trace of a strength history.** The strength history of $x$ is the
function $\tau\mapsto F(\Phi_\tau x)$. Its trace for a pair $i,j$ is the set
of values of $(F\circ\Phi_i,F\circ\Phi_j)$ on the line through $x$. On a
surface with dense lines on which the field is not quasisymmetric, the
closure of some trace has interior, by B9. This property depends on the
strength history only. It excludes a point of the axis, a closed line and a
quasisymmetric surface, since in each case the closure of the trace lies in
the image of a differentiable curve.
[OpenLineTrace](QS/Proofs/OpenLineTrace.lean): `TraceInterior`,
`trace_of_not_qs`, `TraceInterior.off_axis`, `TraceInterior.injective`,
`TraceInterior.not_qs`.

**B11. Lowering the label.** At a point where
$(s,F\circ\Phi_i,F\circ\Phi_j)$ are local coordinates, follow the curve on
which the last two are constant. By the rank bound every other
$F\circ\Phi_k$ has its gradient in the span of these two, so it is constant
on the curve as well. The curve crosses the flux surfaces, so some point on a
lower surface has the same strength history.
[OpenLineTransport](QS/Proofs/OpenLineTransport.lean): `descend`.

**B12. The lowest point with a given history.** Suppose the field is not
quasisymmetric on a surface with dense lines, and let $x$ be a point of it.
The points inside this surface with the strength history of $x$ form a
compact set that does not meet the axis (B10). Take one with the smallest
label. Its line is not closed, so the lines of its surface are dense (B6) and
the field is not quasisymmetric there (B10). So local coordinates exist at
this point (B9), and B11 gives a point with the same history on a lower
surface, a contradiction. Hence, under the rank bound, the field is
quasisymmetric on every surface with dense lines.
[OpenLineMinimum](QS/Proofs/OpenLineMinimum.lean): `no_trace_interior`,
`qs_of_dense`.

**B13. The theorem for a field with an open line.** The surfaces through
trajectories that never return have dense lines (B6), and they fill a dense
subset of $V$ (B4). The field is quasisymmetric on them (B8, B12), so the
ratio defects vanish there (A4). They are continuous, so they vanish on $V$.
With the tangent current (B5), every surface is quasisymmetric (A12), and
`QS.Rigidity` applies.
[OpenLineReduction](QS/Proofs/OpenLineReduction.lean): `ratio_everywhere`,
`quasisymmetric_everywhere`, `AnalyticOpenLine_of`.

## C. All field lines closed

Here $\mathbf B$ is analytic on $U$, the label is smooth, and the field is
quasisymmetric on $S_t$ for all $t$ in a nonempty open interval $I\subset J$.
If some field line is not closed, part B applies. So let all field lines be
closed. The proof finds a closed field line $L$ and a new analytic label
around it, built from the field alone, for which a small solid torus around
$L$ is a quasisymmetric filling. `QS.Rigidity` applies there, and the
symmetry continues to $U$ by analyticity.

### C1. Period, Fourier coefficients, invariants

**C1.1. The period.** Every point has a persistent period (B4). The smallest
one, $T(x)$, is a positive analytic function on $U$ with
$\Phi_{T(x)}(x)=x$, constant on lines. Persistent periods are closed under
limits, also as the time tends to zero, since near time zero the only
returns are the trivial ones. If $T$ were not given near $x_0$ by the
analytic branch through $T(x_0)$, smaller persistent periods at nearby
points would converge to a persistent period of $x_0$ below $T(x_0)$.
[ClosedPeriods](QS/Proofs/ClosedPeriods.lean): `Period`, `period_exists`.

**C1.2. The gradient of the period.** By B3,
$dT=-\big(\int_0^Td\tau/F\big)\,dp$. So $dT$ and $dp$ vanish on the same
vectors. Same file: `Period.deriv`, `Period.dp_eq_zero`.

**C1.3. Fourier coefficients of the strength.** The waveform of $x$ is
$\vartheta\mapsto F(\Phi_{\vartheta T(x)}x)$, of period one, and

$$
 c_n(x)=\int_0^1F(\Phi_{\vartheta T(x)}x)\,e^{-2\pi in\vartheta}\,d\vartheta .
$$

The $c_n$ are analytic on $U$ (B1), $c_{-n}=\bar c_n$, and
$c_n(\Phi_\tau x)=e^{2\pi in\tau/T}c_n(x)$, so $Y(c_n)=(2\pi in/T)\,c_n$. If
$c_n=0$ on a closed line, $dc_n$ vanishes at all of its points or at none. A
vector annihilated by all $dc_n(x)$ is annihilated by $dF(x)$: the
differential of the waveform has the coefficients $dc_n$, and its value at
$\vartheta=0$ is $dF$. [UnitFourier](QS/Lib/UnitFourier.lean).
[ClosedModes](QS/Proofs/ClosedModes.lean): `mode_analytic`, `shift`,
`along_Y`, `propagate`, `recover`.

**C1.4. The constants on a surface.** Let $C$ be a compact connected level of
a regular function $m$ with $\mathbf B\cdot\nabla m=0$, on which the current
is tangent, so that $C$ has Boozer angles (A6 to A9). Then $p$ and $T$ are
constant on $C$. If a frame field $K=W_v$, formed with $m$ in place of $s$,
annihilates $F$ on $C$, it annihilates every $c_n$ on $C$: in a joint chart $K$ and $Y$
are constant directions, so the translation along $K$ preserves $F$ and
commutes with the flow, hence preserves the waveform.
[ClosedLeaf](QS/Proofs/ClosedLeaf.lean): `Period.constant_leaf`,
`Period.kill`.

**C1.5. Strength constant along the lines.** Either $Y(F)\ne0$ somewhere on
every surface of a smaller open interval $I_0\subset I$, or $Y(F)=0$ over all
of $I$. In the second case the strength still varies on the surfaces of some
interval, by the lemma on constant strength below. There the direction of
symmetry is that of the field, so by
[RegularAngularAction](statements/RegularAngularAction.md) and
[ResonantAzimuthal](statements/ResonantAzimuthal.md) the field lines over
this interval are circles about a common line and
$D\mathbf B\,R=e\times\mathbf B$ there. This identity is analytic and
continues to $U$, which is conclusion (A).
[ClosedBand](QS/Proofs/ClosedBand.lean): `varying_band`.

*The lemma on constant strength.* If the surfaces with labels in a nonempty
open set have Boozer angles, the strength is not constant on at least one of
them. On a surface with Boozer angles the pressure is constant. If the
strength were constant on all these surfaces, $\mathbf B\cdot\nabla F$ would
vanish there, and by analyticity on $U$. So $H=p+F/2$ would be constant on
field lines. Let $S_t$ be one of the surfaces. On it $H$ is constant. If $H$
has another value somewhere in $D_t$, its maximum or its minimum over $D_t$
is attained on a compact set of field lines in the interior of $D_t$. If not,
take a smaller flux surface as this set. On the set the acceleration
$(\mathbf B\cdot\nabla)\mathbf B=\nabla H$ vanishes. But a field line cannot
run straight inside a compact set. Follow it for a short time from a point
where $x\cdot\mathbf B$ is maximal.
[AnalyticConstantStrength](QS/Proofs/AnalyticConstantStrength.lean):
`no_constant_boundary`, `exists_varying_strength`.

**C1.6. Invariants.** From here on $Y(F)\ne0$ somewhere on each $S_t$,
$t\in I_0$. On such a surface the direction of symmetry
$K_t=A_tY+a_tY^\perp$ has $a_t\ne0$, and it annihilates all $c_n$ (C1.4). An
invariant is an analytic function on $U$ that is constant on $S_t$ for each
$t\in I_0$. (a) Invariants are constant on field lines. (b) The gradients
of two invariants are parallel on $U$. Both hold over $I_0$ and continue by
analyticity. (c) The period $T$ is an invariant by C1.4. The functions $c_0$,
$|c_n|^2$ and the real and imaginary parts of $c_l^n\,\bar c_n^{\,l}$ for
$l,n\ge1$ are invariants, because an analytic
function is an invariant as soon as its differential
vanishes on every vector $v$ on which the $dc_n$ look like a common
infinitesimal phase shift, $dc_n(v)=n\lambda\,c_n$ for one complex number
$\lambda$ and all $n$. A point is critical if the differentials
of all invariants vanish there. At a critical point $dp=0$, and if moreover
$dc_n=0$ for all $n>0$, then $dF=0$.
[ClosedData](QS/Proofs/ClosedData.lean): `Inv`, `ClosedData`.
[ClosedInvariants](QS/Proofs/ClosedInvariants.lean): `WaveBand`,
`WaveBand.tangent`, `parallel`, `invariant`, `weight`, `mixed`, `flat`.

**C1.7. Regular leaves.** A regular leaf of an invariant $m$ is a compact
connected set that is a whole level of $m$ in some open set on which
$\nabla m\ne0$. (a) It is a union of field lines, because $m$ is constant
on lines. (b) Every invariant is constant on it, since its gradient is
parallel to $\nabla m$ (C1.6). (c) The field is quasisymmetric on it with
the label $m$. Indeed, over $I_0$ the invariant is a smooth function of the
label, $m=g(s)$, so $\nabla m=g'(s)\nabla s$ there. Hence the normal current
$\mathbf J\cdot\nabla m$ and the ratio defects for the label $m$ vanish over
$I_0$, because they do for $s$ (A3, A4), and on $U$ by analyticity. Now A12
applies.
[Innermost](QS/Proofs/Innermost.lean): `Regular`, `Regular.capture`.
[InnerProfile](QS/Proofs/InnerProfile.lean): `profile`, `current`, `ratio`,
`regular_qs`, `regular_const`.

### C2. Tools

**C2.1. Separation.** A nonempty compact subset of an open set
$U\subset\mathbb R^n$ that is a coordinate hyperplane in a chart near each of
its points disconnects $U$. Locally the complement has two sides. The local
choices of a positive side form a two-sheeted covering of the simply connected space $\mathbb R^n$,
which has a section. So a locally constant function on the complement
distinguishes the two sides at every point.
[HypersurfaceSeparation](QS/Lib/HypersurfaceSeparation.lean): `exists_sign`,
`disconnects`.

**C2.2. Critical values.** A real analytic function on a finite-dimensional
space has at most countably many critical values. Where all derivatives of
positive order vanish the function is locally constant. Elsewhere the
critical points lie locally in a regular analytic hypersurface, and one
argues by induction on the dimension.
[AnalyticCriticalValues](QS/Lib/AnalyticCriticalValues.lean): `countable`.

**C2.3. Components of a regular level.** Near a point where $\nabla m\ne0$
there is an analytic chart whose first coordinate is $m-t$. So each
connected component of a compact level on which $\nabla m\ne0$ is a regular
leaf, and small neighbourhoods of its points are cut by it into two
connected sides. [InnerRegular](QS/Proofs/InnerRegular.lean): `level_chart`,
`component`.

**C2.4. Forward invariance.** Let $K$ be a closed set whose boundary is
locally a regular level $h=0$ of a $C^2$ function, with $K=\{h\le0\}$
nearby. If the derivative of $h$ along a $C^1$ field is nonpositive on the
boundary, no solution leaves $K$: near the boundary this derivative is at
most a constant times $h$ where $h\ge0$, and Grönwall's inequality applies.
[FlowBarrier](QS/Lib/FlowBarrier.lean): `traps_of_barrier`.

**C2.5. Connected sets.** If $C$ is connected and relatively closed in a
connected open set $U$, then $U$ without one component of $U\setminus C$ is
connected. The intersection of a decreasing family of nonempty compact
connected sets is nonempty and connected.
[ConnectedFills](QS/Lib/ConnectedFills.lean): `isConnected_fill`,
`isConnected_iInter_of_directed_compact`.

### C3. The innermost set

Fix an invariant $m$ that is not constant. Such an invariant exists by C6.

**C3.1. Filled leaves.** Fix a point of $U$, the outer point. For a regular
leaf $C=\{m=t\}$ that does not contain it, the outside of $C$ is the
component of $U\setminus C$ that contains the outer point, and the filled
leaf is $U$ without the outside. Suppose it lies in a compact subset of
$U$. Then (a) it is compact and connected, and (b) its boundary is $C$, and
near every point of $C$ it is one side of the leaf, $\{m\le t\}$ or
$\{m\ge t\}$, the same side along the whole leaf (C2.1, C2.3, C2.5).
(c) A regular leaf in the interior of a filled leaf has its own filled leaf
in that interior. (d) Such leaves exist: components of the levels of $m$
just inside the boundary. The
first filled leaf is $D_b$ for some $b\in I_0$ with $g'(b)\ne0$, where
$m=g(s)$ over $I_0$. Such a $b$ exists because $m$ is not constant.
[InnerSides](QS/Proofs/InnerSides.lean): `signed_side`.
[InnerShell](QS/Proofs/InnerShell.lean): `fill`, `Shell.nest`,
`Filled.next`, `first_shell`.

**C3.2. The innermost set.** Choose filled leaves
$\hat D_0\supset\hat D_1\supset\dots$, each in the interior of the one before, as
follows. Enumerate a countable basis of the topology. At stage $i$, if some
filled leaf inside $\hat D_i$ avoids the $i$-th basic set, take one that does.
Let $G=\bigcap_i\hat D_i$. Then $G$ is contained in every filled leaf that lies
inside all $\hat D_i$. So $G$ contains no regular leaf, since by C3.1 (c), (d)
there would be a filled leaf strictly inside it. It is compact, connected
and nonempty, and $U\setminus G$ is connected. The function $m$ is constant
on $G$: its value on the boundary of $G$ is the limit of its values on the
boundaries of the $\hat D_i$, and if $m$ took another value on $G$, some regular
value in between (C2.2) would be attained inside $G$, and a component of its
level would be a regular leaf in $G$ (C2.3). As $m$ is analytic and not
constant, $G$ has empty interior. A connected set that meets $G$ and leaves
it crosses the boundary of $\hat D_i$ for all large $i$. Hence every invariant, being
constant on these boundaries (C1.7), is constant on $G$.
[InnerSequence](QS/Proofs/InnerSequence.lean): `innermost`.
[Innermost](QS/Proofs/Innermost.lean): `Core`, `Core.hits`,
`Core.constant`. InnerProfile: `core_const`.

**C3.3. Differentials vanish.** The differential of every invariant vanishes
at every point of $G$. Otherwise the invariant would be larger on one ray
from the point and smaller on the opposite ray, and both rays meet the
boundary of the same $\hat D_i$, on which it is constant. So all points of $G$ are critical,
and $dT=0$ and $dp=0$ on $G$. Innermost: `Core.differential`.
InnerProfile: `core_flat`.

**C3.4. Arcs.** A connected set on which $m$ is constant and which meets $G$
lies in $G$. So $G$ is a union of field lines, and an analytic arc through a
point of $G$ lies in $G$ near the point or meets $G$ near it only at the
point. Innermost: `Core.capture`, `Core.arc`.

### C4. The innermost set is one line

Where $c_n\ne0$, $n\ge1$, write $c_n=|c_n|e^{2\pi in\theta}$. The phase
$\theta$ is defined locally up to a constant, and $Y(\theta)=1/T$. Lean does
not introduce $\theta$. It works with the vector $T\nabla\theta$
(`phaseVector`), the gradient of the real part of $dc_n/dc_n(Y)$.

**C4.1. Two cases for a line.** Let $L$ be a field line in $G$. Each $|c_l|$
is constant on $G$, so $c_l$ vanishes on $G$ or has no zero there.
Case (i): some $c_l$, $l\ge1$, vanishes on $G$ with $dc_l\ne0$ on $L$.
Case (ii): otherwise some $c_n$, $n\ge1$, has no zero on $G$. If all of them
vanished on $G$, then $dc_l=0$ on $L$ for all $l\ge1$, so $dF=0$ and
$dp=0$ on $L$ (C1.6), and the closed line $L$ would be run through without
acceleration. In case (ii), $\nabla F=T\,Y(F)\,\nabla\theta$ on $L$: at a
critical point $dc_l=2\pi il\,c_l\,d\theta$ for all $l$, from the invariants
$|c_n|^2$ and $c_l^n\bar c_n^{\,l}$, and C1.3 recovers $dF$.
[ClosedPhase](QS/Proofs/ClosedPhase.lean): `phase_slope`, `kill_strength`.
[InnerAxis](QS/Proofs/InnerAxis.lean).

**C4.2. A field without zero.** Let $L$ be a closed line of critical points
on which $c_n\ne0$ and $\nabla F=T\,Y(F)\,\nabla\theta$. Then
$\mathbf B\ne T\nabla\theta$ at each point of $L$. The form
$(\mathbf B-T\nabla\theta)\cdot dx$ is carried along $L$ by the flow, because
$dp=dT=0$ there (B3). If it vanished at one point, then
$\mathbf B=T\nabla\theta$ on $L$, so $\nabla F$ and the acceleration
$(\mathbf B\cdot\nabla)\mathbf B=\nabla F/2$ would be parallel to
$\mathbf B$ along $L$. But a closed curve whose acceleration is parallel to
its velocity does not exist: look at a maximum of
$x\cdot\mathbf B/|\mathbf B|$.
[ClosedTransverse](QS/Proofs/ClosedTransverse.lean): `no_straight_axis`,
`phase_ne`, and `data`, the proof of `ClosedData`.

**C4.3. The field $Z$.** On $\{c_n\ne0\}$ let

$$
 Z=Y\times T\nabla\theta=\frac TF\,\mathbf B\times\nabla\theta
$$

(`phaseField`). (a) It is analytic, orthogonal to $\mathbf B$ and to
$\nabla\theta$, and $\mathbf B\times Z=\mathbf B-T\nabla\theta$. So $Z=0$
exactly where $\mathbf B=T\nabla\theta$. (b) On a level of a regular function
$m$ on which $c_n\ne0$ and some nonzero frame field for $m$ annihilates
$c_n$, the product $Z\cdot\nabla m$ is constant. There is such a frame field
on the regular leaves of an invariant (C1.7, C1.4) and on $S_t$, $t\in I_0$
(C1.6). ClosedPhase:
`phase_cross`, `phase_const`, `phase_analytic`.

**C4.4. A slice through each line.** For each line $L\subset G$ and
$x\in L$ there are a flow box at $x$ and an analytic arc $k$ through $x$,
transverse to the field, such that the points of $G$ near $x$ are those on
the lines through the points of $k$ in $G$. In case (i) let $u$ be the real
or imaginary part of $c_l$ with $\nabla u(x)\ne0$. Then $G$ lies on
$\{u=0\}$, and $k$ is the curve $u=0$ in a surface transverse to the field.
In case (ii) the field $Z$ is defined near $G$, has no zero on $L$ (C4.2),
and $Z\cdot\nabla m$ is one number on the boundary leaf of $\hat D_i$ for all
large $i$. So $Z$ or $-Z$ does not point out of $\hat D_i$ for infinitely many
$i$ and is trapped in $G$ (C2.4). An integral curve of $Z$ that touches $G$ then stays
in $G$ (C3.4), and $k$ is the integral curve through $x$. It lies in $G$.
[InnerBox](QS/Proofs/InnerBox.lean): `box`.
[InnerZeroMode](QS/Proofs/InnerZeroMode.lean): `zero_slice`.
[InnerTrapped](QS/Proofs/InnerTrapped.lean): `Core.trapped_slice`.

**C4.5. One line.** By C3.4 the arc of a slice lies in $G$, and $G$ is a
surface near $x$, or it meets $G$ only at $x$, and $G$ is the line through
$x$ near $x$. If the first held at every point, $G$ would be a compact
surface and would disconnect $U$ (C2.1), against C3.2. So the second holds
for some line $L$. Then $L$ is open and closed in the connected set $G$, so
$G=L$. Case (ii) is excluded for it, so some $c_l$, $l\ge1$, vanishes on
$G$ with $dc_l\ne0$ there. In C4.4, C4.5 and C5 Lean uses the flow of
$\mathbf B$ instead of that of $Y$. [InnerLine](QS/Proofs/InnerLine.lean): `Slice`,
`Core.slice_cases`, `Core.single`. InnerAxis: `core_axis`.

### C5. A quasisymmetric filling around the line

Let $G$ be the line of C4.5 and $c=c_l=u+iv$ the coefficient that vanishes
on it. Put $w=u^2+v^2$ and

$$
 j=\frac{(\nabla u\times\nabla v)\cdot\mathbf B}{F}.
$$

**C5.1.** $\nabla u\times\nabla v=j\,\mathbf B+\dfrac{\pi l}{T}\,\nabla w\times\mathbf B$.
This follows from $\mathbf B(u)=-(2\pi l/T)Fv$ and
$\mathbf B(v)=(2\pi l/T)Fu$ (C1.3).
[InnerJacobian](QS/Proofs/InnerJacobian.lean): `Pair`, `Pair.decompose`.

**C5.2.** $j$ is an invariant. On $S_t$, $t\in I_0$, the direction of
symmetry $K_t$ annihilates $u$ and $v$, so
$(\nabla u\times\nabla v)\times K_t=0$. With C5.1 and $\nabla w$ a multiple of
$\nabla s$ this expresses $j$ by quantities that are constant on the surface.
InnerJacobian: `Pair.jac_inv`.

**C5.3.** $j\ne0$ on $G$. Let $\nabla u(x)\ne0$ at $x\in G$. Take two
analytic curves through $x$: the arc $k$ on which $u=0$, which meets $G$ only
at $x$, and a curve $q$ with $u(q(t))=t$. Both leave $G$, so both meet the
boundary leaf of $\hat D_i$ for all large $i$, on which $|c|$ and $j$ are constant.
Suppose $j(x)=0$. Then $dj(x)=0$ (C3.3), so $j=o(t)$ on $q$, while
$|c|\ge|t|$ there. On $k$, where $c=iv$, C5.1 gives
$\alpha v'=\beta v+\gamma j$ along the arc, with analytic vector coefficients
$\alpha,\beta,\gamma$ and $\alpha(0)\ne0$. If the analytic function $v$ is not
identically zero on the arc, it has a zero of finite order at $0$, so $v'/v$
has a pole, and the identity forces $|v|<|j|$ near $0$ where $v\ne0$. So
$|c|=|v|\le|j|$ on $k$ near $x$ in all cases, and $|j|<|c|$ on $q$ near $x$
outside $x$. On a common leaf these two estimates contradict each other.
[InnerRank](QS/Proofs/InnerRank.lean): `Pair.arc_gt`, `Pair.rank`.
InnerZeroMode: `Coordinates`.

**C5.4. Coordinates.** Where $j\ne0$ the field
$(\nabla v\times\mathbf B)/((\nabla u\times\nabla v)\cdot\mathbf B)$ increases
$u$ at unit speed and keeps $v$ fixed, and the same with $u$ and $v$
interchanged. On the compact line both flows exist for a uniform time. Let
$\gamma$ be the trajectory of $\mathbf B$ that runs through the line.
Moving from $\gamma(\phi)$ first in $u$ by
$\operatorname{Re}\zeta$ and then in $v$ by $\operatorname{Im}\zeta$ gives an
analytic map $E(\phi,\zeta)$ on $\mathbb R\times\{|\zeta|<\varepsilon\}$ with
$c(E(\phi,\zeta))=\zeta$. Its derivative is invertible, and
$E(\phi,\zeta)=E(\phi',\zeta')$ exactly when $\zeta=\zeta'$ and $\phi-\phi'$
is a multiple of the period of $\gamma$: the coordinates $u,v$ recover
$\zeta$, and undoing the two flows recovers the point of the line.
[InnerShift](QS/Proofs/InnerShift.lean): `lifts`.
[InnerTube](QS/Proofs/InnerTube.lean): `Tube`, `tube`.

**C5.5. The filling.** The image $U'$ of $E$ is an open solid torus. On
$U'\setminus G$ the function $w$ takes the values $0<w<\varepsilon^2$, has
nonzero gradient, and $\mathbf B\cdot\nabla w=0$. Its levels are images of a
segment times a circle, compact and connected, and the sets
$G\cup\{w\le t\}$ are compact neighbourhoods of $G$ that shrink to it. Each
level is a regular leaf of the invariant $w$, so the field is quasisymmetric
on it with the label $w$ (C1.7). Hence $(U',G,\mathbf B,p,w)$ satisfies all
hypotheses of `QS.Rigidity`.
[InnerSolid](QS/Proofs/InnerSolid.lean): `Tube.solid`, `Tube.surface`.
[InnerFoliation](QS/Proofs/InnerFoliation.lean): `Tube.label`,
`Tube.filling`, `exists_filling`.

**C5.6. End of the case.** `QS.Rigidity` on $U'$ gives rotations $T_v$ with
$\mathbf B(T_vx)=Q_v\mathbf B(x)$ on $U'$. Differentiating at $v=0$ gives
$D\mathbf B\,R=e\times\mathbf B$ on $U'$. Both sides are analytic on the
connected set $U$, so the identity holds on $U$.
[AnalyticAxisymmetryReduction](QS/Proofs/AnalyticAxisymmetryReduction.lean):
`Inner.infinitesimal`, `Inner.extend_rotation`.

### C6. Not all invariants are constant

Suppose every invariant is constant on $U$.

**C6.1. A field without zero.** Then $T$ is constant, so $dp=0$ on $U$
(C1.2), and every point is critical. Some $c_n$, $n\ge1$, is not zero, since
$Y(F)\ne0$ somewhere, and $|c_n|$ is a positive constant. As in C4.1,
$\nabla F=T\,Y(F)\,\nabla\theta$ on $U$, and by C4.2 and C4.3 the analytic
field $Z$ has no zero on $U$. [ClosedCases](QS/Proofs/ClosedCases.lean).

**C6.2. An invariant region.** Fix $b\in I_0$. The product $Z\cdot\nabla s$
is one number on $S_b$ (C4.3). After a change of sign $Z$ does not point out
of $D_b$, so no solution of $Z$ leaves $D_b$ (C2.4).
[ClosedDisk](QS/Proofs/ClosedDisk.lean).

**C6.3. A disk.** Fix $z\in S_b$ and let
$\Delta=\{\operatorname{Im}(c_n/c_n(z))=0\}$. It is an analytic surface
transverse to the field, and $Z$ is tangent to it. On $S_b$ the function
$c_n$ is constant along the direction of symmetry, so through each point of
$\Delta\cap S_b$ there is a circle that is open in $\Delta\cap S_b$: a compact
orbit of the real line is a circle. Take a field tangent to $\Delta$ along
which $s$ grows at the constant rate $b$. Its backward flow carries the
circle through $z$ to all smaller labels. The surface $\Delta$ meets the axis in isolated points, and
near each of them it stays connected when the point is removed. So the circles shrink
to one point of the axis and fill a closed disk, which is open in
$\Delta\cap D_b$. [PhaseCircle](QS/Proofs/PhaseCircle.lean): `phase_circle`.
[CircleOrbit](QS/Lib/CircleOrbit.lean), [RadialDisk](QS/Lib/RadialDisk.lean),
[ConeDisk](QS/Lib/ConeDisk.lean),
[PuncturedSection](QS/Lib/PuncturedSection.lean).
[SectionDisk](QS/Proofs/SectionDisk.lean): `section_disk`.

**C6.4. Contradiction.** The flow of $Z$ maps the disk to itself for short
times. By Brouwer's theorem it has a fixed point for each such time. As the
time tends to zero, these points accumulate at a zero of $Z$, against C6.1.
Brouwer's theorem for the
disk is proved directly: without a fixed point the displacement has a
continuous argument on the disk, which on the boundary circle would agree
somewhere with the polar angle. There the image would lie outside the disk.
[BrouwerDisk](QS/Lib/BrouwerDisk.lean): `fixed_point`.
[DiskFlow](QS/Lib/DiskFlow.lean): `exists_zero_on_disk`.
[ClosedDisk](QS/Proofs/ClosedDisk.lean): `no_section`.
[ClosedCases](QS/Proofs/ClosedCases.lean): `WaveBand.nonconstant`,
`closed_cases`.

### C7. The axisymmetry theorem

If some field line is not closed, every label of $I$ is an accumulation
point of quasisymmetric labels, so the theorem for a field with an open line
gives rotations that preserve the field on $U$, and (A) follows as in C5.6.
If all lines are closed, C1.5 gives (A) directly or an interval $I_0$ as in
C1.6. Then some invariant is not constant (C6), and C3 to C5 give (A).
AnalyticAxisymmetryReduction: `AnalyticAxisymmetry_of`.

## Witnesses of the analytic theorems

Each statement has a witness: a Lean proposition that one concrete field
satisfies all its hypotheses. All four use the varying-pressure filling. In
cylindrical coordinates $(R,\varphi,z)$, with $q=R^2$ and any real $p_0$,

$$
\begin{gathered}
 s=(q-1)^2+qz^2,\qquad U=\{s<1/4\},\qquad \Gamma=\{q=1,\ z=0\},\\
 \mathbf B=-2Rz\,e_R+R^{-1}e_\varphi+(4(q-1)+2z^2)\,e_z,\qquad p=p_0-10s .
\end{gathered}
$$

In Cartesian coordinates the label is a polynomial, and the field is a
rational function whose only denominator is $q$. On $U$ one has $q>1/2$, so
both are analytic there. Every surface is quasisymmetric, $J=(0,1/4)$, and
$\nabla p\ne0$ on $V$.

| Witness | Data | Proof |
|---|---|---|
| [`AnalyticIntervalRigidity_witness`](QS/Statements/AnalyticIntervalRigidity_witness.lean) | the filling above, $I=(0,1/4)$ | [proof](QS/Proofs/AnalyticIntervalRigidity_witness.lean) |
| [`AnalyticRigidity_witness`](QS/Statements/AnalyticRigidity_witness.lean) | the same, $t_0=1/8$ | [proof](QS/Proofs/AnalyticRigidity_witness.lean) |
| [`AnalyticAxisymmetry_witness`](QS/Statements/AnalyticAxisymmetry_witness.lean) | the label $h\circ s$ with $h(t)=t+e^{-1/(t-1/8)}$ for $t>1/8$ and $h(t)=t$ otherwise, $I=(0,h(1/4))$. This label is smooth and not analytic. | [proof](QS/Proofs/AnalyticAxisymmetry_witness.lean) |
| [`AnalyticOpenLine_witness`](QS/Statements/AnalyticOpenLine_witness.lean) | the label $h\circ s$, $t_0=1/8$, and a field line that is not closed | [proof](QS/Proofs/AnalyticOpenLine_witness.lean) |

For the open line: on the surface $s=r^2$ write $R^2=1+r\cos\alpha$. Counted
in full turns, the azimuth advances by
$A(r)=\frac1{8\pi}\int_0^{2\pi}(1+r\cos\alpha)^{-3/2}\,d\alpha$ during one
turn of $\alpha$. This is continuous with $A(0)=1/4$ and $A(r)>1/4$ for
$r>0$, so it is irrational for some $r$, and the lines on that surface do
not close.

## Where the large calculations enter

The large finite computations mainly serve the rank-one and definite
disk arguments. A useful way to read them is to start at a theorem that
uses a polynomial identity, follow the proof that its inputs come from
the differential equations, then inspect the identity itself. For
example, in the conic calculations, a table can give a quotient by a
known relation. Lean checks the equality **before** setting the relation
to zero. A wrong quotient would fail this check. Many identities are
proved by `decide +kernel`, which reduces the decision procedure in the
Lean kernel. The [generator index](gen/README.md) is for readers who
want to locate the source of a table.

### Transverse kernel

The [six raw rows](QS/Proofs/TransverseInvSystem.lean) come from
the disk recurrence. The fourth-degree [tangent](QS/Data/TransverseInvRawTangent.lean),
[normal](QS/Data/TransverseInvRawNormal.lean) and
[area](QS/Data/TransverseInvRawArea.lean) terms enter
[the comparison for $R_{43}$](QS/Data/TransverseInvRawR43.lean).
[`Flow.correct`](QS/Proofs/TransverseInvCorrect.lean) turns the
first four rows into [four polynomials](QS/Data/TransverseInvEquations.lean)
$Q,C,M,N$ by differential subtractions. The bounded case also needs the
other two raw rows. The [constant-curvature proof](QS/Proofs/TransverseInvConstant.lean)
uses [rescaled jets](QS/Data/TransverseInvScaledJets.lean) to test
[pole equations](QS/Data/TransverseInvPole.lean) at the origin and
isotropic points.

For varying curvature, the [signed leading terms](QS/Data/TransverseAlgSignedHeads.lean)
allow either choice of square root of $-1$. At a fast pole the
[extraction](QS/Proofs/TransverseAlgTableRows.lean) of twenty Laurent
coefficients leads to a [triangular solve](QS/Data/TransverseAlgTaylorSolve.lean)
and an [elimination](QS/Data/TransverseAlgEliminate.lean) used to
[exclude a branch](QS/Proofs/TransverseAlgBranch.lean). The
[projective directions](QS/Proofs/TransverseAlgFamilies.lean) enter
[the proof of algebraicity](QS/Proofs/TransverseInvPath.lean).
Here are the [local tests](QS/Proofs/TransverseInvTests.lean) in the
polar charts.

| Local argument | Sample coefficient check |
| --- | --- |
| [Resonance in the unit case](QS/Proofs/TransverseInvTerminal.lean) | [Signed cancellations](QS/Data/TransverseInvSignedForms.lean) |
| [Zero curvature](QS/Proofs/TransverseEndSlowFinal.lean) | [Slow substitution](QS/Data/TransverseEndSlowRules.lean) |
| [Bounded decay](QS/Proofs/TransverseEndBounded.lean) | [Fourth-degree slices](QS/Data/TransverseEndSliceFour.lean) |
| [Fast pole](QS/Proofs/TransverseEndFastLocal.lean) | [Speed defects](QS/Data/TransverseEndForceElimination.lean) |
| [Linear end](QS/Proofs/TransverseEndLinear.lean) | [Mixed profile](QS/Data/TransverseEndMixRemove.lean) |
| [Lift](QS/Proofs/TransverseEndLift.lean) | [Second-order terms](QS/Data/TransverseEndSecond.lean) |

### Binormal kernel

The [reduction](QS/Proofs/RankMixedRows.lean) extracts coefficients
from [the sources](QS/Data/RankRowsSources.lean) and differentiates
[the triangular solutions](QS/Data/RankMixedCubic.lean).
[The slice with zero mixed cubic](QS/Proofs/RankMixedLowSlice.lean)
uses the lower rows. For $e\ne0$, the [exact cubic equation](QS/Proofs/RankMixedLowThree.lean)
retains $(w/6)D^2 R_{20}$ until $R_{20}=0$ is imposed on the arc.
The [cubic](QS/Proofs/RankMixedLowThreeOne.lean) and
[quartic](QS/Data/RankMixedQuartic.lean) comparisons then give
[polynomials on jets](QS/Data/RankMixedRowData.lean).

The [moving-arc argument](QS/Proofs/MixedArcFinish.lean) uses
[curve expansions](QS/Data/MixedArcCurveRows.lean),
[orders at poles](QS/Data/MixedArcOrders.lean) and
[two simultaneous weights](QS/Data/MixedArcWeights.lean).
When the leading poles of $x^2$ and $y^2$ cancel, the
[differentiated compatibility equation](QS/Data/MixedArcCompatibility.lean)
enters the [angular equation](QS/Proofs/MixedArcFrame.lean).
[Three roots](QS/Proofs/MixedArcRoots.lean) survive the leading
equations. A [common Taylor comparison](QS/Data/MixedArcAngularJets.lean)
and [separate obstructions](QS/Proofs/MixedArcHigh.lean) rule out all three.

### Pole calculations shared by the two ranks

Transverse rank one and the algebraicity argument for particular
solutions in rank two share [six differential equations](QS/Proofs/AlgStarSection.lean).
The [inputs](QS/Data/AlgStarInputs.lean) include two pressure polynomials
and an additional pole condition. [Normalization](QS/Proofs/AlgStarN.lean)
identifies a signed pressure expression with $3/4$ of the common
residual before differentiation. The [mixed products](QS/Proofs/AlgStarMixed.lean)
are checked as [integer linear combinations](QS/Data/AlgStarMixed.lean)
with the extra condition used for the second product.

[`AlgStarDirect`](QS/Proofs/AlgStarDirect.lean) substitutes
[six recursively computed series](QS/Proofs/AlgStarCompute.lean)
through degree 22 and checks the pole condition at degree 12.
The [common tests](QS/Proofs/AlgStarTests.lean) give the
[transverse products](QS/Proofs/TransverseCenterProducts.lean) and
[tests for the particular case](QS/Proofs/AlgFastBranchStarTests.lean).
At a different expansion point the
[transport equations](QS/Proofs/AlgSecondaryTransport.lean) leave
a coefficient of order eight free, requiring
[three further relations](QS/Proofs/AlgSecondaryExtra.lean).

For [large tilt at the origin](QS/Proofs/LargeTiltSeries.lean),
[finite comparisons](QS/Lib/LargeTiltSeriesFinite.lean) use
[nine identities](QS/Data/LargeTiltSeries.lean) through index 22
in half-units. The [classification](QS/Lib/LargeTiltSeriesClassify.lean)
determines the free coefficients and
[uniqueness](QS/Lib/LargeTiltSeriesUnique.lean) fixes the whole arc.

### Classifying the lower equations

* **Constant curvature.** With $x=-n\sigma$ and $T=\tau-I_2+n/k^2$,
  an [elimination](QS/Proofs/QuarticRigidityEliminate.lean) from
  [quadratic](QS/Data/QuarticRigidityJetQ2.lean) and
  [cubic](QS/Data/QuarticRigidityJetC32.lean) equations gives an
  algebraic relation for $x,T$. The [bounded-$T$ argument](QS/Proofs/QuarticRigidityBounded.lean)
  uses derivatives through order eight. The [weighted sum](QS/Data/QuarticRigidityBoundSum.lean)
  isolates $-414720nx^{10}$. [At $T=0$](QS/Proofs/QuarticRigidityLine.lean)
  the rest has degree below ten, precluding infinitely many values of $x$.
* **Particular solutions.** The [pole classification](QS/Proofs/ParticularPlacePole.lean)
  uses eight Bézout identities. Three [spin comparisons](QS/Proofs/PlaceMixtureJCheck.lean),
  three [half-speed comparisons](QS/Proofs/PlaceMixtureHalfCheck.lean)
  and two [linear comparisons](QS/Proofs/PlaceMixtureLineCheck.lean)
  exclude the unwanted combinations of local data.
* **Quartic terms.** The [coefficient checks](QS/Lib/PressureQuarticKeyChecks.lean)
  identify the last pivot using
  $72([uv^3]P_v-4[v^4]P_u)=360C_{43}$ before the free correction.
  The [quartic columns](QS/Proofs/ClockDiskInputCharts.lean)
  enter both the particular and the clock arguments. See the
  [weight and parity checks](QS/Lib/ClockDiskInputWeightFour.lean)
  and the [conditional identity for $Q_4$](QS/Lib/ClockDiskInputQ4.lean).
* **Ordinary poles with a clock.** The [local classification](QS/Proofs/ClockCurveExclusionLocalP5.lean)
  uses a [leading balance](QS/Lib/ClockOrdinaryPoleComparison.lean).
  For divergent spin, [the joint check](QS/Lib/ClockOrdinaryPoleDivergentCheck.lean)
  of four equations and [elimination](QS/Lib/ClockOrdinaryPoleDivergentPlan.lean)
  reduce polynomials of degrees 8 and 11 to a nonzero constant.
* **Mixed poles with a clock.** Starting at [order six](QS/Lib/ClockMixedJetEight.lean),
  [`ClockProfileSteps`](QS/Proofs/ClockProfileSteps.lean) checks a current
  and five pairs of increments per profile. [`ClockProfileIdentity`](QS/Proofs/ClockProfileIdentity.lean)
  checks two pivots and identifies seven projected polynomials.
  [Bounds on minors](QS/Lib/ClockProfileBounds.lean) and
  [modular tests](QS/Data/ClockSylvesterTests.lean) with
  [Sylvester matrices](QS/Lib/ClockSylvesterApplication.lean)
  yield [both exclusions](QS/Lib/ClockMixedPoleProjection.lean).

The mixed-pole identities and the shared series substitution above
account for much of the [build cost](README.md#how-to-check-it).
The two largest individual memory measurements were 383 GiB for
`ClockProfileIdentity` and 338 GiB for `AlgStarDirect`.

### Conics and the fifth-order tests

For each speed the [recurrence](QS/Lib/ConicRecurrence.lean) starts at
the pressure sources. [Column checks](QS/Lib/ConicColumns.lean) represent
a positive integer multiple of $K^{10}$ times each lower row by a
polynomial in $K,\eta$, with $z=-Dk/\omega$ and $\eta=kz=-b$.
They use $k^2+k^{-2}+z^2=2A$ and the reciprocal relations.
[Coefficient extraction](QS/Lib/ConicSlots.lean) accounts for both the
shift by ten and the sign of the odd terms. Integer combinations of
coefficients give the inputs of the final arithmetic arguments.

| Conic type | Lower rows | Combinations | Exclusion |
| --- | --- | --- | --- |
| Full speed, quadratic | [Jets](QS/Data/FullSpeedLowerJets.lean) | [Pivots](QS/Data/FullSpeedPivots.lean) | [FullSpeedTest](QS/Proofs/FullSpeedTest.lean) |
| Half speed, cubic of index one | [Jets](QS/Data/HalfSpeedLowerJets.lean) | [Pivots](QS/Data/HalfSpeedPivots.lean) | [HalfSpeedTest](QS/Proofs/HalfSpeedTest.lean) |
| Type $4/3$, cubic of index three | [Jets](QS/Data/ThirdSpeedLowerJets.lean) | [Pivots](QS/Data/ThirdSpeedPivots.lean) | [ThirdSpeedExclusion](QS/Proofs/ThirdSpeedExclusion.lean) |

For the first two cases we also need the
[identification of $H,L,B$](QS/Proofs/ConicFifthSlots.lean). It is
important that these are the actual coefficients of the reconstructed
rows. Here is how to trace that identification.

1. [Isolate](QS/Proofs/FifthLinear.lean) the unknown fifth-degree
   displacement and [solve the linear step](QS/Proofs/FifthResponse.lean).
   [Transposition](QS/Proofs/FifthTransfer.lean) gives
   [weights](QS/Data/FifthStencil.lean) to apply directly to its forcing
   terms.
2. Check the [full-speed](QS/Data/FifthShapeFull.lean) and
   [half-speed](QS/Data/FifthShapeHalf.lean) shapes against the recurrence
   through order four, keeping the free coefficients. The half-speed lower
   rows use this same degree-four shape.
3. Form the [kinematic factors](QS/Data/FifthKinematics1.lean) and
   [products](QS/Proofs/FifthProducts.lean), then contract the needed
   coefficients with the weights for
   [$H$](QS/Data/FifthSumH.lean), [$L$](QS/Data/FifthSumL.lean) and
   [$B$](QS/Data/FifthSumB.lean). The higher coefficients and transported
   quartics remain free in these checks.
4. [Extend the scalar sources](QS/Proofs/FifthSources.lean) and
   [check the changes of variables](QS/Proofs/FifthRecode.lean)
   using the conic relation and $B_{03}=0$. The [application](QS/Proofs/FifthApply.lean)
   recovers the [three specified polynomials](QS/Defs/ConicFifthValues.lean)
   before eliminating the lower variables. These have 388, 496 and 90
   terms and denominators 270, 540 and 60 respectively. Digit $i$ in
   base 256 encodes the exponent of input $i$ in `FifthValues.point`.

The last step in each exclusion is a checked sum of polynomial products.
The [conversion lemma](QS/Lib/CertStep.lean) justifies changing variables.

* At [full speed](QS/Proofs/FullSpeedTestChain.lean), $H=0$ eliminates
  a fourth pole before using $L=0$. The two [certificates](QS/Data/FullSpeedTestCert.lean)
  for the two wave choices give nonzero constants.
* At [half speed](QS/Proofs/HalfSpeedTestChain.lean), $B=0$ gives the
  relation used to eliminate $\omega^2$. The [certificate](QS/Data/HalfSpeedTestCert.lean)
  would force $A^2(A^2-1)^2(36A^2+25)=0$, impossible for $A>1$.
* For [type $4/3$](QS/Proofs/ThirdSpeedExclusionChain.lean) the
  weights already cancel the quartic coefficients in P5. The
  [certificate](QS/Data/ThirdSpeedExclusionCert.lean) would force
  $A^7(A^2-1)^2=0$.

### Examples of the interval equations

[The two examples](QS/Proofs/PressureP5Rigidity_witness.lean) separate
the roles of closure and the fifth-order tests. The
[particular helix](QS/Proofs/QuarticExampleHelix.lean) satisfies P6.
For the [moving quadratic](QS/Proofs/ClockQuadraticExample.lean),
[a positive root](QS/Proofs/ClockQuadraticExampleRoot.lean) between
$689/1000$ and $690/1000$ specifies
[the polynomial data](QS/Data/ClockQuadraticExample.lean).
The [recurrence](QS/Lib/ClockQuadraticExample.lean) reconstructs the
shape and the [kernel calculation](QS/Proofs/ClockQuadraticExampleChecks.lean)
checks the columns. The [reduction proof](QS/Proofs/ClockQuadraticExampleSound.lean)
and [identification of the inputs](QS/Proofs/ClockQuadraticExampleInputs.lean)
give P5. The full-speed exclusion then gives failure of $\Pi$.

Two other calculations use related evaluation code.
The [linear example](QS/Proofs/ClockLinearExampleSound.lean) uses a
fourth-power condition. [`QuarticExample.root`](QS/Proofs/QuarticExampleRoot.lean)
establishes a root in $[531/1000,532/1000]$ and signs for
[a separate set of profiles](QS/Data/QuarticExample.lean).
The latter check covers the root and signs alone.
