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
