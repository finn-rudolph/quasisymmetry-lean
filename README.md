# Quasisymmetric MHD equilibria with nested flux surfaces are axisymmetric

All proofs and all Lean code in this repository were developed by AI.

Link to the paper: [https://arxiv.org/abs/2612.38852](https://arxiv.org/abs/2612.38852)

This is the Lean proof of Theorem 1 in the paper. It says that for MHD
equilibria which are quasisymmetric on every flux surface, the magnetic
axis is a circle, and every rotation about the normal through its centre
preserves the domain, the magnetic field and every flux surface.

The repository also has Lean proofs of four theorems on
[analytic fields](#analytic-fields), which need quasisymmetry only on some
of the flux surfaces.

## The theorem

Let $U\subset\mathbb R^3$ be an open solid torus with a smooth, nowhere
zero magnetic field $\mathbf B$ and smooth scalar pressure $p$ satisfying

$$
\nabla\cdot \mathbf B=0,\qquad (\nabla\times \mathbf B)\times \mathbf B=\nabla p.
$$

Let $\Gamma$ be a simple closed field line. On $U\setminus\Gamma$ let $s$
be a smooth, positive, bounded flux surface label with $\nabla s\ne0$ and
$\mathbf B\cdot\nabla s=0$. For each attained value $t$, the level
$S_t=\{x\in U\setminus\Gamma:s(x)=t\}$ is compact and connected. The levels
up to and including $t$, together with $\Gamma$, form a compact
neighbourhood of $\Gamma$. Arbitrarily small labels occur and the levels
shrink to $\Gamma$ as $t\to0$.

On each $S_t$ assume there are [Boozer angles](statements/Rigidity.md#boozer-angles)
$(\vartheta,\varphi)$. These are $C^1$ angular coordinates in which the
one-forms $\mathbf B\cdot dx$ and
$|\nabla s|^{-2}(\nabla s\times\mathbf B)\cdot dx$ have constant coefficients.
Quasisymmetry means that in such coordinates

$$
|\mathbf B|=b(M\vartheta-N\varphi),\qquad \gcd(|M|,|N|)=1.
$$

Here $b$ is smooth and $2\pi$-periodic. The angles, integers and profile
can be chosen separately on each surface. Neither the pressure nor the
toroidal flux has to serve as the label. Constant pressure and isodynamic
surfaces (constant $|\mathbf B|$) are allowed.

Then for some centre $o$, unit normal $e$ and radius $r>0$,

$$
\begin{gathered}
\Gamma=\{x:(x-o)\cdot e=0,\ |x-o|=r\},\\
T_v U=U,\qquad \mathbf B(T_v x)=Q_v \mathbf B(x),\qquad T_v S_t=S_t,
\end{gathered}
$$

for every $v\in\mathbb R$, $x\in U$ and attained $t$. Here $Q_v$ rotates
vectors about $e$ by angle $v$ and $T_v x=o+Q_v(x-o)$. These are the
first two conclusions of `QS.Rigidity`.

Lean also proves that strength varies on every level sufficiently close to
the axis. Where it varies, the coprime pair in the preferred meridian and
longitude coordinates is $(M,N)=\pm(1,0)$. Isodynamic surfaces also admit
these preferred angles, although a constant profile singles out no helicity.
The theorem leaves open whether such a surface occurs. If
$\nabla\times \mathbf B=\lambda \mathbf B$ throughout $U$, then $\lambda$ is
a smooth function of $s$ off the axis.

The paper's theorem on analytic fields quasisymmetric on an interval is
formalized [below](#analytic-fields) for an analytic flux label, as
`QS.AnalyticIntervalRigidity`. If the label is only smooth,
`QS.AnalyticAxisymmetry` proves that the field is axisymmetric. This says
nothing about the domain or the flux surfaces. The paper's theorem on a
smooth field that loses its symmetry is outside this formalization. So is
its example of quasisymmetry through third order.

The [full statement and example](statements/Rigidity.md) give the exact
winding conventions and all six conclusions. [PROOF.md](PROOF.md) explains
how the proof gets from one surface at a time to a symmetry of the whole
solid torus.

## What to read

To check that the formal proposition says this, start with
[`QS.Rigidity`](QS/Statements/Rigidity.lean) and follow its eight local
dependencies.

- [QuasisymmetricFilling](QS/Defs/QuasisymmetricFilling.lean) collects the
  hypotheses. [Filling](QS/Defs/Filling.lean) defines the solid and its levels.
- [Curves](QS/Defs/Curves.lean), [Equilibrium](QS/Defs/Equilibrium.lean)
  and [Space](QS/Defs/Space.lean) define the axis, force balance, force-free
  profile and vector calculus.
- [LeafAngles](QS/Defs/LeafAngles.lean) gives the two angle equations.
  [Marking](QS/Defs/Marking.lean) fixes the windings and helicity.
  [Rotation](QS/Defs/Rotation.lean) defines the spatial symmetry.

Lean checks the [proof](QS/Proofs/Rigidity.lean) against that proposition.
The [mathematical statements](statements/) correspond to [Lean propositions](QS/Statements/)
built from [definitions](QS/Defs/). The [proofs](QS/Proofs/) use
[supporting lemmas](QS/Lib/) and [tables](QS/Data/). Lean checks identities
involving the actual table entries and their application in the proof.
You need neither Python nor trust in the [generators](gen/README.md) to
check the theorem.

## The witness

Lean also checks a second statement,
[`QS.Rigidity_witness`](QS/Statements/Rigidity_witness.lean). It says that one
concrete magnetic field satisfies **all** hypotheses of `QS.Rigidity`. None
is left out or weakened.

The purpose is to show that the theorem is not about nothing. If the
hypotheses contradicted each other, for example through a mistake in a
definition, no field would satisfy them. The theorem would then be true for
trivial reasons, and Lean would accept its proof all the same. A single
example rules this out. It does not show that the definitions mean what they
should. For that, read the files listed above.

The example is the field of a straight wire along the $z$-axis, restricted
to a solid torus around the unit circle. In cylindrical coordinates
$(R,\varphi,z)$ and for any constant $p_0$,

$$
\begin{gathered}
\mathbf B=e_\varphi/R,\qquad p=p_0,\qquad s=(R^2-1)^2+R^2z^2,\\
U=\{s<1/4\},\qquad \Gamma=\{R=1,\ z=0\}.
\end{gathered}
$$

Lean also verifies directly what the theorem predicts here. The axis $\Gamma$
is a circle, and the rotations about the $z$-axis preserve the domain, the
field and every flux surface. The proof of `QS.Rigidity` does not use the witness.

The pressure in this example is constant. A
[second example](statements/AngularRigidity.md#witnesses) on the same solid
torus has varying pressure. It satisfies the hypotheses of an intermediate
theorem, [angular rigidity](statements/AngularRigidity.md).

## Analytic fields

Now let $\mathbf B$ be real analytic on $U$, and keep everything else as in
[the theorem](#the-theorem) except Boozer angles and quasisymmetry. Both are
assumed only on the flux surfaces named below. Lean checks four statements.

- [`QS.AnalyticIntervalRigidity`](statements/AnalyticIntervalRigidity.md).
  Let $s$ be real analytic on $U\setminus\Gamma$ and let $S_t$ be
  quasisymmetric for every $t$ in a nonempty open interval of labels. Then
  every flux surface is quasisymmetric, the axis is a circle, and the
  rotations $T_v$ satisfy the three equations above.
- [`QS.AnalyticRigidity`](statements/AnalyticRigidity.md). Let $s$ be real
  analytic as before. The same conclusion holds if the labels of the
  quasisymmetric surfaces accumulate at the label of some flux surface.
- [`QS.AnalyticOpenLine`](statements/AnalyticOpenLine.md). Let $s$ be
  smooth and let some field line not be closed. The same conclusion holds
  if the labels of the quasisymmetric surfaces accumulate at the label of
  some flux surface or at $0$, that is at the axis.
- [`QS.AnalyticAxisymmetry`](statements/AnalyticAxisymmetry.md). Let $s$ be
  smooth and let $S_t$ be quasisymmetric for every $t$ in a nonempty open
  interval of labels. Then for some point $o$ and unit vector $e$ the
  rotation field $R(x)=e\times(x-o)$ commutes with the field,

$$
D\mathbf B(x)\,R(x)=e\times\mathbf B(x)\qquad(x\in U).
$$

The last statement is about the field alone. It does not say that the axis
is a circle or that the rotations preserve the domain or the flux surfaces.
The [statement page](statements/AnalyticAxisymmetry.md#what-the-theorem-does-not-claim)
explains why.

To check that the formal propositions say this, read the four files
[AnalyticRigidity](QS/Statements/AnalyticRigidity.lean),
[AnalyticIntervalRigidity](QS/Statements/AnalyticIntervalRigidity.lean),
[AnalyticOpenLine](QS/Statements/AnalyticOpenLine.lean) and
[AnalyticAxisymmetry](QS/Statements/AnalyticAxisymmetry.lean). Besides the
eight definition files listed [above](#what-to-read) they depend on three
more. [NestedEquilibrium](QS/Defs/NestedEquilibrium.lean) has the setting
without quasisymmetry, the set of labels of quasisymmetric surfaces, closed
field lines and the commutation with a rotation field. Of
[RegularBand](QS/Defs/RegularBand.lean) only `IsBandInterval` is used, a
nonempty open interval of labels, and of
[RotationMatch](QS/Defs/RotationMatch.lean) only `rotationField`.

Each of the four is deduced from the statement of `QS.Rigidity`, in modules
that do not import its proof. The interval form is deduced from
`QS.AnalyticRigidity`, the other three directly from `QS.Rigidity`:
[`QS.AnalyticRigidity_of`](QS/Proofs/AnalyticRigidityReduction.lean),
[`QS.AnalyticIntervalRigidity_of`](QS/Proofs/AnalyticIntervalReduction.lean),
[`QS.AnalyticOpenLine_of`](QS/Proofs/OpenLineReduction.lean) and
[`QS.AnalyticAxisymmetry_of`](QS/Proofs/AnalyticAxisymmetryReduction.lean).
[PROOF.md](PROOF.md#four-theorems-on-analytic-fields) gives these proofs
step by step. The steps have labels, and the same labels stand in the
comments of the Lean files.

Each statement has a witness in the sense [above](#the-witness):
[`QS.AnalyticRigidity_witness`](QS/Statements/AnalyticRigidity_witness.lean),
[`QS.AnalyticIntervalRigidity_witness`](QS/Statements/AnalyticIntervalRigidity_witness.lean),
[`QS.AnalyticOpenLine_witness`](QS/Statements/AnalyticOpenLine_witness.lean)
and
[`QS.AnalyticAxisymmetry_witness`](QS/Statements/AnalyticAxisymmetry_witness.lean).
All four use the second example mentioned above, with varying pressure. Its
label is a polynomial, and its field is a rational function without poles on
the domain, so both are analytic. For the two statements with a smooth
label the label is replaced by a smooth function of it, and the witness says
that the new label is not analytic. For `QS.AnalyticOpenLine` it also says
that some field line is not closed.

## How to check it

Install Git and the Lean toolchain manager `elan`. From the repository
root, run the following commands. The [toolchain](lean-toolchain) and
[manifest](lake-manifest.json) pin Lean and Mathlib. The last command
here checks just the nine files above and their external dependencies.

~~~sh
lake exe cache get
lake build QS.Statements.Rigidity
~~~

**The full proof needs a large-memory machine.** With Mathlib prebuilt,
an earlier clean build of the two targets below took **4 h 8 min** on 16 cores
(32 threads) of an Intel Xeon Platinum 8580 with local storage, using 38 CPU
hours and peaking at **833 GiB** of memory. Allow about 20 GB of disk space.
[`ClockProfileIdentity`](QS/Proofs/ClockProfileIdentity.lean) used 383 GiB
and [`AlgStarDirect`](QS/Proofs/AlgStarDirect.lean) used 338 GiB. Lake can
run them concurrently. Use local storage and plan for overlapping jobs.
The longest dependency chain took 3.9 h.

~~~sh
lake build QS.Proofs.Rigidity QS.Proofs.Rigidity_witness
lake env lean --stdin <<'LEAN'
import QS.Proofs.Rigidity
import QS.Proofs.Rigidity_witness
#print axioms QS.Rigidity.proof
#print axioms QS.Rigidity_witness.proof
LEAN
~~~

The first proof is the theorem, the second is [the witness](#the-witness).
For each proof expect just these three axioms, possibly in a different order.

~~~text
'QS.Rigidity.proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'QS.Rigidity_witness.proof' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The four theorems on analytic fields are checked in two parts. The first
part does not need the proof of `QS.Rigidity`. Its first command builds the
four statements. Its second command builds the four deductions listed
[above](#analytic-fields) and the four witnesses. With everything they
import from this repository, these eight targets are 208 modules. None of
them is a table.

~~~sh
lake build QS.Statements.AnalyticRigidity QS.Statements.AnalyticIntervalRigidity \
  QS.Statements.AnalyticOpenLine QS.Statements.AnalyticAxisymmetry
lake build QS.Proofs.AnalyticRigidityReduction QS.Proofs.AnalyticIntervalReduction \
  QS.Proofs.OpenLineReduction QS.Proofs.AnalyticAxisymmetryReduction \
  QS.Proofs.AnalyticRigidity_witness QS.Proofs.AnalyticIntervalRigidity_witness \
  QS.Proofs.AnalyticOpenLine_witness QS.Proofs.AnalyticAxisymmetry_witness
~~~

The second part applies the deductions to `QS.Rigidity.proof`. It needs the
full build above and adds 81 small modules to it.

~~~sh
lake build QS.Proofs.AnalyticRigidity QS.Proofs.AnalyticIntervalRigidity \
  QS.Proofs.AnalyticOpenLine QS.Proofs.AnalyticAxisymmetry
lake env lean --stdin <<'LEAN'
import QS.Proofs.AnalyticRigidity
import QS.Proofs.AnalyticIntervalRigidity
import QS.Proofs.AnalyticOpenLine
import QS.Proofs.AnalyticAxisymmetry
import QS.Proofs.AnalyticRigidity_witness
import QS.Proofs.AnalyticIntervalRigidity_witness
import QS.Proofs.AnalyticOpenLine_witness
import QS.Proofs.AnalyticAxisymmetry_witness
#print axioms QS.AnalyticRigidity.proof
#print axioms QS.AnalyticIntervalRigidity.proof
#print axioms QS.AnalyticOpenLine.proof
#print axioms QS.AnalyticAxisymmetry.proof
#print axioms QS.AnalyticRigidity_witness.proof
#print axioms QS.AnalyticIntervalRigidity_witness.proof
#print axioms QS.AnalyticOpenLine_witness.proof
#print axioms QS.AnalyticAxisymmetry_witness.proof
LEAN
~~~

Expect the same three axioms for each of the eight.

Lean's own kernel has rechecked all five theorems from scratch with
`lake comparator`, including the parts of Mathlib they use. They rely only
on the axioms `propext`, `Quot.sound` and `Classical.choice`.

This repository is licensed under the [Apache License 2.0](LICENSE).
