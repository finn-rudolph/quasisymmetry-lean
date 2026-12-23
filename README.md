# Quasisymmetric MHD equilibria with nested flux surfaces are axisymmetric

All proofs and all Lean code in this repository were developed by AI.

This is the Lean proof of Theorem 1 of Finn Rudolph's paper of the same
title. In the magnetohydrodynamic equilibria described below, the magnetic
axis is a circle. Every rotation about the normal through its centre
preserves the domain, the magnetic field and every flux surface.

TODO: link to the paper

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

The paper's other two theorems, on analytic fields quasisymmetric on an
interval and on a smooth field that loses its symmetry, are outside this
formalization. So is its example of quasisymmetry through third order.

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

All proofs and the Lean code were written by AI.

This repository is licensed under the [Apache License 2.0](LICENSE).
