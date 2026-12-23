# A circle in physical units at rank one

[Lean statement](../QS/Statements/RankOneCircle.lean) ·
[Proof](../QS/Proofs/RankOneCircle.lean) ·
[Example](../QS/Proofs/RankOneCircle_witness.lean) ·
[Proof guide](../PROOF.md)

The three rigidity arguments on a rank-one disk give a common geometric
conclusion after undoing the similarity used to normalize the disk.

## Theorem

In any [angular filling](AngularRigidity.md) with any
[oriented core data](CoreActionExtension.md), suppose the common
[signature of the Hessian of the primitive](PrimitiveRanks.md)
has rank one, with either sign. Then there is a periodic, once-around
arclength parametrization $\eta$ of $\Gamma$ in the direction
$B/|B|$ with constant positive curvature $\kappa$ and zero torsion
in the [Frenet convention](ClosedFrenetCircle.md). In the
original physical space, for some center $o$ and unit vector $n$,

$$
 \Gamma=\{u:(u-o)\cdot n=0,\quad |u-o|=1/\kappa\}.
$$

The normalized curvature and torsion are constant by the applicable
branch of [RankOneDisk](RankOneDisk.md), namely
[V](TransverseKernelRigidity.md), [L with $e\ne0$](BinormalMixedRigidity.md)
or [L with $e=0$](BinormalSliceRigidity.md).
For the disk similarity $S(u)=\epsilon d u$, $\eta(l)=S^{-1}\gamma(dl)$ has curvature
$d k(dl)$ and torsion $\epsilon d\tau(dl)$. Closure in space gives
zero torsion by the [closure theorem](ClosedFrenetCircle.md). The claim allows a flat remaining minimum and
arbitrary pressure slope, including globally constant pressure.

## Witnesses

The positive examples are the two fillings of [RankOneDisk](RankOneDisk.md#witnesses).
For a negative signature and different physical units, take **each**
of the [two examples](PrimitiveRanks.md#witnesses) at any $p_0$.
At $u=-2x$ take the field $-2B(x)$, pressure $4(p_0-\Psi(x))$,
label $\Psi(x)$, primitive $-8\Psi(x)$ and generator $e_z\times u$.
There is an angular filling on a small open solid about the horizontal
circle of radius two, with label interval $(0,b)$ for some $b>0$.
The pairing is $4$, the primitive speed is $-8$, $F_0=4$ and
$\Psi_0=0$. The common primitive signature is rank one with sign $-1$.
