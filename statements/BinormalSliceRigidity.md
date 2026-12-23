# Binormal rigidity on the true strength slice

[Lean statement](../QS/Statements/BinormalSliceRigidity.lean) ·
[Proof](../QS/Proofs/BinormalSliceRigidity.lean) ·
[Example](../QS/Proofs/BinormalSliceRigidity_witness.lean) ·
[Proof guide](../PROOF.md)

When the mixed cubic vanishes, the periodic equations alone lead to a
possible travelling wave. A strength slice of the actual disk rules it
out, even if the remaining minimum is flat to all orders.

## Theorem

Take any angular filling, oriented core data and rank-one signature
as in [RankOneDisk](RankOneDisk.md), with any of its normalized physical disks
and their reconstructed rows. Assume L with $e=0$. Thus $H_2=x^2/2$
and $H_{xyy}(0)=H_{yyy}(0)=0$ in strength and area coordinates.
Then the arclength curvature and torsion are constant.

Here are the intermediate moment conclusions. The same conclusions
about the moments and the necessary travelling wave hold for smooth
periodic data in gauge L with $e=0$, using just the tilt equation and
the rows through degree three. Use the state variables

$$
 w=k^2,\quad x=Dk/k,\quad y=\tau-I,\quad m=-s,\quad r=x^2+y^2 .
$$

Then $d_3=0$ and $E=r+w/4$ is a positive constant. With
$g_*=2E^2-2I^2E$, $\lambda=2I$ and $C=2I-P$, use
[$S,G,\mathcal T$](PeriodicMomentRigidity.md) with $g=g_*$. In particular
$\mathcal T=G/w-Cy-mDS$. Set

$$
 (p_0,p_1,p_2,p_3)=(3H_{31}/4,H_{22}/2,3H_{13}/4,3H_{04}).
$$

We have $Dw=2wx,\ Dm=1+2y/w$ and on $r>0$,

$$
 \begin{aligned}
 D^2 S &=w[p_1+2p_2m+p_3(m^2+w^{-2})],\\
 D\mathcal T &=w[p_0+2p_1m+p_2(m^2+w^{-2})]-DS .
 \end{aligned}
$$

The extra drift in $Dm$ accounts for $-DS$.
If $k$ varies, there are real constants $v,c$ on the whole line with

$$
 Dx=cy/w-w/4,\qquad Dy=-cx/w,\qquad 2y=v+c/w .
$$

## Scope of the physical conclusion

The exclusion of this wave uses the actual disk, including the smooth
mean-zero transported $\rho$ and the strict minimum of $H$.
Return to disk coordinates $(x,y)$. On $x=0,y=t$ put
$u=H_y,\ b_*=H_x,\ h_*=H_{xx}$ and
$\delta_1=|H|+|u|+|b_*|+|u'|+|b_*'|$, with primes in $t$.
Recenter the radial gauge along these curves. With the arclength
derivative and Frenet quantities of each curve the scalar estimate is

$$
 4\partial_l E+w\{h_*'-2s b_*''+(s^2+w^{-2})u''\}=O(\delta_1).
$$

The pure cubic now contributes $(ws^2+w^{-1})u''$. It cannot be
discarded just because $j=0$ at the original center. The relative
[defect bounds](SingularDefectBounds.md) control the multiplier
on this slice. The [three independent tests](../QS/Proofs/RankSlicePhysical.lean)
$1,s,s^2+w^{-2}$ and the [energy estimate](../QS/Proofs/SliceDriftClose.lean)
would force $H(0,t)=0$
for all small $|t|$, contradicting strictness. This argument requires
no finite order in the kernel direction.

## Witnesses

For each pressure offset use the physical radial example of
[RankOneDisk](RankOneDisk.md#witnesses), including the whole disk. It has
$H_{04}=1$, $e=0$, $I=1/2$, $k=1$, $\tau=s=0$.
In particular the drift cancels with $2y/w=-1$ and $r>0$.

A local example illustrates the travelling wave before imposing
periodicity and strict nesting. On some open interval about zero there
are smooth data in gauge L with
$H=x_{\rm disk}^2/2$ through degree five, $I=0$, $P=-9$,
$k(0)=1$, $x(0)=1$, $s(0)=0$, $Dk>0$, satisfying the tilt equation
and all the rows through degree three. Take $v=0,c=1$, so
$y=1/(2w)$ and $Dx=y/w-w/4$. The initial energy is $3/2$.
The two free functions at degrees two and three obey their prescribed
derivatives locally. No period, closure or filling is asserted for this example.
