# The angular defect and its smooth primitive

[Lean statement](../QS/Statements/AngularDefect.lean) ·
[Proof](../QS/Proofs/AngularDefect.lean) ·
[Example](../QS/Proofs/AngularDefect_witness.lean) ·
[Proof guide](../PROOF.md)

Averaging around the angular action separates the invariant part of the
magnetic one-form from a multiple of $d\Psi$. The coefficient of this
difference stays smooth even where $d\Psi$ vanishes.

## Given data and averages

Take any [angular regular band](JointBoozerAtlas.md#setting) and any
$\Phi,K,\Psi,A,a$ satisfying the [action conditions](RegularAngularAction.md#theorem).
Write $A$ also for the spatial pairing $B\cdot K$, which equals $A(s)$ on $V$.
Put

$$
 F=|B|^2,\qquad J=\operatorname{curl}B,\qquad
 \alpha_x(w)=B(x)\cdot w,\qquad \lambda=\frac{J\cdot B}{F}.
$$

For a scalar $f$ and a covector field $\eta$ use the pullback means

$$
 \bar f(x)=\frac1{2\pi}\int_0^{2\pi} f(\Phi_v x)\,dv,\qquad
 \bar\eta_x(w)=\frac1{2\pi}\int_0^{2\pi}
     \eta_{\Phi_v x}\big(D\Phi_v(x)w\big)\,dv .
$$

Here $D\Phi_v$ acts on the spatial argument. The Lie derivative is the
derivative of pullback at time zero. In particular,

$$
 (\mathcal L_K\alpha)_x(w)
 =DB(x)K(x)\cdot w+B(x)\cdot DK(x)w.
$$

Define the defect and the weighted integral by

$$
 h=\bar\lambda-\lambda,\qquad
 r_h(x)=-\frac1{2\pi}\int_0^{2\pi} v\,h(\Phi_v x)\,dv .
$$

## Theorem

The means $\bar\lambda,\bar\alpha$ and the scalars $h,r_h$ are smooth on $V$.
On this entire domain one has

$$
 dA+\frac A F\,dp+\bar\lambda\,d\Psi=0,\qquad
 \mathcal L_K\alpha=-h\,d\Psi,\qquad Bh=0,\qquad \bar h=0,
$$

$$
 Kr_h=-h,\qquad Br_h=0,\qquad \overline{r_h}=0,\qquad
 \alpha-\bar\alpha=r_h\,d\Psi .
$$

The covector identities hold on every spatial vector. In the original regular
label the smooth coefficient $h_s=a(s)h$ satisfies

$$
 \mathcal L_K\alpha=-h_s\,ds,\qquad Bh_s=0.
$$

On each torus with $a(t)=0$ one has $dA=dp=0$ and $h=0$ pointwise,
including at zeros that lie in no open interval of zeros.

**Extension.** Suppose in addition that the band is the punctured region of
an [angular filling](AngularRigidity.md#angular-fillings), $V=U\setminus\Gamma$,
and one is given a smooth free circle action with generator $K$ and a smooth
primitive $\Psi$ on $U$ restricting to the above data, with
$\nabla\Psi=B\times K$ on $U$. Then the smoothness conclusions and the two
rows of identities involving $\Psi$ hold on all of $U$, using the same
integrals there and $A=B\cdot K$. Both $h$ and $r_h$ vanish on $\Gamma$.
This statement makes no use of a value of $s$ or $a$ on the axis.

## Witnesses

Take both [fillings](AngularRigidity.md#witnesses), each with arbitrary
$p_0$, and rotation about the positive vertical axis with $K(x)=e_z\times x$.
Both give action data as above on the punctured region, with free action and
smooth primitive on the solid.

* For the resonant field $A=1$, $a=0$ and $\Psi=0$ work throughout.
* For the varying-pressure field $A=1$, $a=-1$ and $\Psi=-s$ work.
  The pressure gradient is nowhere zero off the core, and $\lambda$ takes
  distinct values on each torus.
