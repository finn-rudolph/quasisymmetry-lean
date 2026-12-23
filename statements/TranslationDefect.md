# Defect identities for a translation

[Lean statement](../QS/Statements/TranslationDefect.lean) ·
[Proof](../QS/Proofs/TranslationDefect.lean) ·
[Example](../QS/Proofs/TranslationDefect_witness.lean) ·
[Proof guide](../PROOF.md)

Two scalar functions of zero orbit mean describe the failure of a
translation to preserve the field and the magnetic one-form. These
identities also apply where the translation speed vanishes.

On a [regular band with a translation](FamilyTranslation.md#setting)
$(\Phi,Z)$ set $\sigma=D(\log F)Z$, $F=|B|^2$.
Use $[Z,B]=DB\,Z-DZ\,B$. All identities below hold on $V$.

Then $[Z,B]=\sigma B$ and $\operatorname{div} Z=-\sigma$.
There is one smooth real function $\lambda$ on $V$ such that for every
$\xi\in\mathbb R^3$

$$
 \langle DB\,Z,\xi\rangle+\langle B,DZ\,\xi\rangle
   =\lambda\langle\nabla s,\xi\rangle,\qquad
 (D\lambda\,B)\nabla s=-\sigma\nabla p .
$$

For every $x\in V$,

$$
 \int_0^{2\pi}\sigma(\Phi_v x)\,dv=
 \int_0^{2\pi}\lambda(\Phi_v x)\,dv=0 .
$$

For any fixed $o,e\in\mathbb R^3$ put $v(x)=Z(x)-e\times(x-o)$.
Then $\operatorname{div} v=-\sigma$ and for every $\xi\in\mathbb R^3$

$$
 \langle Dv\,B,\xi\rangle+\langle B,Dv\,\xi\rangle
 =\lambda\langle\nabla s,\xi\rangle-\sigma\langle B,\xi\rangle.
$$

The coefficient $\lambda$ is relative to $ds$. Where the
[speed](FamilyTranslation.md#theorem) $w$ is nonzero and
$d\Psi=w(s)\,ds$, the coefficient relative to $d\Psi$ is
$\lambda/w(s)=-h_a$ in the [flat frontier estimates](FlatFrontierEstimates.md).

## Witness

Use the [resonant band](FamilyTranslation.md#witness) for every constant
pressure. There is a joint family with a translation by $(1,0)$, in
the first angle, for which $\sigma$ is nonzero somewhere on **each**
surface. Indeed the orbit runs through a nonconstant strength profile.
