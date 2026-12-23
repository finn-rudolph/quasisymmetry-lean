# The angular action on a regular interval

[Lean statement](../QS/Statements/RegularAngularAction.lean) ·
[Proof](../QS/Proofs/RegularAngularAction.lean) ·
[Example](../QS/Proofs/RegularAngularAction_witness.lean) ·
[Proof guide](../PROOF.md)

The symmetry field is the infinitesimal motion in the angle direction
$(N,M)$ that leaves $M\theta-N\phi$ unchanged. Here it is called $K$.
Choosing an orientation makes these local directions into one circle
action throughout the band.

## Theorem

On every [angular regular band](JointBoozerAtlas.md#setting) there is a
smooth free circle action $\Phi$ on all of $V$ with generator $K$, a smooth real
primitive $\Psi$ on $V$, and smooth real profiles $A,a$ on $I$ satisfying
all the following conditions. Put $F=|B|^2$.

**Free action.** The map $(v,x)\mapsto\Phi_v(x)$ is smooth on
$\mathbb R\times V$. Every $\Phi_v$ maps $V$ onto itself,
$\Phi_0=\mathrm{id}$, $\Phi_{v+w}=\Phi_v\circ\Phi_w$, and at every $x\in V$,

$$
 \Phi_v(x)=x\quad\Longleftrightarrow\quad v\in2\pi\mathbb Z,
 \qquad \frac{d}{dv}\Phi_v(x)=K(\Phi_v(x)).
$$

The generator is smooth and nowhere zero.

**Angular description and orientation.** For each $t\in I$ and every
primitive representation $(X,M,N,f)$ on $S_t$ there is a sign
$\epsilon\in\{1,-1\}$. With $k=\epsilon(N,M)$, for all $u\in\mathbb R^2$
and $v\in\mathbb R$,

$$
 K(X(u))=DX(u)k,\qquad \Phi_v(X(u))=X(u+vk).
$$

In every smooth joint family on a nonempty open subinterval for which a
fixed pair $(M,N)$ represents the strength on every leaf, one sign works
throughout that subinterval. The orientation is chosen on the entire band.
Reversing it gives another such action with data

$$
 (\Phi_{-v},-K,C-\Psi,-A,-a)
$$

for every real constant $C$.

**Conservation laws.** For all $v\in\mathbb R$ and $x\in V$,

$$
 \begin{gathered}
 s(\Phi_v x)=s(x),\qquad F(\Phi_v x)=F(x),\\
 D\Phi_v(x) B(x)=B(\Phi_v x),\qquad \det D\Phi_v(x)=1.
\end{gathered}
$$

In particular

$$
 Ks=KF=0,\qquad [K,B]=0,\qquad \operatorname{div} K=0.
$$

Here a vector field acts on scalars by directional differentiation and
$[K,B]=DB\,K-DK\,B$.

**Profiles and primitive.** The pairing and phase speed are $b(K)=A(s)$
and $c(K)=a(s)$, using the [two Boozer forms](JointBoozerAtlas.md#setting).
For every $t\in I$, $(A(t),a(t))\ne(0,0)$. For some smooth real $\psi$
on $I$ with $\psi'=a$, one has $\Psi=\psi\circ s$ and

$$
 B\cdot K=A(s),\qquad
 \nabla\Psi=B\times K=a(s)\nabla s,\qquad
 FK=A(s) B+a(s)\,\nabla s\times B.
$$

The phase speed $a$ may vanish on individual tori or entire intervals.

## Witness

Use $s,U,\Gamma,I$ of the [examples](AngularRigidity.md#witnesses).
On $V=U\setminus\Gamma$ take their field difference and the varying pressure

$$
 B=-2Rz\,e_R+(4(R^2-1)+2z^2)e_z,\qquad p=p_0-10s
$$

for any real $p_0$. This is an angular regular band with nonzero pressure
gradient everywhere. Rotation through angle $v$ about the positive vertical
axis, $K(x)=e_z\times x$, $\Psi=-s$, $A=0$ and $a=-1$ satisfy the theorem's
action conditions. All lines are meridional. The field vanishes on the omitted
circle, so this is an example of zero pairing on a band only.
