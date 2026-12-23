# Interior analyticity in magnetic time

[Lean statement](../QS/Statements/MagneticTimeAnalytic.lean) ·
[Proof](../QS/Proofs/MagneticTimeAnalytic.lean) ·
[Example](../QS/Proofs/MagneticTimeAnalytic_witness.lean) ·
[Proof guide](../PROOF.md)

Smooth equilibrium fields have analytic trajectories in magnetic time.
The spatial derivative of the flow is analytic in that same time variable.
The field itself need only be smooth in space.

## Theorem

Let $U\subseteq\mathbb R^3$ be open. Let $B:U\to\mathbb R^3$ and
$p:U\to\mathbb R$ be smooth and satisfy

$$
 \operatorname{div} B=0,\qquad
 (\operatorname{curl} B)\times B=\nabla p
$$

on $U$. This assertion permits zeros of $B$ and constant pressure.

A **trajectory in magnetic time** on an open interval $I$ is a curve
$\gamma:I\to U$ with $\gamma'(t)=B(\gamma(t))$ throughout $I$.
Every such trajectory is real analytic on $I$.

For the first variation, take any smooth local flow $\Phi$ of $B$ with
open domain $D\subseteq\mathbb R\times U$ and values in $U$. Thus for
each initial point $x$ with nonempty time set
$I_x=\{t:(t,x)\in D\}$ we require $I_x$ to be an interval containing
zero, $\Phi_0(x)=x$ and $t\mapsto\Phi_t(x)$ to be a trajectory on $I_x$.
We use the local composition law
$\Phi_{t+s}(x)=\Phi_t(\Phi_s(x))$ whenever all three evaluations are
defined. Time intervals may depend on the starting point and may be
unbounded.

Then for each such $x$ the curve of linear maps

$$
 t\longmapsto D_x\Phi_t(x)\in\operatorname{End}_{\mathbb R}(\mathbb R^3)
$$

is real analytic on $I_x$. In particular this includes its action on
every fixed initial vector. Both conclusions concern analyticity in a
neighborhood of each interior time, with the initial point held fixed.

## Witnesses

On all of $\mathbb R^3$ take any smooth real functions $f,g$ of one real
variable and any constant $p_0$. The fields and flow

$$
 \begin{aligned}
 B(x,y,z)&=(f(y),0,g(y)),\\
 p(x,y,z)&=p_0-\tfrac12(f(y)^2+g(y)^2),\\
 \Phi_t(x,y,z)&=(x+t f(y),y,z+t g(y))
 \end{aligned}
$$

satisfy the hypotheses for all times and all initial points. Each
$t\mapsto\Phi_t(x,y,z)$ is a trajectory, and the spatial derivative
applied to $(0,1,0)$ is $(t f'(y),1,t g'(y))$.
The choice $(f(y),g(y))=(y,1)$ gives varying pressure. The choice
$(\cos y,\sin y)$ gives constant pressure. Both have a nonconstant
first variation in time.
