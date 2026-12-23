# Ten necessary pressure equations through level six

[Lean statement](../QS/Statements/PressureRows.lean) ·
[Proof](../QS/Proofs/PressureRows.lean) ·
[Example](../QS/Proofs/PressureRows_witness.lean) ·
[Proof guide](../PROOF.md)

The Taylor expansion of a flux disk gives ten necessary equations,
in addition to the Riccati equation. The systems P4, P5 and P6 retain
successively more of these equations. P6 reaches physical order five.
The last section gives the effect of introducing each new transported
mode in the step where it first appears.

## Theorem

Take any [normalized equilibrium disk](DefiniteBoozerDisk.md#normalized-boozer-disk)
in the [two gauges](RadialTransport.md#force-and-gauges).
There are pairs giving the centered difference and satisfying all the
conclusions of the [transport theorem](RadialTransport.md#the-centered-difference). With these pairs the following construction
recovers the physical displacements through degree five and gives P6
on the whole real arclength line.

Use the [Frenet frame](ClosedFrenetCircle.md#theorem) in the order
$(N_f,L_f,T_f)$ of principal normal, binormal $L_f=T_f\times N_f$ and
unit tangent. Write $k>0$ for curvature and $\tau$ for torsion, so
$DN_f=-kT_f+\tau L_f$. Set
$\sigma=(X_u(l,0)\cdot L_f)/k$. The three functions are smooth and
$2\pi g$-periodic. The Riccati equation is

$$
 2\tau+k^2 D\sigma+n\big(k^{-2}+k^2(1+\sigma^2)\big)=2I_2 .
$$

For the algebraic applications use $K_c=k^2,\ x=-n\sigma$,
$p_d=(Dk)/k+x,\ Y_c=\tau-I_2+n/K_c,\ G_c=p_d^2+Y_c^2$. In these
variables $Dk=k(p_d-x)$ and $Dx=x^2+n^2(1-K_c^{-2})+2nY_c/K_c$.

## The data and source polynomials

All jets use ordinary Taylor coefficients. Use $q=u^2+v^2=2\psi$ and
$[f]_j$ for the part homogeneous of degree $j$ in $u,v$. Brackets with
$\le j$ retain all degrees through $j$. Using the same real Taylor
coefficients along the entire axis, form the polynomials

$$
\begin{aligned}
 b_*&=1+u+\sum_{2\le i+j\le5} B_{ij}u^iv^j,\qquad B_{03}=c_{03}=0,\\
 J_*&=I_2+I_4q+I_6q^2,\qquad I_*=qJ_*,\\
 \omega_*&=n+j_2q+j_4q^2,\qquad
 P_*=\mathrm{pp}+\mathrm{pp2}\,q+\mathrm{pp4}\,q^2 .
\end{aligned}
$$

These are the jets of $b,I/q,I,\omega,p_{{\rm phys},\psi}$, respectively.
A pair at $(j,m)$ contributes
$q^{(j-m)/2}\big(a_{jm}\Re (u+iv)^m+b_{jm}\Im (u+iv)^m\big)$
to the transported polynomial $H_j^*$. Here $b_{jm}$ is a sine
amplitude and $B_{ij}$ is a strength coefficient.
Sum over $1\le m\le j$ of the same parity as $j$. Only $1\le j\le4$
are tested. Use all permitted modes with $D(a+ib)=imn(a+ib)$.
If any is active then $gn=p_*/h\ne0$ in lowest terms, $h>0$, only
$h\mid m$ occurs, and $j_2=j_4=0$. If none is active, allow both
transform jets. There is no pressure sign or nonvanishing restriction.

Construct the jet of $\mathcal H=G+\omega I$ from the mean equation,
and $S$ from $\mathcal H/b^2$. More explicitly, set

$$
 \begin{gathered}
 U=\sum_{a=0}^5(-1)^a(a+1)(b_*-1)^a,\quad
 \mathcal H_*=1+h_2q+h_4q^2+h_6q^3,\\
 S_*=[U\mathcal H_*]_{\le5},\quad G_*=\mathcal H_*-\omega_* I_*
\end{gathered}
$$

where only degrees through six of $G_*$ are used. Let $\mu_j$ be the
unit-circle mean of $[S_*]_j$. Evaluate in the order

$$
 \begin{aligned}
 h_2&=-\mathrm{pp}/2,\quad \mu_2,\\
 h_4&=(2j_2 I_2-\mathrm{pp}\,\mu_2-\mathrm{pp2})/4,\quad \mu_4,\\
 h_6&=(2j_2 I_4+4j_4 I_2-\mathrm{pp}\,\mu_4-\mathrm{pp2}\,\mu_2-\mathrm{pp4})/6.
\end{aligned}
$$

At each mean only the preceding coefficients enter. In increasing
powers of $v$ the mean weights in degrees two and four are
$(1,0,1)/2$ and $(3,0,1,0,3)/8$.

Form $F=P_*(S_*-1-\mu_2q-\mu_4q^2)$. On centered homogeneous parts
of degrees one to four the inverses $A_j$ of $R=u\partial_v-v\partial_u$
are respectively $-R,-R/4,-(10R+R^3)/9,-(20R+R^3)/64$. Set

$$
 \beta_*=\left[(1/n-j_2q/n^2)\sum_{j=1}^4 A_j [F]_j\right]_{\le4}
             +\sum_{j=1}^4 H_j^* .
$$

The polynomials $S_*,\beta_*,G_*$ agree with the physical coefficients
through degrees five, four and six, respectively. In particular the
mean determines the degree-six longitudinal coefficient even though
the shape equations only use it through degree five.

## Reconstruction and equations

Start with $V=(u/k,k(\sigma u+v),0)$. It is the linear displacement
from $\gamma$. Use polynomial triples in the moving frame. For a
current displacement $V=(N,L,T)$ put

$$
 F_V=(DN+kT-\tau L,\ DL+\tau N,\ 1+DT-kN),\qquad
 W_V=F_V+\omega_* R V .
$$
$D$ acts on every coefficient, including earlier solved terms. Put

$$
\begin{aligned}
 P_u&= W_V\cdot V_u-S_*(u\beta_*-vJ_*),&
 P_v&= W_V\cdot V_v-S_*(v\beta_*+uJ_*),\\
 E&=uP_u+vP_v,& L_0&=W_V\cdot F_V-S_* G_*,\\
 J_0&=\det(V_u,V_v,F_V)-S_*,&
 C_m(V)&=[\partial_uP_v-\partial_vP_u]_{m-1}/(m+1).
\end{aligned}
$$

Write $c_i$ for the coefficient of $u^{m-1-i}v^i$ in $C_m(V)$.
For each $m=2,3,4,5$ make the following additions, recomputing
residuals after each addition.

1. Add $-[E]_m/m$ to $T$.
2. Add $[L_0]_m/(2k)$ to $N$.
3. Add $-k\int_0^v [J_0]_{m-1}(u,t)\,dt$ to $L$.
4. With the current $c_1$, add $f u^m$ to $L$, where
   $f=(m+1)c_1/(m(m-1)nk)$.
5. Take the new coefficients. The pivot equation is $c_1=0$.
   Return $Q_m=(m-1)n c_0$ and $C_{mi}=c_i$ for $2\le i<m$.
   Keep this entire displacement for the next step.

The first three pivots are $m,-2k,1/k$. The last comes from the
change of $C_m$ due to $fu^m$,

$$
 \frac{mk}{m+1}\left[(Df+(2n\sigma-Dk/k)f)u^{m-1}
             -(m-1)nf u^{m-2}v\right].
$$

Equivalently $q C_m=[-vP_u+uP_v-RE/(m+1)]_{m+1}$. Thus the last
test sees angular degree six. The next displacement contributes an
exact tangent differential to the tested covector and drops out of
the curl. Take disk derivatives before extracting the requested
homogeneous parts. A sufficient upper bound on the number of axial
derivatives of $k,\tau,\sigma$ and the amplitudes in step $m$ is
$3(m-1)$ for the solved shape and $3(m-1)+1$ for the returned rows.
Indeed the tangent, normal and free term each cost at most one
additional differentiation, and evaluating the final curl costs one.

The solved $V$ through degree five is the Taylor polynomial of
$X-\gamma$ in this frame. P4 means Riccati and $Q_2=C_{32}=Q_3=0$.
P5 adds $C_{42}=C_{43}=Q_4=0$. P6 adds
$C_{52}=C_{53}=C_{54}=Q_5=0$. All equations are identities in $l$.
Level $L$ tests physical order $L-1$.

## Terminal increments

The following identity also holds for abstract smooth real input on
any open arclength set with $k>0$, $n\ne0$, common real profiles
and the indicated oscillator equations. At step $m$ compare against
the same input with only the degree $j=m-1$ pairs removed. The direct
addition is $RH_j^*/(m+1)$. After the free term is solved, the
increments in the returned rows are as follows. In each line $(a,b)$
denotes the pair of lower index, $(c,d)$ that of higher index if present,
and $p=p_d$.

| $j$ | indices | row order | increments |
|---|---|---|---|
| 1 | 1 | $Q_2$ | $2(pa+nb)/3$ |
| 2 | 2 | $Q_3,C_{32}$ | $2pa+3nb,\ -b/2$ |
| 3 | 1,3 | $Q_4,C_{42},C_{43}$ | $(2p(a+9c)+4n(b+9d))/5,\ (b-9d)/5,\ (3c-a)/5$ |
| 4 | 2,4 | $Q_5,C_{52},C_{53},C_{54}$ | $(4p(a+4c)+8n(b+5d))/3,\ -4d,\ (-2a+8c)/3,\ (-b+2d)/3$ |

These changes hold with all earlier inputs fixed, even with free
transform jets. Later steps must still use the altered binormal and
the new radial source $qS_*\beta_*$.

## Witnesses

A normalized physical disk in the two gauges exists with $n<0$ and
$p_{{\rm phys},\psi}(0)\ne0$, as in [RadialTransport](RadialTransport.md#witnesses).
For a separate test of the increments there are smooth data with
$g=1,\ n=-1$, zero pressure and shear jets, Riccati and all six pairs
active with squared length one. Take $k=1,\tau=\sigma=0,\ I_2=-1$ and
$(a_{jm},b_{jm})=(\cos(ml),-\sin(ml))$ in the six slots. These
data illustrate the increment identities without requiring P6.
