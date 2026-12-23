from output import OUT
import sympy as S
import sys
x,u,t,a,b,s,m=S.symbols("x u t a b s m")
# Principal angular quartic and s rate at c=z=m=0.
q=S.sympify('-45/2*x**3*u - 45/2*x**3*a + 16*x**2*u**2 - 49*x**2*u*a - 21*x**2*t**2 - 13*x**2*t*b + 10*x**2*a**2 - 7*x**2*b**2 + 20*x*u**3 + 36*x*u**2*a - 20*x*u*t**2 - 78*x*u*t*b - 40*x*u*a**2 - 10*x*u*b**2 - 26*x*t**2*a + 6*x*t*a*b - 12*x*t*s - 16*x*a**3 - 16*x*a*b**2 - 4*x*b*s - 32*u**4 + 88*u**3*a + 32*u**2*t**2 - 72*u**2*t*b - 8*u**2*b**2 - 56*u*t**2*a - 104*u*t*a*b - 64*u*t*s - 4*u*a**3 + 4*u*a*b**2 - 4*u*b*s + 8*t**3*b + 64*t**2*a**2 + 16*t**2*b**2 + 44*t*a**2*b + 28*t*a*s + 4*t*b**3 + 16*a**4 + 4*s**2')
f=S.sympify('-5/2*x**2*t - 5/2*x**2*b - 9/2*x*u*b - 13/2*x*t*a - 6*x*a*b - 5/2*x*s - 10*u*a*b - 2*u*s + 2*t*b**2 - 4*a*s')
A=S.expand(2*(f-2*m*s))
def iso(z):
    return S.rem(S.expand(z.subs({u:1,b:t*(m-a),s:m*t*(m-a)})),t*t+1,t)
f0=S.factor(iso(A)/t);q0=S.factor(iso(2*q))
for i,j in enumerate([{x:0,a:0},{x:0,m:2-2*a},{x:m,a:1},{x:-4*a,m:-4*a}]):
    h=m if a in j else a
    p=S.factor(f0.subs(j))
    r=S.factor(q0.subs(j))
for i,j in enumerate([{x:0,u:1,b:0,s:0,a:0},{x:0,u:1,b:0,s:0,a:S.Rational(2,3)},{x:1,u:1,b:0,s:0,a:1},{u:0,t:0,b:0,s:0,a:-x/4}]):print(i,S.factor(q.subs(j)))

def lean(z):
    return str(S.expand(z)).replace('**','^')
def show(z):
    terms=S.Add.make_args(S.expand(z))
    return '\n    + '.join(lean(sum(terms[i:i+4])) for i in range(0,len(terms),4)).replace('+ -','- ')
src='''module

public import QS.Proofs.TransverseAlgHighest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Stationary directions of the principal angular
field. The quartic and the s equation have been doubled.
-/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}


def quartic {S : Type} [CommRing S] (x u t a b s : S) : S :=
    '''+show(2*q)+'''

def rate {S : Type} [CommRing S] (x u t a b s : S) : S :=
    '''+show(2*f)+'''

structure Equilibrium (x u t a b s m : R) : Prop where
  X : x^2 = m*x
  P : u*a-t*b = m*u
  T : u*b+t*a = m*t
  A : x*u+x*a+4*u*a-4*a^2 = 2*m*a
  B : s = m*b
  S : rate x u t a b s = 4*m*s
  Q : quartic x u t a b s = 0

def shortS (x a m : R) : R :=
    '''+show(f0)+'''

def shortQ (x a m : R) : R :=
    '''+show(q0)+'''

variable {x a t m : R}

theorem reduce_iso (ht : t^2 = -1)
    (p : Equilibrium x 1 t a (t*(m-a)) (m*(t*(m-a))) m) :
    shortS x a m = 0 ∧ shortQ x a m = 0 := by
  constructor
  · have n : t ≠ 0 := by intro e; rw [e] at ht; norm_num at ht
    apply mul_left_cancel₀ n
    have e := p.S
    unfold rate at e
    unfold shortS
    linear_combination e - ('''+lean(S.div(S.expand(A.subs({u:1,b:t*(m-a),s:m*t*(m-a)})),t*t+1,t)[0])+''')*ht
  have e := p.Q
  unfold quartic at e
  unfold shortQ
  linear_combination e - ('''+lean(S.div(S.expand((2*q).subs({u:1,b:t*(m-a),s:m*t*(m-a)})),t*t+1,t)[0])+''')*ht

'''
for i,j in enumerate([{x:0,a:0},{x:0,m:2-2*a},{x:m,a:1},{x:-4*a,m:-4*a}]):
    h=m if a in j else a
    f=S.factor(f0.subs(j))
    r=S.factor(q0.subs(j))
    p,q,d=S.gcdex(f,r,h)
    args=' '.join('('+lean(k.subs(j))+')' for k in [x,a,m])
    src+=f'''theorem case{i} (s : shortS {args} = 0) (q : shortQ {args} = 0) :
    {lean(d)} = (0:R) := by
  unfold shortS at s
  unfold shortQ at q
  linear_combination ({lean(p)})*s + ({lean(q)})*q

'''
src+='''end Fast.Projective

end

end QS.RankTransverse.V
'''
dest=OUT/'TransverseAlgQuartic.lean'
dest.write_text(src)
