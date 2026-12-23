from output import OUT
from correct import identities
from reduce import jet
from math import factorial
import sympy as S
import sys
r,rows,_=identities()
def one(n):
    return '(Top.one σ z.p)' if n==1 else f'(Top.num σ z.p {n})'
def term(m,c,target):
    items=[]
    wt=0
    if c!=1 or not any(m):
        pc=one(abs(c.p))
        if c<0:pc=f'({pc}.neg)'
        if c.q!=1:pc=f'({pc}.frac {c.q})'
        items.append(pc)
    for e,n in zip(m,r.names):
        if not e:continue
        if n in ('K','r','X') or n[0] in 'pt':
            q='j.h'+n
            if n[0] in 'pt':wt+=e*(int(n[1:])+1)
            if n=='X':wt+=e
        else:q=f'(Top.real σ z.p {jet(n).split("ℝ F ")[1]})'
        if e>1:q=f'({q}.pow {e})'
        items.append(q)
    h=items[0]
    for i in items[1:]:h=f'({h}.mul {i})'
    assert wt<=target
    if wt<target:return f'({h}.drop j.hc {target-wt-1})',True
    return h,False

def add(u,v):
    a,p=u
    b,q=v
    key='left' if p else 'right' if q else 'add'
    return f'(Top.{key} {a}\n      {b})',p and q

def balanced(ts):
    if len(ts)==1:return ts[0]
    i=len(ts)-1 if len(ts)<=4 else len(ts)//2
    if len(ts)-i<=4:
        h=balanced(ts[:i])
        for u in ts[i:]:h=add(h,u)
        return h
    return add(balanced(ts[:i]),balanced(ts[i:]))


src='''module

public import QS.Proofs.TransverseAlgHighest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The weight seven test at stationary points of
the p chart. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

structure Fixed (σ : Reduction ψ E) (z : Jet F) (x t m K r : R) : Prop where
  hc : Image σ (1/z.p) 0
  hK : Top σ z.p 0 z.K K
  hr : Top σ z.p 0 z.r r
  hX : Top σ z.p 1 z.X x
'''
for i in range(6):
    for n in ('p','t'):
        p=str(factorial(i))+'*m^'+str(i) if i else '1'
        if n=='t':p+='*t'
        src+=f'  h{n}{i} : Top σ z.p {i+1} ({jet(n+str(i))}) ({p})\n'
src+='''
namespace Fixed

variable {x t m K r : R} (j : Fixed σ z x t m K r)
include j

'''
def highest(poly):
    m,x,t=S.symbols("m x t")
    env=dict(X=x)
    for u in 'pt':
        for i in range(6):env[u+str(i)]=factorial(i)*m**i*(1 if u=='p' else t)
    def wt(n):
        if n[0] in 'pt':return int(n[1:])+1
        return int(n=='X')
    result=0
    for a,c in poly.terms():
        if sum(wt(n)*e for n,e in zip(r.names,a))!=7:continue
        result+=S.Rational(c.p,c.q)*S.prod(env[n]**e for n,e in zip(r.names,a) if e)
    if not result:return '0'
    assert S.expand(result.subs({x:0,m:S.Rational(2,3)})+4096*(t*t+1)/243)==0
    assert S.expand(result.subs({x:1,m:1})+36*t**4+420*t*t+384)==0
    return str(S.expand(result)).replace('**','^')
expr=balanced([term(a,c,7) for a,c in rows['N'].terms()])[0]
src+=f'''def test (x t m : R) :=
  {highest(rows['N'])}

set_option maxHeartbeats 60000000 in -- lift all terms of N and retain weight seven
theorem principal : Top σ z.p 7 z.N (test x t m) := by
  have h := {expr}
  refine h.replace rfl ?_
  unfold test
  ring

theorem required (n : z.N = 0) : test x t m = 0 := by
  have f := j.principal
  have a := f.value
  rw [n,zero_div] at a
  exact a.vanish (v.tiny _)

end Fixed

end Fast.Projective

end

end QS.RankTransverse.V
'''
dest=OUT/'TransverseAlgStill.lean'
dest.write_text(src)
