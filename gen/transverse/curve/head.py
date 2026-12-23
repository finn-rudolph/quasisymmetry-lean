from output import OUT
import sys
from correct import identities
from reduce import jet

dest = OUT/'TransverseAlgRows.lean'
src = """module

public import QS.Proofs.TransverseAlgHead

/-! Highest coefficients in the tilt for algebraic p,T.
Each expression witnesses its own
degree estimate using Tilt.Head, applied directly to the corrected rows. -/

@[expose] public section

namespace QS.RankTransverse.V.Tilt

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type*} [Field R] [Algebra ℝ R]
variable {z : Jet F} {A : Subalgebra ℝ F} {σ : A →ₐ[ℝ] R}

-- The same coefficient list is used for each row including zero slots.
set_option linter.unusedVariables false

"""
r, rows, _ = identities()

def numer(n):
    return '(Head.one (σ := σ) (x := z.X))' if n==1 else f'(Head.num (σ := σ) (x := z.X) {n})'

def mul(items):
    proof, coeff = items[0]
    for u,v in items[1:]:
        proof=f'({proof}.mul {u})'
        coeff+=f' * {v}'
    return proof,coeff

def term(m,c,target):
    items=[]
    wt=0
    for n,e in zip(r.names,m):
        if not e:continue
        if n=='X':
            w,u,v=1,'(Head.tilt (σ := σ) (x := z.X))','1'
        elif n in ('K','r'):
            w,u,v=0,'h'+n,n
        elif n[0] in 'pt':
            w=int(n[1:])
            u='h'+n
            v=n
        else:
            w,u,v=0,f'(Head.real (σ := σ) (x := z.X) (z.c.{jet(n).split("z.c.")[1]})',jet(n).replace('ℝ F','ℝ R')
        if e>1:
            u=f'({u}.pow {e})'
            v=f'{v} ^ {e}'
        items.append((u,v))
        wt+=e*w
    if c!=1 or not items:
        pc=numer(abs(c.p))
        if c<0:pc=f'({pc}.neg)'
        if c.q!=1:pc=f'(Head.frac {pc} {c.q})'
        items.insert(0,(pc,str(c) if c>0 and c.q==1 else f'({c})'))
    assert wt<=target
    u,v=mul(items)
    if wt<target:return f'({u}.pad {target-wt-1})','0'
    return u,v

def add(x,y):
    a,b=x
    c,d=y
    if b=='0' and d=='0':return f'(Head.sumZero {a}\n      {c})','0'
    if b=='0':return f'(Head.leftZero {a}\n      {c})',d
    if d=='0':return f'(Head.rightZero {a}\n      {c})',b
    return f'(Head.add {a}\n      {c})',f'({b} + {d})'

def balanced(terms):
    n=len(terms)
    if n==1:return terms[0]
    i=n-1 if n<=4 else n//2
    # gen.balanced leaves its short right summands unparenthesized.
    if n-i<=4:
        t=balanced(terms[:i])
        for u in terms[i:]: t=add(t,u)
        return t
    return add(balanced(terms[:i]),balanced(terms[i:]))

for name,n in zip('QCM',[2,3,4]):
    terms=[term(m,c,n) for m,c in rows[name].terms()]
    p,q=balanced(terms)
    src+=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in -- check each monomial against the existing grouped row
theorem head{name} {{K r p0 t0 p1 p2 p3 t1 t2 t3 : R}}
    (hK : Head A z.X σ 0 z.K K) (hr : Head A z.X σ 0 z.r r)
    (hp0 : Head A z.X σ 0 z.p p0) (ht0 : Head A z.X σ 0 z.T t0)
'''
    for u in 'pt':
        for i in [1,2,3]:
            src+=f'    (h{u}{i} : Head A z.X σ {i} ({jet(u+str(i))}) {u}{i})\n'
    src+='    : Head A z.X σ '+str(n)+' z.'+name+'\n      '+q.replace(' + ','\n        + ')+' := by\n  exact '+p+'\n\n'
src+='end\n\nend QS.RankTransverse.V.Tilt\n'
dest.write_text(src)
