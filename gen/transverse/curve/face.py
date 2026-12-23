from output import OUT
from collections import Counter
from fractions import Fraction as Q
from correct import identities
from reduce import jet

dest = OUT/'TransverseAlgSignedRows.lean'
r,rows,_=identities()

def wt(n):
    if n=='X': return 1
    if n[0] in 'pt' and n[1:].isdigit(): return 1+int(n[1:])
    if n[0] in 'AB' and len(n)==3 and n[1:].isdigit(): return int(n[1])+int(n[2])
    return 0

def collect(row,d):
    # Quadratic generators of the two isotropic lines. Reduce only
    # monomials of ordinary weight at least d. Each pairing saves two.
    out=Counter()
    def add(m,c):
        if c==0:return
        if sum(map(wt,m))<d:
            out[tuple(sorted(m))]+=c
            return
        t=sorted(n for n in m if n[0]=='t' and wt(n))
        p=sorted(n for n in m if n[0]=='p' and wt(n))
        if len(t)>=2:
            a,b=t[:2]
            m=list(m);m.remove(a);m.remove(b)
            add(m+['A'+a[1:]+b[1:]],c)
            add(m+['p'+a[1:],'p'+b[1:]],-c)
        elif t and p and p[0][1:]<t[0][1:]:
            a,b=p[0],t[0]
            m=list(m);m.remove(a);m.remove(b)
            add(m+['B'+a[1:]+b[1:]],c)
            add(m+['t'+a[1:],'p'+b[1:]],c)
        else:out[tuple(sorted(m))]+=c
    for m,c in row.terms():
        add([n for n,e in zip(r.names,m) for _ in range(e)],Q(int(c.p),int(c.q)))
    for m,c in out.items():assert not c or sum(map(wt,m))<=d,(m,c)
    return [(m,c) for m,c in out.items() if c]

tables={k:collect(rows[k],d) for k,d in zip('QCMN',range(2,6))}
letters=sorted({n for mm in tables.values() for m,c in mm for n in m})

from disk import Ring
from flint import fmpq
import re

def pair(n):
    return n[0] in 'AB' and len(n)==3 and n[1:].isdigit()

def jetletter(n):
    return n[0] in 'pt' and n[1:].isdigit()

def profile(n):
    return not pair(n) and not jetletter(n) and n not in ('K','X','r')

R=Ring('s k g x y Z d '+ ' '.join(c+str(i) for c in 'uv' for i in range(1,6))+' '+
    ' '.join(n for n in letters if profile(n) or n=='r'))
s,k,g,x,y,Z,d=R.get('s k g x y Z d')
def uv(c,i):
    return (R.one if c=='u' else R.one/2) if i=='0' else R.g[c+i]

def sample(n):
    if pair(n):
        _,i,j=n
        a,b=uv('v',i)*uv('u',j),uv('u',i)*uv('v',j)
        return k*g*(a+b if n[0]=='A' else s*(a-b))
    if jetletter(n):
        return y*uv('u',n[1])*(s if n[0]=='t' else 1)
    if n=='K':return k
    if n=='X':return x
    return R.g[n]

def leading(mm,degree):
    t=R.zero
    for m,c in mm:
        if sum(map(wt,m))<degree:continue
        term=R.const(fmpq(c.numerator,c.denominator))
        for n in m:term*=sample(n)
        t+=term
    return t

def face(mm,degree):
    t=leading(mm,degree)
    a,b=divmod(t,s*s+1)
    # Write the surviving coefficients over Z=(I²+s j)/k.
    q=divmod(b*s,s*s+1)[1] if degree==3 else b
    I,j,e=R.get('I j e')
    q=R.sub(q,e=2-d)
    if degree==4: q=divmod(k*q,k*R.g["r"]-1)[1]
    c=R.coeff(q,I=2)
    f=(q-c*(I**2+s*j))//k + c*Z
    assert f*k==(q-c*(I**2+s*j))+c*k*Z, (degree,q-c*(I**2+s*j)-k*(f-c*Z))
    assert all(n in ('g','x','y','Z','d') or n[0] in 'uv'
        for n,e in zip(R.names,f.degrees()) if e>0),(degree,f)
    if degree==4: t=divmod(k*t,k*R.g["r"]-1)[1]
    t=t-(-s if degree==3 else 1)*(k*R.sub(f,Z=0,d=2-e)+R.sub(c,d=2-e)*(I**2+s*j))
    a,b=divmod(t,s*s+1)
    assert not b,b
    return f,a

laws={n:face(tables[n],i) for i,n in enumerate('QCMN',2)}
from gen import balanced

# Put the coefficients in the order G, dK, Ky, (I²+sj)y. The latter
# two have one power of y already extracted. This also handles y small.
def pieces(f):
    a=R.coeff(f,g=1)
    b=R.coeff(f,d=1)
    c=R.coeff(f,Z=1)//y
    l=R.sub(f,g=0,d=0,Z=0)//y
    assert f==g*a+d*b+y*l+Z*y*c
    return a,b,l,c

def residual(name,degree):
    f,_=laws[name]
    a,b,l,c=pieces(f)
    I,j,e,r0=R.get('I j e r')
    # g in a raw sample now stands for the actual G.
    raw=R.zero
    for m,coeff in tables[name]:
        if sum(map(wt,m))<degree:continue
        term=R.const(fmpq(coeff.numerator,coeff.denominator))
        for n in m:
            val=sample(n)
            term*=val//k if pair(n) else val
        raw+=term
    t=raw*k if name=='M' else raw
    t-=(-s if name=='C' else 1)*(g*a+k*(2-e)*b+k*y*l+(I**2+s*j)*y*c)
    h,t=divmod(t,k*r0-1)
    q,t=divmod(t,s**2+1)
    assert not t
    return h,q

def rat(c):
    return str(c) if c>0 and '/' not in str(c) else '('+str(c)+')'

def product(ts,c):
    return ' * '.join(([rat(c)] if c!=1 or not ts else [])+ts)

def power(n,e):return n if e==1 else n+f' ^ {e}'

def render(f,correction=False):
    def var(n):
        if n[0] in 'uv':return n[0]+' '+n[1:]
        if n=='r':return 'r'
        if n in ('I','j','e') and correction:return jet(n).replace('ℝ F','ℝ R')
        return n
    terms=[product([power(var(n),e) for n,e in zip(R.names,m) if e],c) for m,c in f.terms()]
    return balanced(terms)

def file(imports,title):
    return 'module\n\n'+''.join('public import QS.Proofs.TransverseAlg'+n+'\n' for n in imports)+'''import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! '''+title+'''
-/

@[expose] public section

namespace QS.RankTransverse.V.Boundary

open Tilt

noncomputable section

'''
end='end\n\nend QS.RankTransverse.V.Boundary\n'
def save(path,text):
    path.write_text(text)

src=file(['Head'],'''Signed initial forms. Use the parameters
G, dK, Ky and (I²+sj)y, where s is the residue of T/p. Each jet uᵢ
or vᵢ has weight i. The independent arguments x and y have weight one.''')
src+='variable {R : Type*} [Field R]\n\n'
for n in laws:
    a,b,l,c=pieces(laws[n][0])
    src+=f'''def law{n} (g d a b x y : R) (u v : ℕ → R) : R :=
  g * ({render(a)}) +
  d * ({render(b)}) +
  a * ({render(l)}) +
  b * ({render(c)})

'''
src+='structure Laws (g d a b x y : R) (u v : ℕ → R) : Prop where\n'
for n in laws:src+=f'  {n} : law{n} g d a b x y u v = 0\n'
save(dest.with_name('TransverseAlgLaws.lean'),src+'\n'+end)

src=file(['Laws'],'''Pass to the signed initial forms with Tilt.Head.
When an ordinary degree is too high, replace one dot or area product
of jets by its degree two lower. Check both the regrouping and the
residue of the terms of full degree against the original rows.''')
src+='''variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]
variable {A : Subalgebra ℝ F} {ψ : A →ₐ[ℝ] R} {W : F} {z : Jet F}
variable {s k r g x y : R} {u v : ℕ → R}

def inner (p t q w : F) := p*q+t*w
def outer (p t q w : F) := p*w-t*q

'''
def tag(n):
    if pair(n):
        return '('+('inner' if n[0]=='A' else 'outer')+' '+' '.join(
            '('+jet(c+i)+')' for i in n[1:] for c in 'pt')+')'
    return jet(n)
def value(n):
    if pair(n):
        _,i,j=n
        a,b='v '+i+' * u '+j,'u '+i+' * v '+j
        return f'(g * ({a} + {b}))' if n[0]=='A' else f'(g * s * ({a} - {b}))'
    if jetletter(n):
        return '('+('s * ' if n[0]=='t' else '')+'y * u '+n[1]+')'
    if n=='K':return 'k'
    if n=='X':return 'x'
    if n=='r':return 'r'
    return jet(n).replace('ℝ F','ℝ R')
src+='''structure Sample (A : Subalgebra ℝ F) (W : F) (ψ : A →ₐ[ℝ] R)
    (z : Jet F) (s k r g x y : R) (u v : ℕ → R) : Prop where
  sign : s^2 = -1
  unit : k*r = 1
  u0 : u 0 = 1
  v0 : v 0 = 1/2
'''
for n in letters:
    if not profile(n):
        src+=f'  h{n} : Head A W ψ {wt(n)} ({tag(n)}) {value(n)}\n'
src+='\nvariable (b : Sample A W ψ z s k r g x y u v)\ninclude b\n\n'

def term(m,c,d):
    args=[]
    for n,e in Counter(m).items():
        if profile(n):h=f'(Head.real (σ := ψ) (x := W) (z.c.{jet(n).split("z.c.")[1]})'
        else:h=f'b.h{n}'
        if e>1:h=f'({h}.pow {e})'
        args.append((h,power(tag(n),e),power(value(n),e)))
    if c!=1 or not m:
        a=abs(c.numerator)
        h='(Head.one (σ := ψ) (x := W))' if a==1 else f'(Head.num (σ := ψ) (x := W) {a})'
        if c<0:h=f'({h}.neg)'
        if c.denominator>1:h=f'(Head.frac {h} {c.denominator})'
        args.insert(0,(h,f"({c} : F)",rat(c)))
    h,p,q=args[0]
    for e,f,t in args[1:]:
        h=f'({h}.mul {e})'
        p+=' * '+f
        q+=' * '+t
    gap=d-sum(map(wt,m))
    if gap:h,q=f'({h}.pad {gap-1})','0'
    return h,p,q

def assemble(ts):
    if len(ts)==1:return ts[0]
    h,p,q=assemble(ts[:len(ts)//2])
    j,u,v=assemble(ts[len(ts)//2:])
    if q=='0' and v=='0':op='sumZero'
    elif q=='0':op='leftZero'
    elif v=='0':op='rightZero'
    else:op='add'
    return (f'(Head.{op} {h}\n    {j})',f'({p} +\n    {u})',
        q if v=='0' else v if q=='0' else f'({q} +\n    {v})')

for n,degree in zip(laws,range(2,6)):
    proof,original,top=assemble([term(m,c,degree) for m,c in tables[n]])
    defs='Jet.'+n
    h,q=residual(n,degree)
    correction=' + '.join([f'({render(f,True)}) * b.{c}' for f,c in
        [(h,'unit'),(q,'sign')] if f]) or '0'
    factor='-s * ' if n=='C' else ''
    proofname='raw'+n
    src+=f'''set_option maxHeartbeats 8000000 in -- elaborate the regrouped terms
set_option maxRecDepth 8192 in
def {proofname} (z : Jet F) : F :=
    {re.sub(r" \^ ([0-9]+)",lambda m:" ^ ("+m[1]+" : ℕ)",original)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats {max(2,len(tables[n])//28)*1000000} in -- check each original monomial once
omit b in
theorem regroup{n} (z : Jet F) : z.{n} = {proofname} z := by
  simp only [{defs}, {proofname}, inner, outer]
  ring

def slot{n} (z : Jet F) (s k r g x y : R) (u v : ℕ → R) : R :=
    {top}

set_option maxRecDepth 8192 in
set_option maxHeartbeats {max(2,len(tables[n])//40)*1000000} in -- compose the degree witnesses
theorem Sample.head{n} : Head A W ψ {degree} z.{n} (slot{n} z s k r g x y u v) := by
  rw [regroup{n}]
  exact {proof}

set_option maxHeartbeats 5500000 in -- reduce the coefficient using the conic and the unit
theorem Sample.read{n} (e : slot{n} z s k r g x y u v = 0) :
    law{n} g (k*(2-algebraMap ℝ R z.c.e)) (k*y)
      (((algebraMap ℝ R z.c.I)^2+s*algebraMap ℝ R z.c.j)*y) x y u v = 0 := by
'''
    if n=='C':src+='''  have h : s ≠ 0 := by
    intro hh
    have t := b.sign
    rw [hh] at t
    norm_num at t
  apply mul_left_cancel₀ (neg_ne_zero.mpr h)
'''
    pre='k * ' if n=='M' else ''
    src+=f'''  simp only [slot{n},b.u0,b.v0] at e
  unfold law{n}
  linear_combination {pre}e - ({correction})

'''
src+='''theorem Sample.laws (h : Correct z)
    (zero : ∀ {n a l}, Head A W ψ n a l → a = 0 → l = 0) :
    Laws g (k*(2-algebraMap ℝ R z.c.e)) (k*y)
      (((algebraMap ℝ R z.c.I)^2+s*algebraMap ℝ R z.c.j)*y) x y u v :=
  ⟨b.readQ (zero b.headQ h.Q), b.readC (zero b.headC h.C),
    b.readM (zero b.headM h.M), b.readN (zero b.headN h.N)⟩

'''
save(dest,(src+end).replace("linear_combination e - (0)","linear_combination e"))
def multiplier(m,c):
    args=[]
    if c!=1 or not any(m):
        a=abs(int(c.p))
        h='(Term.one σ L)' if a==1 else f'(Term.num σ L {a})'
        if c<0:h=f'({h}.neg)'
        if c.q>1:h=f'({h}.frac {c.q})'
        args.append(h)
    for n,e in zip(R.names,m):
        if not e:continue
        t='h'+n if n in 'xy' else '(h'+n[0]+' '+n[1:]+')'
        if e>1:t=f'({t}.pow {e})'
        args.append(t)
    h=args[0]
    for t in args[1:]:h=f'({h}.mul {t})'
    return h

def plus(ts,d):
    if len(ts)==1:return ts[0]
    i=len(ts)//2
    if len(ts)<=4 or len(ts)-i<=4:
        if len(ts)<=4:i=1
        h=plus(ts[:i],d)
        for q in ts[i:]:h=f'(Term.add (m := {d}) {h}\n    {q})'
        return h
    return f'(Term.add (m := {d}) {plus(ts[:i],d)}\n    {plus(ts[i:],d)})'

src=file(['Transfer'],'''The same weights on the signed jets transfer
all four initial forms, including when x has a pole at K infinity.''')
src+='''open QS.MixedArc QS.RankMixed.MixedArc Specialize

universe u
variable {F R : Type u} [Field F] [Field R] [Algebra ℝ F] [Algebra ℝ R]
    [CharZero F] [CharZero R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R}
variable {σ : Reduction ψ E} {L B : F}

set_option maxHeartbeats 4500000 in -- weights in each of the four equations
theorem Laws.reduce {g d a b x y : F} {u v : ℕ → F}
    {G D A C X Y : R} {U V : ℕ → R}
    (h : Laws g d a b x y u v)
    (hg : Block σ L B 0 g G) (hd : Block σ L B 0 d D)
    (ha : Block σ L B 1 a A) (hb : Block σ L B 1 b C)
    (hx : Term σ L 1 x X) (hy : Term σ L 1 y Y)
    (hu : ∀ i, Term σ L i (u i) (U i)) (hv : ∀ i, Term σ L i (v i) (V i)) :
    Laws G D A C X Y U V := by
  constructor
'''
for i,(n,(f,_)) in enumerate(laws.items(),2):
    blocks=[f'(Block.mul (m := {j}) (n := {i-j}) h{q} {plus([multiplier(m,c) for m,c in pol.terms()],i-j)})'
        for q,j,pol in zip('gdab',[0,0,1,1],pieces(f))]
    h=blocks[0]
    for t in blocks[1:]:h=f'(Block.add (m := {i}) {h}\n    {t})'
    src+=f'  · exact Block.zero {h}\n      h.{n}\n'
save(dest.with_name('TransverseAlgMap.lean'),src+'\n'+end)
