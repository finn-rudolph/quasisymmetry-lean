from output import OUT
from correct import identities
from reduce import jet,poly
from gen import balanced
from disk import Ring
from flint import fmpq
import sys

r,rows,_=identities()
target=OUT
names=[s+str(i)+'L'*j for s in 'xvu' for i in [1,2,3] for j in range(1 if i==1 else 6)]
params=[n for n in r.names if n not in ('K','r','X') and n[0] not in 'pt' and n not in names]
a=Ring(names+params)
for n in names:
    if n+'L' in names:a.der[n]=a.g[n+'L']
Z=a.zero

def prod(f,g):
    return [sum((f[i]*g[j-i] for i in range(j+1)),Z) for j in range(4)]

def const(t):return [a.const(t),Z,Z,Z]

def leg(s,t):
    return [a.const(t)]+[a.g[s+str(i)] for i in [1,2,3]]

x,v,u=leg('x',0),leg('v',1),leg('u',0)
jets={'X':x,'p0':[p+q for p,q in zip(x,v)],'t0':u,'K':const(-4),'r':const(fmpq(-1,4))}
for s in 'pt':
    for i in range(1,6):
        jets[s+str(i)]=prod(v,[(i-j)*f-a.D(f) for j,f in enumerate(jets[s+str(i-1)])])

def label(n):
    if n not in names:return jet(n).replace('z.c.','c.')
    e='w.'+n[0]+'.coeff '+n[1]
    for _ in n[2:]:e='w.L ('+e+')'
    return e

def render(g):
    return '⟨'+',\n      '.join(poly(a,f,label) for f in g)+'⟩'

def file(name,prev,src):
    path=target/('TransverseAlg'+name+'.lean')
    src='''module

public import QS.Proofs.TransverseAlg'''+prev+'''
import Mathlib.Tactic.Ring

/-! The order three Taylor calculation for the fast point.
-/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Frame

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  [CharZero F] [CharZero F⸨X⸩] (w : Frame F) (c : Profile)

-- Use a common simplification list, also when some terms are absent.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

'''+src+'''end

end QS.RankTransverse.V.Fast.Frame
'''
    path.write_text(src)

src=''
for s in 'pt':
    for i in range(1,6):
        n=s+str(i)
        src+=f'''set_option maxHeartbeats 1500000 in -- collect the logarithmic derivatives
theorem h{n} : Reads {i+1} ({jet(n).replace('z.','(w.state c).')})
    {render(jets[n])} := by
  refine (w.advance c (w.h{s}{i-1} c)).change ?_
  apply Four.ext <;>
    simp only [Four.diff,Four.const,Four.add,Four.mul,velocity,tilt,turn,shift,
      map_add,map_neg,map_sub,w.L.leibniz,w.L.leibniz_pow,smul_zero,w.log_num,w.L.map_one_eq_zero,w.L.map_intCast,
      map_zero,smul_eq_mul,w.first.1,w.first.2.1,w.first.2.2,zero_mul,mul_zero,add_zero,zero_add]
  all_goals norm_num <;> ring

'''
file('FastJets','Start',src)

def wt(n):
    if n in ('K','r','X'):return dict(K=2,r=-2,X=1)[n]
    if n[0] in 'pt':return int(n[1:])+1
    return 0

def term(m,c,k):
    atoms=[]
    d=k
    if c!=1 or not any(m):
        h='(Reads.one (F := F))' if abs(c.p)==1 else f'(Reads.num (F := F) {abs(c.p)})'
        if c<0:h=f'({h}.neg)'
        if c.q!=1:h=f'({h}.frac {c.q})'
        atoms.append(h)
    g=const(c)
    for n,e in zip(r.names,m):
        if not e:continue
        d-=wt(n)*e
        if n in jets:
            h=f'(w.h{n} c)'
            t=jets[n]
        else:
            h=f'(Reads.real (F := F) (c.{jet(n).split("z.c.")[1]})'
            t=const(a.g[n])
        for j in range(e):g=prod(g,t)
        if e>1:h=f'({h}.pow {e})'
        atoms.append(h)
    assert d>=0
    p=atoms[0]
    for h in atoms[1:]:p=f'({p}.mul {h})'
    if d>=4:return f'({p}.drop {d-4})',const(0)
    for _ in range(d):p=f'({p}.up)'
    return p,([Z]*d+g)[:4]

def combine(ts):
    m=len(ts)
    if m==1:return ts[0]
    # gen.balanced leaves a short right summand unparenthesized.
    i=m-1 if m<=4 else m//2
    if m-i<=4:
        p=combine(ts[:i])
        for q in ts[i:]:p=f'({p}.add\n    {q})'
        return p
    return f'({combine(ts[:i])}.add\n    {combine(ts[i:])})'

def group(tag,f,k):
    out=const(0)
    terms=[]
    for m,c in f.terms():
        p,g=term(m,c,k)
        terms.append(p)
        out=[u+v for u,v in zip(out,g)]
    return out,f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in -- combine the Taylor windows in the original row
theorem read{tag} : Reads {k} (w.state c).{tag}
    {render(out)} := by
  have s := {combine(terms)}
  refine s.change ?_
  simp only [Four.const,Four.add,Four.mul,Four.pow,Four.up,velocity,tilt,turn,
      zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add]
  apply Four.ext <;> dsimp only <;> ring

'''

src=''
for n,k in zip('QCMN',[4,5,5,7]):
    out,t=group(n,rows[n],k)
    src+=t
    print(n,*out,sep='\n')
file('Early','FastJets',src)
