from output import OUT
from disk import Ring
from flint import fmpq
from collections import defaultdict
import sys
target=OUT

a=Ring('t Z R H d H22 I P j H13 H04 H05 H14 H23 P1 A1')
t,Z,R,H,d,q,I,P,j,H13,H04,H05,H14,H23,P1,A1=a.ctx.gens()
def tex(n):
    if n=='d':return '(profile c)'
    if n in ['t','Z','R','H']:return n
    if n.startswith('H'):return f'(c.higher {n[1]} {n[2]})'
    return 'c.'+n.replace('1','₁')

def rat(c):return str(c) if c>=0 and c.q==1 else '('+str(c)+')'
def power(n,i):return n if i==1 else n+'^'+str(i)
def bal(terms,token=' + '):
    if not terms:return '0'
    if len(terms)<=4:return token.join(terms)
    i=len(terms)//2
    return '('+bal(terms[:i],token)+'\n      '+token.strip()+' '+bal(terms[i:],token)+')'

def raw(f):
    return bal(['*'.join(([rat(c)] if c!=1 or not any(m) else [])+
              [power(tex(n),k) for n,k in zip(a.names,m) if k]) for m,c in f.terms()])

def grouped(f):
    cols=defaultdict(dict)
    for m,c in f.terms():cols[m[:4]][(0,)*4+m[4:]]=c
    return [(m,a.ctx.from_dict(q)) for m,q in cols.items()]
def const(f):return 'algebraMap ℝ F ('+raw(f)+')'
def fmt(f):
    return bal(['*'.join([const(g)]+[power(n,i) for n,i in zip(a.names,m) if i])
               for m,g in grouped(f)])

def file(name,prev,src):
    path=target/('TransverseAlg'+name+'.lean')
    src='module\n\n'+''.join('public import QS.Proofs.TransverseAlg'+n+'\n' for n in prev.split())+'''import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Higher comparisons of the transverse fast equations.
-/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne

noncomputable section

variable {F : Type} [Field F]

-- The two profile values use the same list of map identities.
set_option linter.unusedSimpArgs false

'''+src+'''end

end QS.RankTransverse.V.Fast
'''
    if name in ('Convolution','TableJets','TableRows'):
        src=src.replace('Higher comparisons of the transverse fast equations.', 'Taylor comparisons at the fast point.').replace('late.py','table.py')
    path.write_text(src)

maps='map_sub,map_add,map_mul,map_div₀,map_pow,map_neg,map_zero,map_one,map_ofNat'
def book(b):
    s='''variable [Algebra ℝ F]

'''
    for n in ['n4','m5','m6','m7','n6','j7','l6','m9']:
        f=b[n]
        var=' '.join(n for n,i in zip(a.names[:4],f.degrees()) if i>0)
        print(n,len(f),var)
        s+=f'''def {n} (c : Profile) {'('+var+' : F) ' if var else ''}: F :=
    {fmt(f)}

'''
    s+='''/-- The fourth to seventh residuals. Here J₇=M₇−8ZM₅/3
and L₆=N₆−32M₇/15−16ZM₅/15. -/
structure Book (c : Profile) (t Z R H : F) : Prop where
'''
    for n in ['n4','m5','m6','j7','l6']:
        var=' '.join(n for n,i in zip(a.names[:4],b[n].degrees()) if i>0)
        s+='  '+n.upper()+' : '+n+' c '+var+' = 0\n'
    file('Book','Frame',s+'\n')

def coeff(f,i,j=0):
    return a.coeff(f,t=i,Z=j)

def sum_proof(ts):
    if len(ts)==1:return ts[0]
    i=len(ts)//2
    return '(Weight.add '+sum_proof(ts[:i])+'\n      '+sum_proof(ts[i:])+')'

def weight(f,n):
    terms=[]
    for (i,j,r,k),g in grouped(f):
        assert not r and i+2*j-k<=n
        terms.append(f'(Weight.term t Z H ({raw(g)}) {i} {j} {k} {n} (by norm_num))')
    return sum_proof(terms)

def cases(b,value,name):
    def plug(n):return a.sub(b[n],d=value,H22=(4-9*value)/8)
    pivot=16*value+24
    assert a.diff(plug('j7'),'R')==pivot
    cr=R-plug('j7')/pivot
    cz=Z**2-a.sub(plug('m5'),R=cr)/24
    ch=-a.sub(plug('m6'),H=0)/48
    ah=a.diff(plug('m6'),'H')/48-t
    c9=a.sub(plug('m9'),R=cr)
    co,red=a.zero,c9
    while red.degrees()[a.idx["Z"]]>=2:
        fac,rest=divmod(red,Z**2)
        co+=fac
        red=fac*cz+rest
    assert c9==co*(Z**2-cz)+red
    assert red.degrees()[a.idx['Z']]<=1
    A=coeff(red,3,1)
    B=coeff(red,5)
    u=coeff(cz,2,1)
    v=coeff(cz,4)
    for g in (A,B,u,v):assert g.is_constant()
    det=A*A*v-B*(A*u+B)
    assert det
    print(name,'linear',A,B,'quadratic',u,v,'resultant',det)
    def bind(g):return ''.join(' ('+k+' := '+raw(x)+')' for k,x in zip('abcdefgh',g))
    rb=bind([coeff(cr,i,1) for i in (1,0)]+[coeff(cr,i) for i in (3,2,1,0)])
    zb=bind([coeff(cz,i,1) for i in (2,1,0)]+[coeff(cz,i) for i in (4,3,2,1,0)])
    return f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in -- reduce the ninth comparison by the linear and monic equations
theorem Book.{name} (h : Book c t Z R H) (e : m9 c t Z R H = 0)
    (he : defect c = 0) (hd : profile c = {rat(value)}) : Pair t Z R H := by
  have hq : c.higher 2 2 = {rat((4-9*value)/8)} := by
    unfold defect at he
    linarith
  have hR : R = {fmt(cr)} := by
    have f := h.J7
    simp only [j7,hq,hd,{maps}] at f ⊢
    linear_combination f / {rat(pivot)}
  have hZ : Z^2 = {fmt(cz)} := by
    have f := h.M5
    rw [hR] at f
    simp only [m5,hq,hd,{maps}] at f ⊢
    linear_combination f / 24
  refine ⟨linear_third{rb} ?_,
    quadratic_second{zb} ?_,
    linear_fourth (a := {raw(ah)}) (b := {raw(ch)}) ?_,
    combine (a := {raw(A)}) (b := {raw(B)}) (p := {raw(u)}) (q := {raw(v)})
      (by norm_num) ?_ ?_⟩
  · rw [hR]
    simp only [{maps}]
    ring
  · rw [hZ]
    simp only [{maps}]
    ring
  · have f := h.M6
    simp only [m6,hq,hd,{maps}] at f ⊢
    linear_combination f / 48
  · have l := {weight(cz-u*t*t*Z-v*t**4,3)}
    rw [hZ]
    convert l using 1
    simp only [{maps}]
    ring
  have l := {weight(-red+A*t**3*Z+B*t**5,4)}
  rw [hR] at e
  convert l using 1
  have f := hZ
  simp only [m9,hq,hd,{maps}] at f e ⊢
  linear_combination (norm := (simp only [{maps}]; ring1)) e - ({fmt(co)})*f

'''

if __name__=='__main__':
    from fast_higher import b
    book(b)
    s='''variable [CharZero F] [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  {t Z R H : F} {c : Profile}

'''
    for value,n in [(fmpq(0),'zero'),(fmpq(-7,8),'other')]:s+=cases(b,value,n)
    file('Eliminate','Book Quadratic',s)
