from output import OUT
from correct import identities
from reduce import jet
from disk import Ring
import sys
def reduction():
    ri,rows,_ = identities()
    order = 'p3 t3 p2 t2 p1 t1 p0 t0'.split()
    extra = 'GG RR SS DR DS DD SS2'.split()
    r = Ring(order+[n for n in ri.names if n not in order]+extra)
    C = r.ctx.from_dict({tuple(m[ri.idx[n]] if n in ri.idx else 0 for n in r.names):c
        for m,c in rows['C'].terms()})
    p,t,q,u,s,v,y,w,K = r.get('p0 t0 p1 t1 p2 t2 p3 t3 K')
    G,R,S,dR,dS,U,ddS = r.get('GG RR SS DR DS DD SS2')
    rel = list(zip((G,R,S,dR,dS,U,ddS),(p**2+t**2,p*q+t*u,p*u-t*q,q**2+u**2+p*s+t*v,
           p*v-t*s,q**2+u**2,q*v+p*w-u*s-t*y)))
    main = -8*p*t*R+6*t*dR-2*R*u-2*G*v-ddS+K*(2*p**2*t+2*q*t+p*u/2-v/4)
    def expand(f):
        return r.sub(f,**{str(a):b for a,b in rel})
    rem = C-expand(main)
    for p1 in 'p2 t2 p1 t1 p0 t0'.split():
        for a,b in rel:
            if a==ddS: continue
            if not b.degrees()[r.idx[p1]]:continue
            rem=divmod(rem,b-a)[1]
    assert expand(rem+main)==C
    return r,rem

weight = dict(p0=1,t0=1,p1=2,t1=2,p2=3,t2=3,RR=1,SS=1,DR=2,DS=2,DD=2)
def size(r,m):
    return sum(weight.get(n,0)*e for n,e in zip(r.names,m)),m[r.idx['X']]

r,rem=reduction()
dest=OUT/'TransverseAlgContact.lean'
src="""module

public import QS.Proofs.TransverseAlgForced
public import QS.Lib.MixedArcOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Regroup the full transverse C into the terms which
can survive at signed degree three.
The scale has order -w and X has order -1. -/

@[expose] public section

namespace QS.RankTransverse.V.Joint

open QS.MixedArc Tilt

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] {z : Jet F}

def radial (z : Jet F) := z.p*z.D z.p + z.T*z.D z.T
def speed (z : Jet F) := (z.D z.p)^2 + (z.D z.T)^2

def leading (z : Jet F) :=
  -8*z.p*z.T*radial z + 6*z.T*z.D (radial z) - 2*radial z*z.D z.T
  - 2*z.G*z.D (z.D z.T) - z.D (z.D (area z)) +
  z.K*(2*z.p^2*z.T + 2*z.D z.p*z.T + z.p*z.D z.T/2 - z.D (z.D z.T)/4)

structure Size (v : QS.MixedArc.Place F) (w : ℚ) (z : Jet F) : Prop where
  large : 1 ≤ w
  X : v.Bound z.X (-1)
  K : v.Bound z.K 0
  r : v.Bound z.r 0
  p0 : v.Bound z.p (-w)
  t0 : v.Bound z.T (-w)
  p1 : v.Bound (z.D z.p) (-2*w)
  t1 : v.Bound (z.D z.T) (-2*w)
  GG : v.Bound z.G 0
  RR : v.Bound (radial z) (-w)
  SS : v.Bound (area z) (-w)
  DR : v.Bound (z.D (radial z)) (-2*w)
  DS : v.Bound (z.D (area z)) (-2*w)
  DD : v.Bound (speed z) (-2*w)

variable {v : QS.MixedArc.Place F} {w : ℚ}

theorem fraction {a : F} (h : v.Bound a 0) (n : ℕ) [n.AtLeastTwo] :
    v.Bound (a/OfNat.ofNat n) 0 :=
  (h.div (v.num n)).mono (by norm_num)

"""
def term(m,c):
    a,b=size(r,m)
    assert a<=2 and a+b<=3
    specials=dict(GG="z.G",RR="radial z",SS="area z",DR="z.D (radial z)",
        DS="z.D (area z)",DD="speed z")
    items=[]
    if c!=1 or not any(m):
        pc='v.one.bound' if abs(c.p)==1 else f'(v.num {abs(c.p)}).bound'
        if c<0:pc=f'{pc}.neg'
        if c.q!=1:pc=f'(fraction {pc} {c.q})'
        items.append((str(c) if c>0 and c.q==1 else f'({c})',pc))
    for n,e in zip(r.names,m):
        if not e:continue
        f=specials[n] if n in specials else jet(n)
        if n in specials or n in ('X','K','r','p0','t0','p1','t1'):
            q=f'h.{n}'
        else:
            assert f.startswith('algebraMap ℝ F ')
            q=f'(v.real {f.split("ℝ F ")[1]})'
        if e>1:f,q=f'{f}^{e}',f'({q}.pow {e})'
        items.append((f,q))
    f,q=items[0]
    for t,u in items[1:]:f,q=f'{f} * {t}',f'({q}.mul {u})'
    cast='push_cast; ' if any(e>1 for e in m) else ''
    return f,f'({q}.mono (by {cast}linarith only [h.large]))'
def add(ts):
    if len(ts)==1:return ts[0]
    a,b=add(ts[:len(ts)//2])
    c,d=add(ts[len(ts)//2:])
    return f'({a} +\n    {c})',f'(QS.MixedArc.Place.Bound.add {b}\n    {d})'
for name,degree,bound in [('tailC',False,'-2*w'),('middleC',True,'-2*w-1')]:
    ts=[term(m,c) for m,c in rem.terms() if (sum(size(r,m))==3)==degree]
    f,q=add(ts)
    src+=f'''def {name} (z : Jet F) : F :=
    {f}

set_option maxHeartbeats 4600000 in -- verify all terms of one signed weight range
theorem Size.{name}_bound (h : Size v w z) : v.Bound ({name} z) ({bound}) := by
  exact {q}

'''
src+='''set_option maxHeartbeats 4000000 in -- compare all terms with the original C
theorem decomposition (h : Flow z) : z.C = leading z + middleC z + tailC z := by
  simp only [Jet.C,middleC,tailC,leading,radial,area,speed,Jet.G,h.der.add,h.der.sub,h.der.mul]
  ring

theorem Size.middle (h : Size v w z) (q : Correct z) :
    v.Bound (leading z + middleC z) (-2*w) := by
  rw [show leading z + middleC z = -tailC z by linear_combination q.C - decomposition q.toFlow]
  exact h.tailC_bound.neg

theorem Size.compare (h : Size v w z) (q : Correct z) : v.Bound (leading z) (-2*w-1) := by
  simpa only [add_sub_cancel_right] using
    ((h.middle q).mono (by linarith : -2*w-1 ≤ -2*w)).sub h.middleC_bound

end

end QS.RankTransverse.V.Joint
'''
dest.write_text(src)
