from output import OUT
from correct import identities
from reduce import jet
import sys
r,rows,_=identities()

src='''module

public import QS.Proofs.TransverseAlgSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! First variations of the actual corrected disk rows.
Each monomial uses the first difference rule at the reference jets.
-/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}


/-- U is the first variation of s+2b. H, L and V are those of
Dα/p², D²α/p³ and D²β/p³ around 0, 0 and 4b+2b²t respectively. -/
structure Jets (l : Scale σ) (z : Jet F) (T B : F)
    (t b x A U H L V K r : R) : Prop where
  hK : Slice l 0 z.K z.K K 0
  hr : Slice l 0 z.r z.r r 0
  hX : Slice l 1 z.X 0 0 x
  hp0 : Slice l 1 z.p 1 1 0
  ht0 : Slice l 1 z.T T t 0
  hp1 : Slice l 2 (z.D z.p) (-B*T) (-b*t) A
  ht1 : Slice l 2 (z.D z.T) B b (A*t)
  hp2 : Slice l 3 (z.D (z.D z.p)) (-B^2+2*B*T) (-b^2+2*b*t) (-2*A*b*t+H-U*t)
  ht2 : Slice l 3 (z.D (z.D z.T)) (-B^2*T-2*B) (-b^2*t-2*b) (2*A*b+H*t+U)
  hp3 : Slice l 4 (z.D (z.D (z.D z.p))) (B^3*T-2*B^2*T^2+6*B^2-4*B*T)
    (b^3*t-2*b^2*t^2+6*b^2-4*b*t) (-3*A*b^2+6*A*b*t-3*H*b*t+L-3*U*b-V*t)
  ht3 : Slice l 4 (z.D (z.D (z.D z.T))) (-B^3+8*B^2*T+4*B)
    (-b^3+8*b^2*t+4*b) (-3*A*b^2*t-6*A*b+3*H*b+L*t-3*U*b*t+V)

namespace Jets

variable {l : Scale σ} {z : Jet F} {T B : F} {t b x A U H L V K r : R}
variable (j : Jets l z T B t b x A U H L V K r)

def q (t b x A H Z : R) := 4*A - 2*H + x + (b+3*t)*Z

def c (t b x A U H V Z : R) :=
  -4*A*b + 16*A*t + 4*H*b - 8*H*t + 4*U + 2*V - 3*b*x + 4*t*x +
    (2*b^2+7*b*t+22*t^2-26)*Z

def m (t b x A U H V Z I : R) :=
  -2*A*b^2 + 112*A*b*t + 152*A*t^2 - 24*A - 2*H*b^2 - 16*H*b*t - 62*H*t^2 -
    10*H + 6*U*b + 32*U*t - 2*V*b + 3*b^2*x + 35*b*t*x + 41*t^2*x - 5*x +
    (b^3+32*b^2*t+89*b*t^2+98*b+93*t^3+227*t)*Z - 4*(b*t+4)*(b+2*t)*I

include j

'''
def one(n):
    return '(Slice.one l)' if n==1 else f'(Slice.num l {n})'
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
        else:q=f'(Slice.real l ({jet(n).split("z.c.")[1].rstrip(")")}))'.replace('l (','l (z.c.')
        if e>1:q=f'({q}.power {e-1})'
        items.append(q)
    h=items[0]
    for i in items[1:]:h=f'({h}.mul {i})'
    assert wt<=target
    if wt+2<=target:return f'({h}.drop {target-wt-2})',True
    return (f'({h}.pad)' if wt<target else h),False

def add(u,v):
    a,p=u
    b,q=v
    key='left' if p else 'right' if q else 'add'
    return f'(Slice.{key} {a}\n      {b})',p and q

def balanced(ts):
    if len(ts)==1:return ts[0]
    i=len(ts)-1 if len(ts)<=4 else len(ts)//2
    if len(ts)-i<=4:
        h=balanced(ts[:i])
        for u in ts[i:]:h=add(h,u)
        return h
    return add(balanced(ts[:i]),balanced(ts[i:]))

targets=dict(Q='0 0 (-4*(1+t^2)*q t b x A H (r*l.c)/3)',
    C='0 0 (-(1+t^2)*c t b x A U H V (r*l.c)/2)',
    M='''(4*z.r*(1+T^2)*(B*T+4)*((B+2*T)^2-2*(1+T^2)))
    (4*r*(1+t^2)*(b*t+4)*((b+2*t)^2-2*(1+t^2)))
    (-2*r*(1+t^2)*m t b x A U H V (r*l.c) (algebraMap ℝ R z.c.I*l.c))''')
for k,n in zip('QCM',(4,5,6)):
    ts=[term(m,c,n) for m,c in rows[k].terms()]
    expr=balanced(ts)[0]
    src+=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in -- collect both coefficients in the full disk row
theorem row{k} : Slice l {n} z.{k}
    {targets[k]} := by
  have d := {expr}
  refine d.replace rfl ?_ ?_ ?_ <;>
    simp only [{k.lower()},zero_mul,mul_zero,neg_zero,zero_add,add_zero,one_mul,mul_one,
      zero_div,pow_zero,pow_one,one_pow,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] <;> ring

'''
src+='''end Jets

end Fast.Conic

end

end QS.RankTransverse.V
'''
dst=OUT/'TransverseAlgLifted.lean'
dst.write_text(src)
