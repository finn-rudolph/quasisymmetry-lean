"""Generate exact division-free certificates for scalar elimination in the complex chart.

All identities here are replayed in ClockRationalProjectionCombination. We use
a finite field to choose a square minor only. Its exact solution, verified over
Q, supplies an ordinary integer combination with nonzero right side.
"""
from pathlib import Path
from math import gcd,lcm
from itertools import combinations_with_replacement
from flint import fmpz_mat, nmod_mat, fmpq as Q, fmpq_mpoly_ctx
import clock_rational_projection as src
from clock_rational_projection import sub, g, t, S, D, R



def primitive(p):
    z = list(p.to_dict().values())
    c = Q(gcd(*(int(u.p) for u in z)), lcm(*(int(u.q) for u in z)))
    return p / c


def monom(n,h):
    for k in range(h+1):
        for ix in combinations_with_replacement(range(n),k):
            yield tuple(ix.count(i)for i in range(n))


def pivots(A):
    B,rank=A.rref()
    i=0
    for j in range(rank):
        while not B[j,i]:
            i+=1
        yield i
        i+=1


def macaulay(fs,ctx,d,goal):
    """Choose rows and columns over F_p. Solve and verify the identity over Q."""
    assert all(c.q == 1 for f in [*fs,goal] for c in f.to_dict().values())
    rows=[]
    for i,f in enumerate(fs):
        for t in monom(len(ctx.gens()),d-f.total_degree()):
            rows.append((i,t,{tuple(a+b for a,b in zip(m,t)):int(c)
                               for m,c in f.to_dict().items()}))
    s=sorted(set.union(*(set(r)for i,t,r in rows)))
    ix={m:i for i,m in enumerate(s)}
    prime=1000000007
    A=nmod_mat(len(rows),len(s),prime)
    for i,(_,_,r) in enumerate(rows):
        for m,c in r.items():
            A[i,ix[m]]=c%prime
    I=list(pivots(A.transpose()))
    J=list(pivots(A))
    print("Macaulay",len(rows),len(s),len(I),flush=True)
    Z=fmpz_mat([[rows[i][2].get(s[j],0)for i in I]for j in J])
    B=fmpz_mat([[int(goal.to_dict().get(s[j],0))] for j in J])
    H=Z.solve(B)
    coeffs=[{} for _ in fs]
    for k,i in enumerate(I):
        j,m,_=rows[i]
        if H[k,0]:
            coeffs[j][m]=H[k,0]
    ps=[ctx.from_dict(v)for v in coeffs]
    assert sum(a*b for a,b in zip(ps,fs))==goal
    return ps


class Chain:
    """Each step records a checked integer combination and one guard."""
    def __init__(self):
        self.data={}
        self.values={}
        self.args={}
        self.proofs={}
        self.guards={}
        self.steps=[]
    def given(self,k,x,arg,proof):
        self.values[k]=x
        self.args[k]=arg
        self.proofs[k]=proof
    def step(self,key,target,ws,guard='un',formula=None):
        factor=self.guards[guard][0]
        assert sum(w*self.values[k]for k,w in ws.items())==target*factor, key
        den=lcm(*(int(c.q)for w in ws.values()for c in w.to_dict().values()))
        terms=[]
        for k,w in ws.items():
            if not w: continue
            name=key+"_"+k
            self.data[name]=w*den
            terms.append((name,self.args[k],self.proofs[k]))
        if formula is None:
            self.data[key]=target
            formula=f'(raw Tables.{key})'
        self.steps.append((key,terms,den,guard,formula))
        self.given(key,target,formula,'h_'+key)

    def test(self,s):
        key,terms,den,guard,formula=s
        name=self.guards[guard][1]
        l=',\n    '.join(f'(Tables.{n},{a})'for n,a,_ in terms)
        return (f'theorem check_{key} : test [\n    {l}]\n'
                f'    {den} {name} {formula} = true := by decide +kernel\n')

    def proof(self,s,indent='  '):
        key,terms,den,guard,formula=s
        nz=self.guards[guard][2]
        hyps=', '.join([p for _,_,p in terms]+['trivial'])
        return (f'{indent}have h_{key} : regular x {formula} :=\n'
                f'{indent}  fun _ => derive check_{key} {nz} ⟨{hyps}⟩\n')


def complexproj(p):
    w=(-17*(g+t)-55+12*S+45*D+6*R)/36
    pp=(-17*g*t+2-6*S-9*D+36*w+6*R*(g+t))/18
    return sub(sub(p,W=w,O=pp),S=g*t*R)
def complex_chain():
    ctx=fmpq_mpoly_ctx.get(('g','t','H','D','R','C','I'))
    g,t,H,D,R,C,I=ctx.gens()
    one=ctx.constant(1)
    K=(g*t)**6
    E=g-t
    G=K*E
    W=g+t
    O=g*t
    book=Chain()
    book.guards={'ge':(G,'guard','hg'),'un':(one,'(const 1)','(unit_one x)')}
    w=src.windows()
    for side,i,j in [('p',0,1),('n',1,0)]:
        for key in ['Q2','Q3','C2','C3']:
            p=w[key]
            assert p.total_degree()<=16
            q=src.sub(complexproj(p),g=src.t,t=src.g) if i else complexproj(p)
            table=['g','t','H','D','R','C12','I']
            assert all(d==0 or k in table for k,d in zip(src.names,q.degrees()))
            value=ctx.from_dict({tuple(k[src.names.index(l)]for l in table):c for k,c in q.to_dict().items()})*36**16
            book.given(key+side,value,f'((chart {i} {j}).apply Tables.{key})',side+'.'+key.lower())
    L=6**30*36**16
    def terms(coef):
        # Remove the next-to-leading U^3 correction on Q1,C4 by Q2,C5.
        out={}
        for side,a,b in [('p',g,t),('n',t,g)]:
            f=lambda k:coef.get(k+side,ctx.constant(0))
            out['Q2'+side]=(f('q2')-6*(1+R*b)*f('q1'))*a**2*b**6/(3*L)
            out['Q3'+side]=f('q1')*a**2*b**6/(3*L)
            out['C2'+side]=(f('c5')-6*a*(1+R*b)*f('c4'))*b**6/(24*L)
            out['C3'+side]=f('c4')*a*b**6/(24*L)
        p=sum(v*book.values[k]for k,v in out.items())//G
        assert p*G==sum(v*book.values[k]for k,v in out.items())
        return p,out

    Dp=81*D-36*R*H*O-6*R*O+6*R+W-73
    p,ds=terms(dict(q2p=one,q2n=-one))
    assert p==Dp*(-Q(2,27))
    book.step('pivot',Dp,{k:v*(-Q(27,2))for k,v in ds.items()},'ge')

    def remD(p,weights):
        q=p.compose(g,t,H,D-Dp/81,R,C,I)
        return q,dict(weights,pivot=-G*((p-q)//Dp))

    A=2*R*O-W
    B=45*R*H*O-6*R*O+6*R+W+8
    split,cs=remD(*terms(dict(q1p=E+W,q1n=E-W,q2p=-2*E,q2n=-2*E)))
    assert split==(-Q(16,243))*A*B
    book.step('branches',A*B,{k:v*(-Q(243,16))for k,v in cs.items()},'ge','(times altA altB)')
    fs=[remD(*terms(z))for z in [
        dict(c5p=one,c5n=-one),
        dict(q1p=one,q1n=-one,q2p=2*R*E,q2n=2*R*E),
        dict(q2p=E,q2n=E),
        dict(c4p=one,c4n=-one,c5p=-2*E,c5n=-2*E)]]
    # Lift a symmetric polynomial in g,t to W=g+t and O=g*t.
    def sym(p):
        q=p.compose(g,C-g,H,D,R,C,I)%(g*g-C*g+I)
        assert q.degrees()[0]==0 and q.compose(g,t,H,D,R,W,O)==p
        return q
    ctx3=fmpq_mpoly_ctx.get(('R','H','O'))
    for tag,alt,root in [('A',A,2*R*I),('B',B,6*R*I-45*R*H*I-6*R-8)]:
        book.given('alt'+tag,alt,'alt'+tag,'halt')
        small=[]
        for j,(p,ws) in enumerate(fs):
            v=primitive(sym(p).compose(g,t,H,D,R,root,I))
            q=v.compose(g,t,H,D,R,W,O)
            assert all(k in [2,4,6]or not d for k,d in enumerate(v.degrees()))
            small.append(ctx3.from_dict({(k[4],k[2],k[6]):c for k,c in v.to_dict().items()}))
            den=sym(p).compose(g,t,H,D,R,root,I).leading_coefficient()/v.leading_coefficient()
            out={k:c/den for k,c in ws.items()}
            out['alt'+tag]=G*((q-p/den)//alt)
            book.step('row'+tag+str(j),q,out,'ge')
        ps=macaulay(small,ctx3,10,ctx3.constant(1))
        book.step('finish'+tag,one,{'row'+tag+str(i):p.compose(R,H,O) for i,p in enumerate(ps)},formula='(const 1)')
    return book



def output(name, code):
    path = Path(__file__).resolve().parents[1] / f"QS/Data/ClockRationalProjection{name}.lean"
    path.write_text(code)
    print(path, len(code))


def complex_output(book):
    src.write("Complex",book.data)
    checks="\n".join(book.test(s) for s in book.steps)
    proof="".join(book.proof(s)for s in book.steps[:2])
    proof+="""
  have he := h_branches (by decide +kernel)
  rw [val_times _ _ _ (by decide +kernel : (times altA altB).ok = true)] at he
  rcases mul_eq_zero.mp he with ha | hb
"""
    for j,k in enumerate("AB"):
        proof+=f"  · have halt : regular x alt{k} := fun _ => h{k.lower()}\n"
        proof+="".join(book.proof(s,'    ') for s in book.steps[2+5*j:7+5*j])
        proof+=f"    have h := h_finish{k} rfl\n    rw [num _ _ rfl, Int.cast_one] at h\n    exact one_ne_zero h\n"
    output("ComplexCheck","""module

public import QS.Lib.ClockRationalProjectionComplex
public import QS.Data.ClockRationalProjectionComplex

/-! Generated by gen/clock_rational_scalar.py, complex_chain.
The Q₂ difference gives the D pivot. A combination of the next
two harmonics then factors as altA * altB. In each branch we
retain the C₅ difference, Q₁ difference corrected by Q₂, Q₂
mean and C₄ difference corrected by the C₅ mean. Their ideal
contains 1, with degree-ten certificates in R, H and gt. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection.Nonreal

open ActiveClock Packed

noncomputable section

def guard := times (raised (times (v 0) (v 1)) 6) (minus (v 0) (v 1))

def altA := minus (prod [const 2,v 4,v 0,v 1]) (Packed.plus (v 0) (v 1))

def altB := collect [prod [const 45,v 4,v 2,v 0,v 1],
  prod [const (-6),v 4,v 0,v 1],sm 6 (v 4),v 0,v 1,const 8]

"""+checks+"""
theorem excludes {x : ℕ → ℂ} (p : Cols x 0 1) (n : Cols x 1 0)
    (h₀ : x 0 ≠ 0) (h₁ : x 1 ≠ 0) (hd : x 1 ≠ x 0) : False := by
  have hd' : unitAt x (minus (v 0) (v 1)) := by
    intro _
    rw [minus,val_plus,val_neg,var _ _ rfl,var _ _ rfl,← sub_eq_add_neg]
    exact sub_ne_zero.mpr (Ne.symm hd)
  have hg : unitAt x guard := (((unit_var h₀).mul (unit_var h₁)).pow 6).mul hd'
"""+proof+"""
end
end QS.ClockCurve.Rational.Projection.Nonreal
""")


if __name__=='__main__':
    complex_output(complex_chain())
