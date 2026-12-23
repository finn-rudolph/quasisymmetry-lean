"""Real elimination for the quadratic chart.

From the repository root, run python3 gen/clock_rational_real.py.
The guards on the reduced system are collected as factors of the exact
polynomial identities. The Lean proof checks each identity before using it.
"""
from clock_rational_scalar import Chain, fmpq_mpoly_ctx, macaulay, output, primitive, src

ctx=fmpq_mpoly_ctx.get(('v','m','w','u','d','c','i'))
v,m,w,u,d,c,i=ctx.gens()
one=ctx.constant(1)
zero=ctx.constant(0)
N=36*u**3
# Before the change w -> w0, the third slot represents n I₂/g.
PP=-24*(2-u)*(1+u)*(1-v)-(45+9*u)*(u-d)-212+68*u-8*u**2+72*(1+u)*w
images=dict(g=36*u**2,t=36*u**2,S=36*u**2*(1-2*v),H=N*(4*m+1),
            C12=36*u*c,W=36*u**2*w,I=36*i,O=u*PP,D=18*u**2*(u-d+6))
def actual():
    for k,p in src.windows().items():
        assert p.total_degree()<=16
        s=zero
        for ex,C in p.to_dict().items():
            x=C*N**(16-sum(ex))
            for a,h in zip(src.names,ex):
                if h:x*=images[a]**h
            s+=x
        yield k,s
def strip(p):
    for x in [v,m,v-1,4*m+1,u,24*v-7]:
        while p and not p%x:p=p//x
    return primitive(p)
def sub(p,**kw):
    return p.compose(*(kw.get(k,s) for k,s in zip('vmwudci',ctx.gens())))

# After substitution it is (n I₂/g+4v+8vm)/(4m), well defined since m is guarded.
w0=4*m*w-4*v-8*v*m
A0=4*v**2-5*v+w**2-2*w+2
B=4*v*A0-w**2
units=[(v,'v'),(m,'m'),(v-1,'j'),(4*m+1,'h'),(u,'u'),(24*v-7,'s')]
patch=[(B,'b'),(A0,'a'),(w,'w')]+units


def coeff(f,y,j):
    idx='vmwudci'.index(y)
    return ctx.from_dict({tuple(k if i!=idx else 0 for i,k in enumerate(t)):a
                          for t,a in f.to_dict().items() if t[idx]==j})


class Proof(Chain):
    def __init__(self):
        super().__init__()
        self.guards['un']=(one,'(const 1)','(unit_one x)')
        self.active=units
    def guard(self,g):
        assert g
        t=g
        out=[]
        for z,s in self.active:
            j=0
            while not t%z:
                t=t//z
                j+=1
            if j:
                base="(v "+str({'v':0,'m':1,'u':3,'w':2}[s])+")" if s in 'vmuw' else "unit"+s.upper()
                e="h."+s if s in 'vmjhus' else "h"+s
                out.append((f"(raised {base} {j})",f"({e}.pow {j})"))
        assert t==one,t
        if not out:return 'un'
        p,r=out[0]
        for x,y in out[1:]:
            p=f"(times {p} {x})"
            r=f"({r}.mul {y})"
        self.guards[p]=(g,p,r)
        return p
    def infer(self,name,ws,goal=None,formula=None):
        # Strip only listed units. All divisions here result in checked products in Lean.
        ws={k:a*one for k,a in ws.items()}
        s=sum(self.values[k]*a for k,a in ws.items())
        assert s
        f=s
        for z,_ in self.active:
            while not f%z:
                f=f//z
        f=primitive(f) if goal is None else goal
        p=s//f
        assert p and p*f==s
        t=p
        for z,_ in self.active:
            while not t%z:t=t//z
        assert t.is_constant() and t
        scale=t.leading_coefficient()
        self.step(name,f,{k:y/scale for k,y in ws.items()},self.guard(p/scale),formula)
        return f
    def reduce(self,key,f,p,z,sign=1,formula=None):
        """Replace z using r*z-b=0, multiplying through by r^deg_z(f)."""
        row=self.values[f]; rel=self.values[p]
        n=row.degrees()['vmwudci'.index(z)]
        r=rel.derivative(z)
        assert not r.derivative(z)
        b=r*ctx.gens()['vmwudci'.index(z)]-rel
        new=sum(coeff(row,z,j)*r**(n-j)*b**j for j in range(n+1))
        return self.infer(key,{f:sign*r**n,p:sign*((new-row*r**n)//rel)},formula=formula)
    def finish(self,key,names,variables,goal,degree):
        ids=['vmwudci'.index(s) for s in variables]
        ring=fmpq_mpoly_ctx.get(tuple(variables))
        args=[ctx.gens()[j] for j in ids]
        def to_ring(t):
            y=ring.from_dict({tuple(k[j]for j in ids):c for k,c in t.to_dict().items()})
            assert y.compose(*args)==t
            return y
        fs=[to_ring(self.values[j])for j in names]
        qs=macaulay(fs,ring,degree,to_ring(goal))
        self.step(key,one,{n:q.compose(*args) for n,q in zip(names,qs)},
                  self.guard(goal),formula='(const 1)')


def build():
    h=Proof()
    rows={}
    for name,p in actual():
        tag='in'+name
        h.given(tag,sub(p,w=w0),f'(chart.apply Tables.{name})','y.'+name.lower())
        rows[name]=strip(p)
        h.infer('r'+name,{tag:one},sub(rows[name],w=w0))
    c2=rows['C2']
    c3=rows['C3']
    cp=c2.derivative('c')
    ip=c3.derivative('i')
    # Both pivots are constants after homogenization.
    assert cp==48 and ip==-144
    # C2 and C3 remove c12 and nI4 from all three M entries.
    for j in [2,3,4]:
        k='M'+str(j)
        f=rows[k]
        ic=-f.derivative('i')/ip.leading_coefficient()
        cc=-(f+ic*c3).derivative('c')/cp.leading_coefficient()
        rows[k]=strip(f+ic*c3+cc*c2)
        h.infer('e'+k,{'r'+k:one,'rC3':sub(ic,w=w0),'rC2':sub(cc,w=w0)},
                sub(rows[k],w=w0))
    # The first Q pivot and the linear m identity.
    h.infer('bend',{'rQ3':-one,'rQ2':(2-2*v)})
    q=12*v**2-28*v+15+(-8*v+4)*m
    drow=h.infer('dPivot',{'rQ4':one,'rQ2':-q-2*(6*v-7)*(2-2*v),'rQ3':2*(6*v-7)})
    assert drow.derivative('d')==v-1
    mp=h.reduce('mPivot','bend','dPivot','d',formula='pivotM')
    assert mp==-(v*A0+m*B)
    for k in ['Q2','M2','M3','M4']:
        h.reduce('f'+k,('r' if k=='Q2' else 'e')+k,'dPivot','d',-1)
    h.stage1=len(h.steps)
    # w=0. The guard 4m+1 reduces mPivot to a quadratic in v.
    h.given('wzero',w,'(v 2)','hw0')
    h.infer('exception',{'mPivot':-one,'wzero':(mp-sub(mp,w=zero))//w})
    ex=h.values['exception']
    assert ex==4*v*v-5*v+2
    for k in ['Q2','M2','M3','M4']:
        p=h.values['f'+k]
        y=sub(p,w=zero)
        h.infer('spec'+k,{'f'+k:one,'wzero':(y-p)//w,'exception':-(y//ex)})
    h.finish('special',['exception','specQ2','specM2','specM3','specM4'],'vmu',one,7)
    h.stage2=len(h.steps)
    # At w nonzero, B and A0 are also units by mPivot.
    h.active=patch
    f=h.values['fQ2']; lc=coeff(f,'u',2)
    assert lc==-(v-1)*(24*v-7)
    # Reduce the three cubics in u modulo f, then substitute m=-v A0/B.
    for k in ['M2','M3','M4']:
        t=h.values['f'+k]
        r=zero
        for j in [3,2]:
            s=coeff(t,'u',j)*u**(j-2)
            r=lc*r-s
            t=lc*t-s*f
        h.infer('red'+k,{'f'+k:lc**2,'fQ2':r})
    for k in ['Q2','M2','M3','M4']:
        h.reduce('z'+k,('f' if k=='Q2' else 'red')+k,'mPivot','m')
    # Small linear combinations expose factors on the excluded loci.
    h.infer('linP',{'zM3':1,'zM2':7})
    h.infer('linQ',{'zM4':1,'zM2':7*w**2})
    h.infer('linU',{'linQ':1,'zM2':196*w**2})
    h.infer('lin1',{'linU':1,'zM2':-385*w**2/2})
    h.infer('lin2',{'lin1':1,'linP':-(8*v-12*w**2+24*w-24),'zM2':84*v-91})
    h.infer('lin3',{'lin2':1,'linP':-3})
    h.infer('lin4',{'linP':1,'lin3':w**2})
    # Multiply the short linear rows by u and reduce modulo the quadratic.
    fs=['lin3','lin4','zM2']
    for k in ['lin3','lin4']:
        h.infer('times'+k,{k:u*coeff(h.values['zQ2'],'u',2),
                           'zQ2':-coeff(h.values[k],'u',1)})
        fs.append('times'+k)
    names=[]
    for j,k in [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3)]:
        key='det'+str(j)+str(k)
        a,b=fs[j],fs[k]
        h.infer(key,{a:coeff(h.values[b],'u',1),b:-coeff(h.values[a],'u',1)})
        names.append(key)
    h.finish('finalRow',names,'vw',w**6*(v-1)**6*v**4*B**2,29)
    return h


def real_output(h):
    src.write("Real",h.data)
    checks="\n".join(h.test(s) for s in h.steps)
    initials=['mPivot','fQ2','fM2','fM3','fM4']
    names=", ".join('h_'+k for k in initials)
    proof="""structure Initial (x : ℕ → ℂ) : Prop where
  pivot : regular x pivotM
  q2 : regular x (raw Tables.fQ2)
  m2 : regular x (raw Tables.fM2)
  m3 : regular x (raw Tables.fM3)
  m4 : regular x (raw Tables.fM4)

variable {x : ℕ → ℂ}

theorem projected (h : Guards x) (y : Cols x) : Initial x := by
"""
    proof+="".join(h.proof(s)for s in h.steps[:h.stage1])
    proof+=f"  exact ⟨{names}⟩\n\n"
    proof+="""/-- At w=0 the pivot gives 4v²−5v+2=0, with 4m+1 a unit.
The specialized system has a degree-seven certificate for 1. -/
theorem w_unit (h : Guards x) (z : Initial x) : unitAt x (v 2) := by
  intro _ hwzero
  have hw0 : regular x (v 2) := fun _ => hwzero
"""
    proof+=f"  obtain ⟨{names}⟩ := z\n"
    proof+="".join(h.proof(s)for s in h.steps[h.stage1:h.stage2])
    proof+="""  have ht := h_special rfl
  rw [num _ _ rfl, Int.cast_one] at ht
  exact one_ne_zero ht

/-- On the other patch, eliminate m and take seven minors in u.
The degree-29 certificate gives w⁶(v−1)⁶v⁴ B², a unit here. -/
theorem excludes (h : Guards x) (y : Cols x) : False := by
  have z := projected h y
  have hw := w_unit h z
  obtain ⟨ha,hb⟩ := patch h hw z.pivot
"""
    proof+=f"  obtain ⟨{names}⟩ := z\n"
    proof+="".join(h.proof(s)for s in h.steps[h.stage2:])
    proof+="""  have ht := h_finalRow rfl
  rw [num _ _ rfl, Int.cast_one] at ht
  exact one_ne_zero ht
"""
    output("RealCheck","""module

public import QS.Lib.ClockRationalProjectionQuad
public import QS.Data.ClockRationalProjectionReal

/-! Generated by gen/clock_rational_real.py, build. The two C rows
solve for c₁₂ and nI₄. Two combinations of the Q rows expose the
pivots in δ and m. The projected rows are quadratic in u for Q
and cubic in u for M. All later reductions are integer combinations,
including the special locus w=0. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection.Quad

open ActiveClock Packed

noncomputable section

"""+checks+"\n"+proof+"""
end
end QS.ClockCurve.Rational.Projection.Quad
""")


if __name__=='__main__':
    real_output(build())
