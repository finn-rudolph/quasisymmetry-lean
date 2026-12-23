"""Reciprocal tilt trial. Keep four regular coefficients and a leading error, simultaneously."""
from __main__ import r, Row, dot, ssum, add, emit, beat, poly, con, src
from disk import Ring

new='yy BB pp qq rr tt uu vv ww jj UU VV WW'.split()
R=Ring(list(r.names)+new)
y,b,p,q,r4,t,u,v,w,j,U,V,W=(R.g[n] for n in new)
z=R.zero
one=R.one
def const(x):return [R.const(x),z,z,z,z,z]
def mul(a,b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(5)]+[a[0]*b[5]+a[5]*b[0]]
def plus(a,b):return [u+v for u,v in zip(a,b)]
def step(a,n):
    return mul([-one,z,z,z,-2*y*t,z],[(i-n)*a[i] for i in range(5)]+[(j-n)*a[5]])
def shift(a,k):return ([z]*k+a)[:5]+[z] if k else a
table={n: const(a) for n,a in R.g.items()}
table.update(K=[b,z,-b*p,-2*b*q/3,b*(p**2+2*y*t-r4)/2,U],
             r=[y,z,y*p,2*y*q/3,y*(p**2-2*y*t+r4)/2,-y**2*U],
             X=const(1),p0=[2*one,z,p,q,r4,V],t0=[z,t,u,v,w,W])
for nm in 'pt':
    for i in range(1,7):table[nm+str(i)]=step(table[nm+str(i-1)],i)

def val(f):
    ans=const(0)
    for m,c in f.terms():
        piece=const(c)
        for n,i in zip(r.names,m):
            for _ in range(i):piece=mul(piece,table[n])
        ans=plus(ans,piece)
    return ans
def nm(n):
    assert n not in ('UU','VV','WW','jj')
    return ('d.'+n[0] if n in new else '(z.c.'+con(n)+')')
def tar(n):
    if n=='jj':return '(l:E)'
    if n in ('UU','VV','WW'):return n[0]
    return '(s.real '+nm(n)+')'
def show(f,n=nm):return poly(R,f,n) if f else '0'
def vec(a):return '⟨'+',\n      '.join(show(u) for u in a[:5])+'⟩'
def vd(a):return '('+show(a[5],tar)+')'
def index(n):return {'X':1,'K':2,'r':-2}.get(n,int(n[1:])+1 if n[0] in 'pt' else 0)

pre="""variable {d : Trial} {l : ℚ} {U V W : E} {J : F}

namespace TestJet

variable (f : TestJet z s J Y d l U V W)
include f

"""
end="""end TestJet
"""
simp='Series4.mk.injEq,Series4.var,Series4.pure,Series4.neg,Series4.plus,Series4.prod,Trial.curv,Trial.recip,Trial.velo,Trial.spin'
maps='map_add,map_mul,map_neg,map_ofNat,map_one,map_zero,map_sub,map_pow,map_div₀,Nat.cast_ofNat,Nat.cast_one'
def compare(ex,definition='',extra=''):
    return f"""  apply {ex}.congr rfl
  · try simp only [{simp}{extra}]
    all_goals try simp only [zero_add,add_zero,mul_zero,zero_mul,one_mul,mul_one,neg_zero]
    all_goals repeat' first | apply And.intro | exact True.intro | ring1
  try simp only [{simp},{maps}{extra}]
  all_goals ring
"""

def derivative():
    s=pre
    for ch in 'pt':
        fld='z.p' if ch=='p' else 'z.T'
        for i in range(1,6):
            name=ch+str(i)
            point=ch+'g' if i==1 else ch+str(i-1)
            a=table[name]
            s+=beat(2,'the next arclength jet in reciprocal tilt')+f"""theorem {name} :
    f.win.Scaled (z.D^[{i}] {fld}) {i+1} ({vec(a)}) {vd(a)} := by
  rw [Function.iterate_succ_apply']
  have mem : z.D^[{i-1}] {fld} ∈ z.curve J := by
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
    repeat' apply f.data.closed
    exact f.data.{fld[-1]}
  have v := f.diff (n := {i}) f.{point} mem
{compare('v',extra=',Series4.step,Series4.euler,Trial.drift,Nat.cast_one,Nat.cast_ofNat')}

"""
    emit('Jets4','TrialDiff','Normalized jets and the indicial factors for both columns.',s+end)

def proof(m,c):
    assert c.q==1
    terms=[]
    if c!=1 or not any(m):
        a=abs(int(c))
        com='f.win.one' if a==1 else '(f.win.number '+str(a)+')'
        terms.append('('+com+'.neg)' if c<0 else com)
    for n,i in zip(r.names,m):
        if not i:continue
        if n in ('p0','t0'):q='f.'+n[0]+'g'
        elif n in ('X','r','K'):q='f.'+n.lower()+'g'
        elif n[0] in 'pt':q='f.'+n
        else:q='(f.win.const '+nm(n)+')'
        a=q if i==1 else '('+q+'.square)'
        for _ in range(2,i):a='('+a+'.more '+q+')'
        terms.append(a)
    a=terms[0]
    for b in terms[1:]:a='('+a+'.mul '+b+')'
    return a

def row(k,build=False):
    raw=Row(k)
    target=dict(Q=4,C=5,M=4,N=7)[k]
    number=5 if k in 'QC' else 3
    total=const(0)
    layers=[]
    for i,(weight,h) in enumerate(raw.gs):
        loss=target-dot(weight,[2,1,1,1,1])
        if loss<0:
            assert k=='M' and i==0
            layers.append((i,loss,h,None))
            continue
        a=None if loss>=number else shift(val(h),loss)
        if a:total=plus(total,a)
        layers.append((i,loss,h,a))
    print(k,'groups',len(layers),'high',sum(a is not None for i,l,h,a in layers),flush=True)
    for n,f in enumerate(total):print(n,len(f),str(f)[:800],flush=True)
    if build:prove(k,target,number,layers,total,raw)
    return total

def prove(k,target,number,layers,total,raw):
    ss=pre
    proofs=[]
    for i,l,h,a in layers:
        left='layer'+k+str(i)
        if l<0:
            proofs.append('special')
        elif not a:
            proofs.append('(f.win.drop (n := '+str(target)+') (top_'+left+' (f.toGrowing.linearPair f.spin)) (by push_cast;linarith only [lim]) (by norm_num))')
        else:
            title='trial'+k+str(i)
            pr=add([proof(m,c) for m,c in h.terms()])+'.higher'*l
            ss+=beat(7,'constant through fourth coefficients and the linear perturbation')+f"""private theorem {title} :
    f.win.Scaled ({left} z) {target} ({vec(a)}) {vd(a)} := by
  unfold {left}
{compare('('+pr+')')}

"""
            proofs.append('f.'+title)
    precond='' if number==5 else ' (lim : l < 3)'
    spec=''
    if k=='M':
        precond+=' (h : Correct z)'
        spec="""  have special : f.win.Scaled (layerM0 z) 4 (.pure 0) 0 := by
    have e : layerM0 z = 0 := by
      rw [layerM0,f.crossProfile h le_rfl,map_div₀,map_mul,map_ofNat]
      ring
    rw [e]
    unfold Window.Scaled Window.Fits
    simp only [Series4.pure,Series4.val,mul_zero,map_zero,zero_mul,add_zero,sub_zero]
    exact s.zero _
"""
    ss+=f"""omit f in
def shape{k} (z : Jet F) (d : Trial) : Series4 := {vec(total)}

set_option maxRecDepth 16384 in
{beat(17,'collect the trial coefficients across homogeneous groups')}theorem series{k}{precond} :
    f.win.Scaled (layer{k} z) {target} (shape{k} z d) {vd(total)} := by
{spec}  {'have lim := f.win.lim' if number==5 else 'skip'}
  unfold layer{k} shape{k}
{compare(add(proofs))}

"""
    ss=ss.replace('omit f in\ndef shape','def shape')
    emit('Series'+k,'Jets4 Roots Layers'+k,'Reciprocal tilt coefficients of '+k+'.',ss+end)

def gen(ks):
    derivative()
    data={k:row(k,True) for k in ks}
    if 'Q' in ks and 'C' in ks:solve(data)


from flint import fmpq
def solve(data):
    from __main__ import ssum
    def rn(n):
        if n in new:return n
        return nm(n)
    body="""variable {z : Jet F}

/-- The p and spin coefficients at degree two in the reciprocal tilt chart. -/
def Trial.Fixed (d : Trial) (z : Jet F) : Prop :=
  (d.y = -1/9 ∧ d.p = (z.c.I^2-d.t^2)/15 ∧ d.u = -z.c.j/3) ∨
  (d.y = 5/583 ∧ d.p = 5*(z.c.I^2-d.t^2)/703 ∧ d.u = 1821*z.c.j/(3*3203))

"""
    tasks=list(zip(['tt','pp','uu','qq','vv','rr','ww'],
                   [data['C'][1],data['Q'][2],data['C'][2],data['Q'][3],data['C'][3],data['Q'][4],data['C'][4]]))
    for y0,name in [(fmpq(-1,9),'One'),(fmpq(5,583),'Two')]:
        e0=-6-80*y0
        values=dict(e=e0,yy=y0,BB=1/y0,H13=R.g['j']*e0/4)
        body+=beat(5,'solve the triangular degree one through four conditions over the reals')+f"""theorem trial{name} (z : Jet F) (he : z.c.e = -6-80*({y0})) (hi : z.c.higher 1 3 = z.c.e*z.c.j/4) :
    ∃ d : Trial, d.y = {y0} ∧ d.Laws z ∧ d.Fixed z := by
"""
        for key,f in tasks:
            a=R.sub(f,**values)
            coeff=R.diff(a,key)
            assert not R.diff(coeff,key)
            c=next(iter(coeff.terms()))[1]
            rest=R.sub(a,**{key:0})
            expr=-rest/c
            assert not R.sub(a,**{key:expr})
            print('solve',name,key,c,len(expr),str(expr)[:80],flush=True)
            body+=f"""  obtain ⟨{key},h{key}⟩ : ∃ {key} : ℝ, {show(a,rn)} = 0 :=
    ⟨{show(expr,rn)},by ring⟩
"""
        body+=f"""  let d : Trial := ⟨{y0},{1/y0},pp,qq,rr,tt,uu,vv,ww⟩
  refine ⟨d,rfl,⟨by norm_num [d],he,{'Or.inl' if name=='One' else 'Or.inr'} rfl,?_,?_⟩,?_⟩
  · simp only [TestJet.shapeQ,d,Series4.pure,Series4.mk.injEq,he]
    refine ⟨by ring,True.intro,?_,?_,?_⟩
    · linear_combination hpp
    · linear_combination hqq
    · linear_combination hrr
  · simp only [TestJet.shapeC,d,Series4.pure,Series4.mk.injEq,hi,he]
    refine ⟨True.intro,?_,?_,?_,?_⟩
    · linear_combination htt
    · linear_combination huu
    · linear_combination hvv
    · linear_combination hww
  · {'left' if name=='One' else 'right'}
    refine ⟨rfl,?_,?_⟩ <;> dsimp only [d] <;> linarith only [hpp,huu]

"""
    emit('Solutions','Indicial','The trial polynomials are common to both orientations at every pole of their type.',body)


def second(ks):
    data={}
    for k in ks:
        raw=Row(k)
        s=pre
        target={'M':4,'N':7}[k]
        proofs=[]
        total=const(0)
        for i,(weight,h) in enumerate(raw.gs):
            left='layer'+k+str(i)
            loss=target-dot(weight,[2,1,1,1,1])
            if loss<0:
                assert i==0 and k=='M'
                proofs.append('special')
            elif loss>=3:
                proofs.append('(f.win.drop (n := '+str(target)+') (top_'+left+' (f.toGrowing.linearPair f.spin)) (by push_cast;linarith only [lim]) (by norm_num)).short')
            else:
                a=shift(val(h),loss)
                total=plus(total,a)
                name='second'+k+str(i)
                import re
                tests=[]
                for m,cf in h.terms():
                    pr=proof(m,cf)
                    pr=re.sub(r'f\.(?:[xkrpt]g|[pt]\d)|\(f\.win\.(?:const \(z\.c\.[^()]+\)|number \d+)\)|f\.win\.one',lambda m:m[0]+'.short',pr)
                    pr=pr.replace('.short.neg','.neg.short')
                    tests.append(pr)
                pr=add(tests)+'.higher'*loss
                s+=beat(5,'compute the three coefficients through the resonance test')+f"""private theorem {name} :
    f.win.Short ({left} z) {target} ({show(a[0])}) ({show(a[1])}) ({show(a[2])}) := by
  unfold {left}
  apply ({pr}).congr
  all_goals simp only [Series4.pure,Series4.neg,Trial.curv,Trial.recip,Trial.velo,Trial.spin,
    zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,neg_zero] <;> ring

"""
                proofs.append('f.'+name)
        spec=''
        if k=='M':
            spec="""  have special : f.win.Short (layerM0 z) 4 0 0 0 := by
    have e : layerM0 z = 0 := by
      rw [layerM0,f.crossProfile h le_rfl,map_div₀,map_mul,map_ofNat]
      ring
    rw [e]
    have a : f.win.Scaled 0 4 (.pure 0) 0 := by
      unfold Window.Scaled Window.Fits
      simp only [Series4.pure,Series4.val,mul_zero,map_zero,zero_mul,add_zero,sub_zero]
      exact s.zero _
    exact a.short
"""
        s+=f"""set_option maxRecDepth 16384 in
{beat(20,'collect the coefficient through second order across all groups')}theorem coeff{k} (h : Correct z) (lim : l < 3) (lo : 2 < l) :
    {show(total[2])} = 0 := by
{spec}  have g : f.win.Short (layer{k} z) {target} ({show(total[0])}) ({show(total[1])}) ({show(total[2])}) := by
    unfold layer{k}
    apply {add(proofs)}.congr
    all_goals simp only [Series4.pure,zero_mul,mul_zero,zero_add,add_zero] <;> ring
  exact g.coefficient (vanish_layer{k} h.{k}) lo

"""
        s=s.replace('all_goals simp only','all_goals try simp only').replace('] <;> ring',']\n  all_goals ring').replace('zero_add,add_zero]\n  all_goals ring','zero_add,add_zero]\n    all_goals ring')
        emit('Second'+k,'Jets4 Roots Short Layers'+k,'The degree-two coefficient of '+k+'.',s+end)
        data[k]=total[2]
    if 'M' in ks and 'N' in ks:
        C=row('C')[1]
        for y0,h0,p0 in [(fmpq(-1,9),fmpq(79,54),fmpq(1,15)),(fmpq(5,583),3*fmpq(2414751,679778),fmpq(5,703))]:
            subs=dict(yy=y0,BB=1/y0,H22=h0,e=-6-80*y0,pp=p0*(R.g['I']**2-t**2))
            f=R.sub(data['N']+6*b*data['M'],**subs)
            C1=R.sub(C,**subs)
            cf=R.diff(f,'H04')/(72/y0)
            print('eliminate',y0,cf,f-cf*C1,flush=True)
