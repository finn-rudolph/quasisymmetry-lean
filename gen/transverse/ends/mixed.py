"""Mixed profile in inverse tilt. Series over C, with the square of the
initial normalized spin negative. Keep the leading discrepancy at a
positive rational loss below four."""
from __main__ import r, Row, dot, ssum, add, emit, beat, poly, con, src
from disk import Ring
from flint import fmpq as Q

new='SS aa bb cc tt uu vv jj UU VV WW'.split()
R=Ring(list(r.names)+new)
S,a,b,c,t,u,v,j,U,V,W=(R.g[n] for n in new)
z=R.zero
one=R.one
y=Q(-3711,57904)
B=1/y
sq=Q(-119795,3711)
def const(x):return [R.const(x),z,z,z,z]
def mul(a,b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(4)]+[a[0]*b[4]+a[4]*b[0]]
def plus(a,b):return [u+v for u,v in zip(a,b)]
def step(a,n):
    return mul([-one,z,z,-2*y*S,z],[(i-n)*a[i] for i in range(4)]+[(j-n)*a[4]])
def shift(a,k):return ([z]*k+a)[:4]+[z] if k else a
# k'=2*t*k*(p-X), drift= -1-2*y*S*t^3. Hence
# A'= -2*(a + b*t + (c-2*y*S)*t^2)*A + ...
k1=-2*a
k2=2*a*a-b
k3=(-2*a*k2-2*b*k1-2*c+4*y*S)/3
r1=-k1
r2=-k2-k1*r1
r3=-k3-k2*r1-k1*r2
table={n: const(e) for n,e in R.g.items()}
table.update(K=[B*one,B*k1,B*k2,B*k3,U],
             r=[y*one,y*r1,y*r2,y*r3,-y**2*U],
             X=const(1),p0=[2*one,a,b,c,V],t0=[S,t,u,v,W])
for nm in 'pt':
    for i in range(1,7):table[nm+str(i)]=step(table[nm+str(i-1)],i)

def val(f):
    ans=const(0)
    for m,h in f.terms():
        piece=const(h)
        for n,i in zip(r.names,m):
            for _ in range(i):piece=mul(piece,table[n])
        ans=plus(ans,piece)
    return ans

def row(k):
    raw=Row(k)
    target=dict(Q=4,C=5,M=4,N=7)[k]
    number=4 if k!='N' else 3
    total=const(0)
    layers=[]
    for i,(weight,h) in enumerate(raw.gs):
        loss=target-dot(weight,[2,1,1,1,1])
        if loss<0:
            assert k=='M' and i==0
            layers.append((i,loss,h,None))
            continue
        o=None if loss>=number else shift(val(h),loss)
        if o:total=plus(total,o)
        layers.append((i,loss,h,o))
    print(k,'groups',len(layers),'high',sum(o is not None for i,l,h,o in layers),flush=True)
    for n,f in enumerate(total):print(n,len(f),str(f)[:120],flush=True)
    return total,layers,raw

def red(f):
    return divmod(f,S*S-sq)[1]
e0=Q(-169,4)
h0=Q(5218041,14476)
given=dict(e=e0,H22=h0,H13=e0*R.g['j']/4)
def scaled(f):return red(R.sub(f,**given))
def div(f,x):
    a,b=R.sub(x,SS=0),R.diff(x,'SS')
    q=R.const(1)
    assert not R.diff(b,'SS')
    d=a*a-b*b*sq
    assert d==R.const(next(iter(d.terms()))[1])
    return red(f*(a-b*S))/next(iter(d.terms()))[1]
def nm(n):
    assert n not in ('UU','VV','WW','jj')
    return ('d.'+n[0] if n in new else '(z.c.'+con(n)+':ℂ)')
def tar(n):
    if n=='jj':return '(l:E)'
    if n in ('UU','VV','WW'):return n[0]
    return '(f.win.cc.res '+nm(n)+')'
def show(f,n=nm):return poly(R,f,n) if f else '0'
def vec(a):return '⟨'+',\n      '.join(show(u) for u in a[:4])+'⟩'
def vd(a):return '('+show(a[4],tar)+')'

pre="""variable {d : Mix} {l : ℚ} {U V W : E} {J : F}

namespace MixJet

variable (f : MixJet z s J Y d l U V W)
include f

"""
end="""end MixJet
"""
simp='Cube.mk.injEq,Cube.var,Cube.pure,Cube.neg,Cube.plus,Cube.prod,Mix.curv,Mix.recip,Mix.velo,Mix.spin'
maps='map_add,map_mul,map_neg,map_ofNat,map_one,map_zero,map_sub,map_pow,map_div₀,Nat.cast_ofNat,Nat.cast_one'
def compare(ex,extra=''):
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
    repeat' apply f.base.data.closed
    exact f.base.data.{fld[-1]}
  have v := f.diff (n := {i}) f.{point} mem
{compare('v',extra=',Cube.step,Cube.euler,Mix.drift,Nat.cast_one,Nat.cast_ofNat')}

"""
    emit('MixJets','MixDiff','Normalized jets and indicial factors for the mixed branch.',s+end)

def prove(k,total,layers,raw):
    from trial import proof
    target=dict(Q=4,C=5,M=4,N=7)[k]
    ss=pre
    proofs=[]
    for i,l,h,o in layers:
        left='layer'+k+str(i)
        if l<0:
            proofs.append('special')
        elif not o:
            proofs.append('(f.win.drop (n := '+str(target)+') (top_'+left+' (f.base.toGrowing.linearPair f.base.spin)) (by push_cast;linarith only [lim]) (by norm_num))')
        else:
            title='mix'+k+str(i)
            pr=add([proof(m,c) for m,c in h.terms()])+'.higher'*l
            ss+=beat(7,'constant through third coefficients and the linear perturbation')+f"""private theorem {title} :
    f.win.Scaled ({left} z) {target} ({vec(o)}) {vd(o)} := by
  unfold {left}
{compare('('+pr+')')}

"""
            proofs.append('f.'+title)
    precond='' if k!='N' else ' (lim : l < 3)'
    spec=''
    if k=='M':
        precond+=' (h : Correct z)'
        spec="""  have special : f.win.Scaled (layerM0 z) 4 (.pure 0) 0 := by
    have e : layerM0 z = 0 := by
      rw [layerM0,f.base.toGrowing.crossProfile h le_rfl,map_div₀,map_mul,map_ofNat]
      ring
    rw [e]
    unfold CWindow.Scaled CWindow.Fits
    simp only [Cube.pure,Cube.val,mul_zero,map_zero,zero_mul,add_zero,sub_zero]
    exact s.zero _
"""
    ss+=f"""def shape{k} (z : Jet F) (d : Mix) : Cube := {vec(total)}

set_option maxRecDepth 16384 in
{beat(24,'collect mixed trial coefficients across homogeneous groups')}theorem series{k}{precond} :
    f.win.Scaled (layer{k} z) {target} (shape{k} z d) {vd(total)} := by
{spec}  {'have lim := f.win.lim' if k!='N' else 'skip'}
  unfold layer{k} shape{k}
{compare(add(proofs))}

"""
    emit('Mix'+k,'MixJets Layers'+k,'Mixed normalized coefficients of '+k+'.',ss+end)

def build():
    derivative()
    for k in 'QCMN':prove(k,*row(k))


def at(f):return R.sub(f,**given)
def common(tag,data,i):
    return at(data[tag][i])
def split(f,g,k,l):
    a,b,c,d=R.diff(f,k),R.diff(f,l),R.diff(g,k),R.diff(g,l)
    D=red(a*d-b*c)
    p,q=R.sub(f,**{k:0,l:0}),R.sub(g,**{k:0,l:0})
    x,w=div(q*b-p*d,D),div(p*c-q*a,D)
    assert not red(R.sub(f,**{k:x,l:w})) and not red(R.sub(g,**{k:x,l:w}))
    return [(k,x,div(d,D),div(-b,D)),(l,w,div(-c,D),div(a,D))]
def atvar(n):
    return n if n in new else nm(n)
def cofactor(f):
    q,r=divmod(f,S*S-sq)
    assert not r,str(r)
    return q
def solve_gen(ds):
    st="""variable {z : Jet F} {d : Mix}

"""
    st+=beat(7,'successive pairs of complex coefficients with nonzero constant determinants')+"""theorem mixedTrial (z : Jet F) (SS : ℂ) (hs : SS^2 = -119795/3711)
    (e : z.c.e = -169/4) (p : z.c.higher 1 3 = z.c.e*z.c.j/4)
    (h2 : z.c.higher 2 2 = 5218041/14476) :
    ∃ d : Mix, d.S = SS ∧ d.Laws z := by
  have ec : (z.c.e:ℂ) = -169/4 := by rw [e]; norm_num
  have hc : (z.c.higher 2 2:ℂ) = 5218041/14476 := by rw [h2]; norm_num
  have pc : (z.c.higher 1 3:ℂ) = (-169/4)*(z.c.j:ℂ)/4 := by rw [p,e]; push_cast; ring
"""
    def expr(f):return show(f,atvar)
    for i,(k,l) in enumerate([('aa','tt'),('bb','uu'),('cc','vv')],1):
        f,g=[common(n,ds,i) for n in 'QC']
        (a,x,_,_),(b,y,_,_)=split(f,g,k,l)
        d={k:x,l:y}
        h1,h2=(expr(cofactor(R.sub(t,**d))) for t in (f,g))
        st+=f"""  obtain ⟨{k},{l},q{i},c{i}⟩ : ∃ {k} {l} : ℂ,
      {expr(f)} = 0 ∧
      {expr(g)} = 0 := by
    refine ⟨{expr(x)},{expr(y)},?_,?_⟩
    · linear_combination ({h1})*hs
    linear_combination ({h2})*hs
"""
    st+="""  let d : Mix := ⟨SS,aa,bb,cc,tt,uu,vv⟩
  refine ⟨d,rfl,hs,e,?_,?_⟩
"""
    for n,m in zip('QC','qc'):
        st+=f"""  · simp only [MixJet.shape{n},d,Cube.pure,Cube.mk.injEq,pc,ec,hc]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination ({expr(cofactor(common(n,ds,0)))})*hs
    · linear_combination {m}1
    · linear_combination {m}2
    linear_combination {m}3
"""
    emit('MixTrial','MixIndicial','Solve for each pair at fixed lower coefficients. No orientation is imposed on the spin.',st)

def remove2(ds):
    s="""variable {z : Jet F} {d : Mix}

namespace Mix

theorem splitReal {S : ℂ} (h : S^2 = -119795/3711) (x y : ℝ)
    (e : (x:ℂ) + (y:ℂ)*S = 0) : x = 0 ∧ y = 0 := by
  have a : x^2 + 119795/3711*y^2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination ((x:ℂ)-(y:ℂ)*S)*e+(y:ℂ)^2*h
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

structure Begin (d : Mix) (z : Jet F) : Prop where
"""
    data={}
    def eq(n,i):return R.sub(common(n,ds,i),**data)
    def lc(name,n,m,x,y,f,g,goal):
        cf=cofactor(goal-x*f-y*g)
        return f"linear_combination ({show(x)})*{n} + ({show(y)})*{m} + ({show(cf)})*{name}"
    def eqs(i):
        fld='abcd'[i]
        ns='QCMN' if i<3 else 'QCM'
        pr=''
        for n in ns:
            val='congrArg Cube.'+fld+' h.'+n if n in 'QC' else 'r.'+n.lower()+str(i)
            pr+=f'  have {n.lower()} := {val}\n'
        pr+='  simp only ['+','.join('MixJet.shape'+n for n in ns)+',Cube.pure,e,p,h22] at '+' '.join(ns.lower())+'\n'
        return pr
    def setup(i):
        return """  have e : (z.c.e:ℂ) = -169/4 := by rw [h.e]; norm_num
  have p : (z.c.higher 1 3:ℂ) = (-169/4)*(z.c.j:ℂ)/4 := by rw [pi,h.e]; push_cast; ring
  have h22 : (z.c.higher 2 2:ℂ) = 5218041/14476 := by rw [h2]; norm_num
"""+eqs(i)
    def solve2(n,m,i,k,l):
        code=''
        f,g=eq(n,i),eq(m,i)
        for u,x,y,w in split(f,g,k,l):
            code+=f"""  have h{u} : {nm(u)} = {show(x)} := by
    {lc('h.sq',n.lower(),m.lower(),y,w,f,g,R.g[u]-x)}
"""
            data[u]=x
        return code
    pr=setup(1)
    pr+=solve2('Q','C',1,'aa','tt')
    pr+='  simp only [haa,htt] at m n\n'
    pr+=solve2('M','N',1,'P','H04')
    data['aa']=red(R.sub(data['aa'],**data))
    data['tt']=red(R.sub(data['tt'],**data))
    for u in ['P','H04','aa','tt']:
        s+=f'  h{u} : {nm(u)} = {show(data[u])}\n'
    hyp="""(h : d.Laws z) (r : d.Residual z)
    (pi : z.c.higher 1 3 = z.c.e*z.c.j/4) (h2 : z.c.higher 2 2 = 5218041/14476)"""
    s+='\n'+beat(5,'first-order mixed equations and their two constant determinants')+f"""theorem beginMix {hyp} :
    d.Begin z := by
{pr}  simp only [hP,hH04] at haa htt
  exact ⟨hP,hH04,by linear_combination haa,by linear_combination htt⟩

"""
    pr=setup(2)+"""  have t := beginMix h r pi h2
  simp only [t.hP,t.hH04,t.haa,t.htt] at q c m n
"""
    pr+=solve2('Q','C',2,'bb','uu')
    pr+='  simp only [hbb,huu] at m n\n'
    m,n=eq('M',2),eq('N',2)
    fac=div(R.diff(n,'P1'),R.diff(m,'P1'))
    res=red(n-fac*m)
    print('two',res)
    ii=R.g['I']
    jj=R.g['j']
    x=R.sub(res,SS=0)
    y=R.diff(res,'SS')
    def rx(n):return '(z.c.'+con(n)+')'
    assert x==ii**2*(R.diff(R.diff(x,'I'),'I')/2) and y==jj*R.diff(y,'j') and x and y
    pr+=f"""  have eq : {show(res)} = 0 := by
    {lc('h.sq','m','n',-fac,one,m,n,res)}
  obtain ⟨i,j⟩ := splitReal h.sq ({show(x,rx)}) ({show(y,rx)}) (by push_cast; linear_combination eq)
  have hi : z.c.I = 0 := by
    have v := (mul_eq_zero.mp i).resolve_left (by norm_num)
    nlinarith
  have hj : z.c.j = 0 := (mul_eq_zero.mp j).resolve_left (by norm_num)
  obtain ⟨hP,hH,ha,ht⟩ := t
  simp [hi,hj] at hP hH ha ht hbb huu
  exact ⟨hi,hj,by simp [hP],by simp [hH],ha,ht,hbb,huu⟩
"""
    s+=f"""structure Clean (d : Mix) (z : Jet F) : Prop where
  i : z.c.I = 0
  j : z.c.j = 0
  p : (z.c.P:ℂ) = 0
  h : (z.c.higher 0 4:ℂ) = 0
  a : d.a = 0
  t : d.t = 0
  b : d.b = 0
  u : d.u = 0

{beat(8,'second-order equations after eliminating fourth-profile terms')}theorem secondMix {hyp} :
    d.Clean z := by
{pr}

"""
    for n in list(data)+['I','j']:data[n]=z
    pr=setup(3)+"""  have t := secondMix h r pi h2
  simp only [t.i,t.j,t.p,t.h,t.a,t.t,t.b,t.u,Complex.ofReal_zero,
    zero_mul,mul_zero,zero_add,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0)] at q c m
"""
    pr+=solve2('Q','C',3,'cc','vv')
    m=eq('M',3)
    f=red(m)
    print('last',f)
    assert R.diff(f,'SS')*S==f and f
    pr+=f"""  simp only [hcc,hvv] at m
  have v : {show(f)} = 0 := by
    linear_combination m - ({show(cofactor(m-f))})*h.sq
  have e := (mul_eq_zero.mp v).resolve_left (by norm_num)
  have k := h.sq
  rw [e] at k
  norm_num at k
"""
    s+=beat(6,'third-order M after solving the last pair of coefficients')+f"""theorem impossible {hyp} : False := by
{pr}
end Mix
"""
    emit('MixRemove','MixClose','Eliminate the first two mixed corrections, then use the nonzero cubic coefficient of M.',s)

def eliminate():
    ds={k:row(k)[0] for k in 'QCMN'}
    solve_gen(ds)
    remove2(ds)
