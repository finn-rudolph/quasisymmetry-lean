"""Exact elimination after the matched corner substitution."""
import sympy as s
from __main__ import Row,leading,Y,X,ssum,cast_expr,emit,beat
from reduce import evaluate
u,W,e,h,v=s.symbols('u W h_e h_H22 h_H32')
def raw():
    r,rs,vs,cs=evaluate()
    return r,{k:r.sub(vs[k],H40=0,H50=0) for k in ['R40','R42']}

def projection(r,f,b,a,m):
    # Keep Y/X free under the name u.
    wt=dict(K=2,r=-2,X=b)
    cs=dict(K=1,r=1,X=1)
    for tag,y,c in [('p',1+u,b),('t',(b*u-1)/2,2+2*b)]:
        w=1 if tag=='p' else 2
        for i in range(7):
            wt[tag+str(i)]=c+i*b
            cs[tag+str(i)]=y*X**(i+w)
            y*=u*(c+i*b)
    cs['X']=X
    terms=[]
    for n,t in f.terms():
        d=sum(wt.get(name,0)*int(i) for name,i in zip(r.names,n) if i)
        assert d<=a
        if d==a:
            a0=s.Rational(str(t))
            for name,i in zip(r.names,n):
                if i:a0*=cs.get(name,s.Symbol('h_'+name))**int(i)
            terms.append(a0)
    p=s.expand(sum(terms)/X**m).subs(X**4,W)
    assert X not in p.free_symbols
    return p
def get(b):
    d={}
    for name,m,a in zip('QCMN',[2,0,2,3],[2+2*b,2,2+2*b,4+3*b]):
        row=Row(name)
        f=leading(row,[2,b,b,b,2+2*b],(X,X*u,X*(1+u),X**2*(b*u-1)/2),a)
        d[name]=s.expand(f/X**m).subs(X**4,W)
    r,o=raw()
    for k,m,a in zip(o,[2,0],[2+2*b,2]):
        d[k]=projection(r,o[k],b,a,m)
    return d
def clear(f,x,a,b,n=None):
    p=s.Poly(f,x)
    d=n if n is not None else p.degree()
    return sum(y*a**i*b**(d-i) for (i,),y in p.terms()).expand()
def fmt(x):
    return str(x).replace('**','^').replace('h_e','e').replace('h_H22','h').replace('h_H32','v')
def cz(x):return '('+fmt(x)+')'
def rp(x):return s.Poly(x,u,domain=s.QQ)
def bezout(f,g):
    a,b,c=s.gcdex(rp(f),rp(g))
    a,b,c=[i.as_expr() for i in (a,b,c)]
    assert not s.expand(a*f+b*g-c)
    return a,b,c
def bez3(f,g,r):
    a,b,c=bezout(f,g)
    i,j,d=bezout(c,r)
    return (a*i).expand(),(b*i).expand(),j,d
def scalar(f):
    p=s.Poly(f,W,u,domain=s.QQ)
    t,q=p.primitive()
    return q.as_expr(),t
def quo(x,y):
    v=s.cancel(x/y)
    assert v.as_numer_denom()[1].is_number
    return v.expand()
def clearId(f,p,k,x,g,a,b):
    w=s.degree(f,x)
    left=cz(b)+'^'+str(w)
    c=quo(b**w*f-k*p,g)
    return left,cz(c)
def avoid(g,f):
    a,b,c=s.gcdex(s.Poly(g,e,domain=s.QQ),s.Poly(f,e,domain=s.QQ))
    assert c.as_expr()==1
    return a.as_expr(),b.as_expr()

def basic():
    d=get(-s.S.Half)
    q,c,m,n,r,t=d.values()
    a,b=-q.subs(e,0),q.diff(e)
    he=-c.subs(h,0)/c.diff(h)
    rt=-r.diff(v)/t.diff(v)
    rr=(r+rt*t).expand()
    fs=[f.subs(h,he).expand() for f in [m,n,rr]]
    ns='mnr'
    ps=[scalar(clear(f,e,a,b)) for f in fs]
    M,N,H=[v for v,g in ps]
    print('len',[(len(str(i)),j) for i,j in ps])
    L=(N*M.coeff(W,2)-M*N.coeff(W,2)).expand()
    L0=quo(L,-8*(u+2)**3*(u+3))
    A,B=-L0.coeff(W,0),L0.coeff(W,1)
    terms=[clear(f,W,A,B) for f,g in ps]
    P,T,R0=terms
    print([s.factor(s.gcd(P,x)) for x in [T,R0]])
    # First cancel the known factors from all three univariate equations.
    uni=[]
    for x in terms:
        f=s.Poly(x,u)
        powers=[]
        for i in [2,3]:
            k=0
            while not f.eval(-i):
                f=f.exquo(rp(u+i))
                k+=1
            powers.append(k)
        print('split',powers,f.degree(),flush=True)
        uni.append((f.primitive()[1].as_expr(),f.primitive()[0],*powers))
    A1,B1,C1,unit=bez3(*(i[0] for i in uni))
    print('bezout',unit,[s.degree(i,u) for i in (A1,B1,C1)],flush=True)
    assert unit==1
    txt='variable {u W e h v : E}\n\n'
    def args(f,n):
        return '\n'.join('    ('+tag+' : '+fmt(x)+' = 0)' for tag,x in zip(n,f))
    txt+=beat(5,'a univariate Bezout identity with rational coefficients')+f"""theorem cornerUnit
{args([f[0] for f in uni],ns)} : False := by
  apply one_ne_zero (α := E)
  linear_combination {cz(A1)}*m+{cz(B1)}*n+{cz(C1)}*r

"""
    txt+=beat(10,'remove W from two quadratics and a cubic')+f"""theorem cornerProjected
    (k : u+2 ≠ 0) (l : u+3 ≠ 0)
{args([M,N,H],ns)} : False := by
  have eq : {fmt(L0)} = 0 := by
    apply mul_left_cancel₀ (show (-8:E)*(u+2)^3*(u+3) ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ k)) l)
    linear_combination {cz(M.coeff(W,2))}*n-{cz(N.coeff(W,2))}*m
  have w : {cz(B)}*W = {fmt(A)} := by linear_combination eq
"""
    for y,(f,_),(a0,k0,i,j) in zip(ns,ps,uni):
        p=s.degree(f,W)
        coeff=[cz(f.coeff(W,z)) for z in range(p+1)]
        # A small polynomial multiplier using B*W-A, kept factored.
        cf='+'.join(coeff[z]+'*bb^'+str(p-z)+'*('+'+'.join('aa^'+str(i)+'*(bb*W)^'+str(z-i-1) for i in range(z))+')' for z in range(1,p+1))
        txt+=f"""  have {y}0 : {fmt(a0)} = 0 := by
    apply mul_left_cancel₀ (show {cz(k0)}*(u+2)^{i}*(u+3)^{j} ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ k)) (pow_ne_zero _ l))
    let aa := {fmt(A)}
    let bb := {fmt(B)}
    linear_combination bb^{p}*{y} - ({cf})*w
"""
    txt+='  exact cornerUnit m0 n0 r0\n\n'
    # At u=-3 the Q equation solves W, then M and N suffice.
    f,g,r0=[x.subs(u,-3) for x in fs]
    q0=q.subs(u,-3)
    v0=s.solve(q0,W)[0]
    a0,b0=avoid(f.subs(W,v0),g.subs(W,v0))
    print('special',q0,v0,a0,b0)
    txt+=beat(6,'the lost pivot u+3 and projection away from it')+f"""theorem cornerLast (k : u+2 ≠ 0)
{args([q]+fs,'q'+ns)} : False := by
  by_cases l : u+3 = 0
  · rw [show u = -3 by linear_combination l] at q m n
    rw [show W = {fmt(v0)} by linear_combination {cz(1/q0.diff(W))}*q] at m n
    apply one_ne_zero (α := E)
    linear_combination {cz(a0)}*m+{cz(b0)}*n
  apply cornerProjected (W := W) k l
"""
    for name,f,(p,k) in zip(ns,fs,ps):
        c0,c1=clearId(f,p,k,e,q,a,b)
        txt+=f"""  · linear_combination ({c0}*{name} - {c1}*q)/{cz(k)}
"""
    txt+='\n'+beat(4,'remove the two linear profile pivots')+f"""theorem cornerAlgebra (k : u+2 ≠ 0)
{args(d.values(),'qcmnrt')} : False := by
  apply cornerLast (e := e) (W := W) k q
"""
    for name,y,i in zip(ns,[m,n,rr],fs):
        txt+=f"""  · linear_combination {name}{' + '+cz(rt)+'*t' if name=='r' else ''} - {cz(quo(y-i,c))}*c
"""
    emit('CornerAlg','Rows','Eliminate the corner equations using only explicit polynomial combinations.',txt+'\n')

def special():
    d=get(s.Rational(-2,3))
    q,c,m,n,r,t=d.values()
    print('third raw',q,m,r,t)
    f=m.subs(h,e/4).expand()
    o=r.subs(v,0).subs(h,e/4).expand()
    a,b=-q.subs(e,0),q.diff(e)
    M,R=[clear(x,e,a,b) for x in [f,o]]
    cf,cg,z=bezout(M,R)
    print('third unit',z)
    return d


def third_alg():
    d=get(s.Rational(-2,3))
    q,c,m,n,r,t=d.values()
    f=m.subs(h,e/4).expand()
    o=r.subs(v,0).subs(h,e/4).expand()
    a,b=-q.subs(e,0),q.diff(e)
    M,R=[clear(x,e,a,b) for x in [f,o]]
    cf,cg,z=bezout(M,R)
    assert z==1
    body=beat(2,'eliminate e without division by its pivot')+f"""theorem thirdAlgebra (u e h v : E) (eq : h = e/4)
    (q : {fmt(q)} = 0)
    (m : {fmt(m)} = 0)
    (r : {fmt(r)} = 0)
    (t : {fmt(t)} = 0) : False := by
  subst h
  rw [show v = 0 by linear_combination t/6] at r
  have x : {fmt(M)} = 0 := by
    linear_combination {cz(b)}^2*m-{cz(quo(b**2*f-M,q))}*q
  have y : {fmt(R)} = 0 := by
    linear_combination {cz(b)}^3*r-{cz(quo(b**3*o-R,q))}*q
  apply one_ne_zero (α := E)
  linear_combination {cz(cf)}*x + {cz(cg)}*y

"""
    emit('ThirdAlg','Rows','Elimination at b = -2/3 without N.',body)


def edges():
    from __main__ import Row,r,rows,case,dropped
    from matched import r as other,ps,ds
    # Compare the adjusted leading form with both direct projections.
    examples=[('Third',s.Rational(-2,3)),('Corner',-s.S.Half)]
    direct={b:get(b) for tag,b in examples}
    for k,m in zip(['Q','C','M','N','R40','R42'],[2,0,2,3,2,0]):
        raw=k.startswith('R')
        body=''
        if raw:
            p=ps[k][ds[k]]
            rows[k]=p.compose(*(r.g.get(n,r.zero) for n in other.names))
        rw=Row(k)
        if raw:
            deps='SliceR42'
            body+=rw.pieces().replace('z.T','z.adjust')
            j=ds[k]
            pc='Survey.piece'+k+'_'+str(j)
            body+=f"""set_option maxRecDepth 16384 in
{beat(22,'regroup the retained polynomial by jet weights')}theorem rejoin_{k} (z : Jet F) :
    {rw.terms} = {rw.den}*{pc} z := by
  simp only [{pc},{','.join(rw.n+str(i) for i in range(len(rw.gs)))},Function.iterate_succ_apply',Function.iterate_zero_apply]
  ring

"""
        else:deps='Layers'+k
        for name,b in examples:
            if name=='Third' and k in ['C','N']:continue
            top=2 if k in ['C','R42'] else 4+3*b if k=='N' else 2+2*b
            d=direct[b][k]
            value=cast_expr(d.subs({u:Y,W:X**4}))
            wt=[2,b,b,b,2+2*b]
            amp=(X,X*Y,X*(1+Y),X**2*(b*Y-1)/2)
            kw={}
            if k in ('M','N'):
                kw=dict(extra='(h4 : z.c.higher 4 0 = 0) (h5 : z.c.higher 5 0 = 0)',
                   drop=dropped(rw,top,{'H40':0,'H50':0},'h4,h5,map_zero'))
            if raw:
                kw=dict(extra='{J : F} {B : E} (w : Survey z s J B)')
            t=case(rw,name,wt,top,[],amp,**kw)
            i=t.index(' :\n    ',t.index('(d : PairTop'))
            j0=t.index(' := by\n',i)
            t=t[:i]+' :\n    '+('X^'+str(m)+'*' if m else '')+'('+value+') = 0'+t[j0:]
            if raw:
                t=t.replace('z.T','z.adjust').replace('  have h := ','  have g := ',1)
                t=t.replace('.vanishes (vanish_'+rw.n+' hz)',f'''
  rw [rejoin_{k}] at g
  have u : Weight z s J 0 ({rw.den}:F) := by simpa only [map_ofNat] using w.wC {rw.den}
  have h := (w.main{k}.left u).take (by rw [hz,mul_zero]) g (by norm_num)''')
                t=t.replace('  linear_combination h\n','  linear_combination h/'+str(rw.den)+'\n')
            body+=t
        emit('Meeting'+k,deps,'Normalized equations at the remaining matched powers.',body)
