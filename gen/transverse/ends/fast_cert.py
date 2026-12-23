"""Fast pole. W=p-X, A=DW-W², B=K+4W². Keep free higher jets of X."""
from __main__ import r,g,Row,groups,dot,ssum,add,mat,emit,poly,src,num,dst,cast_expr,beat,val
from disk import Ring
import sympy as sy

a,X,Y,T,A,B=sy.symbols('a X Y T A B')
xl=['X','x','z','h','ib','d','a']
W=g['s']
t=Ring(r.names)
t.der['s']=W**2+g['p0']
t.jets('p',8)
t.jets('t',8)
for i in range(1,len(xl)):
    t.der[xl[i-1]]=g[xl[i]]
sub=dict(K=g['b']-4*W**2,p0=W+g['X'])
for j in range(1,7):sub['p'+str(j)]=t.D(sub['p'+str(j-1)])

def weight(n,e0):
    if n in ('b','s','r','X'):return {'b':a,'s':1,'r':-2,'X':0}[n]
    if n[0] in 'pt':return int(n[1:])+(a if n[0]=='p' else 0)
    if n in xl:return xl.index(n)-1
    return 0

def evalf(f):
    d={'b':B,'s':Y,'r':1,'X':X,'x':X**2,'p0':A,'t0':T}
    d.update({x:0 for x in xl[2:]})
    for j in range(1,7):
        d['t'+str(j)]=0
        d['p'+str(j)]=d['p'+str(j-1)]*Y*(a+j-1)
    ret=0
    for m,y in f.terms():
        v=sy.Integer(int(y))
        for n,b in zip(r.names,m):
            if b:v*=d.get(n,sy.Symbol('h_'+n))**b
        ret+=v
    return ret

def fastrow(name,level,mode):
    row=Row(name)
    for w,f in row.gs:
        assert all(f.degrees()[r.idx[n]]<=0 for n in xl[1:]+['s','b'])
    ordinary=[2,0,1,1,0]
    hi=[i for i,(w,f) in enumerate(row.gs) if dot(w,ordinary)>level]
    h=sum(row.gs[i][1] for i in hi)
    raw=t.sub(h,**sub)
    pieces={}
    for m,y in raw.terms():
        d=sy.expand(sum(i*weight(n,0) for n,i in zip(r.names,m) if i))
        pieces.setdefault(d,{}).update({m:y})
    pieces={d:r.ctx.from_dict(h) for d,h in pieces.items()}
    for d,f in pieces.items():
        assert all(sy.sympify(d-level-a).subs(a,j)<=0 for j in (0,2))
    answers=[]
    for base in (False,True):
        lead=0
        for d,f in pieces.items():
            if sy.expand(d-level-a).subs(a,0 if base else a)==0:
                lead+=evalf(f)
        if base:
            low=sum((val(f,ordinary) for w,f in row.gs if dot(w,ordinary)==level),sy.Integer(0))
            lead+=low.subs(sy.Symbol('P'),Y)
            lead=lead.subs(a,0)
        answers.append(lead)
    if mode:build(name,row,hi,pieces,level,answers)

def go(mode):
    for name,l in [('Q',2),('N',5)]:fastrow(name,l,mode)


def nm(n):
    if n in ('b','s'):return 'z.'+('defB' if n=='b' else 'rate')
    if n in xl[1:]:return '(z.D^['+str(xl.index(n)-1)+'] (z.D z.X))'
    if n[0]=='p':return '(z.D^['+n[1:]+'] z.defA)'
    return src(n)

def target(n,spin=False):
    if n in ('b','s'):return 'B' if n=='b' else 'Y'
    if spin:
        if n in xl[1:]:return '(nominal 1 (-3) Y X '+str(xl.index(n))+')'
        if n=='t0':return 'T'
        if n[0]=='t':return '(nominal 1 (a-1) Y Z '+str(int(n[1:])-1)+')'
        if n[0]=='p':return '(nominal 1 0 Y A '+n[1:]+')'
    if n in xl[1:]:return '(nominal 1 0 Y (X^2) '+str(xl.index(n)-1)+')'
    if n[0] in 'pt':return '(nominal 1 '+('a Y A' if n[0]=='p' else '0 Y T')+' '+n[1:]+')'
    return dst(n)

def fastjet():
    h="""theorem Flow.fastK (h : Flow z) : z.K = z.defB-4*z.rate^2 := by
  rw [Jet.defB];ring

"""
    for i in range(7):
        if i==0:pr='  simp only [Function.iterate_zero_apply,Jet.rate];ring'
        else:
            pr=f"""  rw [Function.iterate_succ_apply',h.fastp{i-1}]
  simp only [h.der.add,h.der.mul,h.der.ofNat,h.der.pow,Nat.reduceAdd,Nat.reduceSub,
    zero_add,add_zero,zero_mul,mul_zero,pow_one,Nat.cast_one,Nat.cast_ofNat,
    Function.iterate_succ_apply',Function.iterate_zero_apply,h.dRate]
  ring"""
        h+=beat(2,'the differentiated speed identity')+f"""theorem Flow.fastp{i} (h : Flow z) :
    z.D^[{i}] z.p = {poly(r,sub['p'+str(i)],nm)} := by
{pr}

"""
    emit('FastJets','DefectData','Express the ordinary p jets using W and its defect.',h)

def pr(m,c,d,spin=False):
    assert c.q==1
    ts=[]
    for n,e in zip(r.names,m):
        if not e:continue
        if spin and n in xl[1:]:v='(f.extra '+str(xl.index(n)-1)+')'
        elif spin and n=='X':v='f.strong'
        elif spin and n=='t0':v='f.spin'
        elif spin and n[0]=='t':v='(f.dt '+str(int(n[1:])-1)+')'
        elif n in xl[1:]:v='(f.jetsX '+str(xl.index(n)-1)+')'
        elif n=='s':v='f.rate'
        elif n=='b':v='f.second'
        elif n=='X':v='f.tilt'
        elif n=='r':v='f.ordinary.r'
        elif n[0] in 'pt':v='(f.jets'+('A' if n[0]=='p' else 'T')+' '+n[1:]+')'
        else:v='(s.const (z.c.'+target(n).split('z.c.')[1].split(')')[0]+'))'
        ts.append(v if e==1 else '('+v+'.pow '+str(e)+')')
    if c!=1 or not ts:ts.insert(0,num(int(c)))
    s=ts[0]
    for u in ts[1:]:s='('+s+'.mul '+u+')'
    return '('+s+'.change (b := '+str(d)+') (by push_cast;ring))'

def build(name,row,hi,pieces,l,answers,spin=False):
    if name=='Q':fastjet()
    t0='variable {J : F} {a : ℚ} {A B Z : E}\n\n'
    ftype='FastSpin z s J X Y T A B a Z' if spin else 'FastData z s J X Y T a A B'
    defs=[]
    for i,(d,h) in enumerate(pieces.items()):
        key='fastPart'+name+str(i)
        defs.append(key)
        t0+=beat(2,'group the top terms')+f"""def {key} (z : Jet F) : F :=
    {poly(r,h,nm)}

"""+beat(6,'add the terms of one nominal weight')+f"""theorem head_{key} (f : {ftype}) :
    s.Top ({key} z) ({d}) ({poly(r,h,lambda n:target(n,spin))}) := by
  exact {add([pr(m,c,d,spin) for m,c in h.terms()])}

"""
    high=ssum([row.n+str(i)+' z' for i in hi])
    low=ssum([row.n+str(i)+' z' for i in range(len(row.gs)) if i not in hi])
    op='ring'
    if spin and name=='M':
        op="have rel := h.unit\n    rw [h.toFlow.fastK] at rel\n    linear_combination 168*z.rate^4*rel"
    t0+=f"""def fastTop{name} (z : Jet F) : F :=
    {ssum([m+' z' for m in defs])}

def fastRest{name} (z : Jet F) : F :=
    {low}

set_option maxRecDepth 8192 in
{beat(18,'change variables in the high terms and reassemble the row')}theorem vanish_fast{name} (h : Correct z) :
    fastTop{name} z + fastRest{name} z = 0 := by
  have e : fastTop{name} z = {high} := by
    simp only [fastTop{name},{','.join(defs)},{','.join(row.n+str(i) for i in hi)}]
    conv_rhs => simp only [h.toFlow.fastK,{','.join('h.toFlow.fastp'+str(j) for j in range(7))}]
    {op}
  rw [e,← vanish_{row.n} h.{name}]
  unfold {row.n} fastRest{name}
  ring

"""
    for p,answer in enumerate(answers):
        if spin and name=='M' and not p:continue
        cut=str(l) if p else 'a+'+str(l)
        ops=[]
        for i,d in enumerate(pieces):
            dx=sy.expand(sy.sympify(d)-a-l).subs(a,0 if p else a)
            step='change' if not dx else 'raise'
            tactic='ring' if not dx else ('norm_num' if p else 'linarith only [pa,ua]')
            ops.append(f'((head_{defs[i]} f).{step} (b := {cut}) (by {tactic}))')
        ops2=[]
        for i,(w,h) in enumerate(row.gs):
            if i in hi:continue
            dx=dot(w,[2,-3 if spin else 0,1,1,0])-l
            step='change' if p and not dx else 'raise'
            tactic='norm_num' if p else 'linarith only [pa]'
            ops2.append(f'((top_{row.n}{i} f.{"profilePair" if spin else "ordinary"}).{step} (b := {cut}) (by {tactic}))')
        extra=''
        if spin and p:
            cb,rest=sy.div(sy.expand(answer),B+4*A,B)
            answer=rest
            extra=f' + ({cast_expr(cb)})*v/2'
        cof,res=sy.div(sy.expand(answer),4*Y**2+1,Y)
        title='Base' if p else 'Open'
        cond='' if p else ' (pa : 0 < a) (ua : a < 2)'
        t0+=f"""set_option maxRecDepth 8192 in
{beat(18,'compare the weights before using the leading speed square')}theorem fast{title}{name} (h : Correct z)
    (f : {ftype.replace(' a ',' 0 ') if p else ftype}){cond} :
    {cast_expr(sy.factor(res))} = 0 := by
  have e := ({add(ops)}.add {add(ops2)}).vanishes (vanish_fast{name} h)
  simp only [zero_add,add_zero,nominal,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,Rat.cast_natCast,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,mul_zero] at e
{("  have v := f.toFastPoint.relation f.first f.second"+chr(10)+"  rw [Rat.cast_zero] at v"+chr(10)) if extra else ""}  linear_combination e - ({cast_expr(cof)})*f.sq{extra}

"""
    emit('Fast'+name,'FastJets Layers'+name+(' FastSpin' if spin else ''),'Fast defect equations for the two highest losses.',t0)


def spin_c():
    c,Z=sy.symbols('c Z')
    for name in "CM":
        row=Row(name)
        ordinary=[2,-3,1,1,0]
        hi=[i for i,(w,f) in enumerate(row.gs) if dot(w,ordinary)>2]
        raw=t.sub(sum(row.gs[i][1] for i in hi),**sub)
        if name=="M":
            raw+=168*W**4*(g['r']*g['b']-1-4*g['r']*W**2)
        d={'b':B,'s':Y,'r':1,'X':X,'p0':A,'t0':T,'t1':Z}
        d.update({x:0 for x in xl[1:]})
        for j in range(1,7):
            d['p'+str(j)]=0
            d['t'+str(j+1)]=d['t'+str(j)]*Y*(c+j-1)
        pieces={}
        def wt(n):
            if n in xl:return xl.index(n)-3
            if n[0]=='t' and n!='t0':return c+int(n[1:])-1
            return sy.sympify(weight(n,0)).subs(a,0)
        for m,h in raw.terms():
            v=sy.expand(sum(e*wt(n) for e,n in zip(m,r.names) if e))
            pieces.setdefault(v,{}).update({m:h})
        answers=[]
        for b0 in [c,-1]:
            ans=0
            for v,terms in pieces.items():
                diff=(v-c-3).subs(c,b0)
                if b0==c:assert diff.subs(c,-1)<=0 and diff.subs(c,1)<=0
                if diff!=0:continue
                for m,f in terms.items():
                    z=sy.Rational(str(f))
                    for n,k in zip(r.names,m):
                        if k:z*=d.get(n,sy.Symbol('h_'+n))**k
                    ans+=z
            if b0==-1:
                low=sum((val(f,ordinary) for w,f in row.gs if dot(w,ordinary)==2),sy.Integer(0))
                ans+=low.subs(sy.Symbol('P'),Y)
            ans=sy.expand(ans).subs(c,b0)
            answers.append(ans.subs(c,a-1))
        gg={v.subs(c,a-1):r.ctx.from_dict(terms) for v,terms in pieces.items()}
        build(name,row,hi,gg,2,answers,True)
