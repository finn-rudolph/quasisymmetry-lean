"""The 8/7 tie via deviations of the logarithmic rates. Run via rows.py ties."""
from __main__ import Row,r,g,dot,sy,ssum,add,poly,con,emit,src,num,cast_expr,beat
from disk import Ring
from math import lcm

X,Y,T,A,B,Z,c,H=sy.symbols('X Y T A B Z c h_H40')
P=g['s']
S=g['b']
D=Ring(r.names)
D.jets('p',7);D.jets('t',7)
D.der['s']=-2*P**2/7+g['p0']
D.der['b']=8*P*S/7+g['t0']
sub={'p0':P,'t0':S}
for i in range(1,4):
    for u in 'pt':sub[u+str(i)]=D.D(sub[u+str(i-1)])
def weight(n):
    if n=='r':return -14
    if n=='K':return 14
    if n=='X':return -4
    if n=='s':return -2
    if n=='b':return 8
    if n[0] in 'pt':return (-4 if n[0]=='p' else 6)-2*int(n[1:])+7*c
    return 0

def evalf(f,shifted=True):
    d={'K':1,'r':1,'X':X,'s':Y,'b':T,'p0':A if shifted else Y,'t0':B if shifted else T}
    for n in 'pt':
        w=sy.Rational(weight(n+'0').subs(c,0),7)+c if shifted else sy.Rational(weight('s' if n=='p' else 'b'),7)
        for i in range(1,6):d[n+str(i)]=d[n+str(i-1)]*(w-sy.Rational(2*(i-1),7))*Y
    val=0
    for m,k in f.terms():
        t=sy.Rational(str(k))
        for n,i in zip(r.names,m):
            if i:t*=d.get(n,sy.Symbol('h_'+n))**i
        val+=t
    return sy.expand(val)

def norms():
    result={}
    for k,w in zip('QMN',(12,14,26)):
        row=Row(k)
        masks=[dot(x,[14,-4,-2,-2,8]) for x,f in row.gs]
        assert max(masks)==w and w-1 not in masks
        hi=[i for i,x in enumerate(masks) if x==w]
        h=sum(row.gs[i][1] for i in hi)
        raw=D.sub(h,**sub)
        groups={}
        for m,v in raw.terms():
            a=sy.expand(sum(i*weight(n) for n,i in zip(r.names,m) if i))
            groups.setdefault(a,{})[m]=v
        groups={i:r.ctx.from_dict(d) for i,d in groups.items()}
        head=groups.pop(w,None)
        if k=='M':print('M top',head,evalf(head),flush=True)
        else:assert head is None
        q=evalf(groups[w+7*c])
        a=evalf(sum(row.gs[i][1] for i,x in enumerate(masks) if x==w-2),False)
        print(k,'groups',list(groups),'linear',sy.factor(q),'const',sy.factor(a),flush=True)
        result[k]=row,hi,w,head,groups,q,a
    return result


def nm(n):
    if n=='s':return 'z.p'
    if n=='b':return 'z.T'
    if n[0] in 'pt':return '(z.D^['+n[1:]+'] z.tie'+('A' if n[0]=='p' else 'B')+')'
    return src(n)
def to(n):
    if n=='s':return 'Y'
    if n=='b':return 'T'
    if n=='r':return '(1:E)'
    if n[0] in 'pt':return '(nominal (-2/7) ('+('-4/7+c) Y A ' if n[0]=='p' else '6/7+c) Y B ')+n[1:]+')'
    raise ValueError(n)
def jets():
    s="""theorem Flow.tieDp (h : Flow z) :
    z.D z.p = z.tieA-2*z.p^2/7 := by rw [Jet.tieA];ring

theorem Flow.tieDt (h : Flow z) :
    z.D z.T = z.tieB+8*z.p*z.T/7 := by rw [Jet.tieB];ring

"""
    for name,inst,order in [('p','z.p',2),('t','z.T',3)]:
        for i in range(1,order+1):
            simp=f"""  simp only [h.der.add,h.der.mul,h.der.neg,h.der.ofNat,h.der.div_ofNat,h.der.pow,
    Nat.reduceAdd,Nat.reduceSub,zero_add,add_zero,zero_mul,mul_zero,pow_one,
    Nat.cast_one,Nat.cast_ofNat,Function.iterate_succ_apply',Function.iterate_zero_apply,
    h.tieDp,h.tieDt]"""
            s+=beat(2,'expand the derivative of the defect identity')+f"""theorem Flow.tie{name}{i} (h : Flow z) :
    z.D^[{i}] {inst} = {poly(r,sub[name+str(i)],nm)} := by
  rw [Function.iterate_succ_apply'{',h.tie'+name+str(i-1) if i>1 else ',Function.iterate_zero_apply'}]
{simp}
  ring

"""
    emit('TieJets','TieRates','Ordinary jets in terms of the two derivative errors.',s)

def term(m,k,goal):
    k=int(k)
    a=[]
    for n,i in zip(r.names,m):
        if not i:continue
        if n=='s':v='f.p'
        elif n=='b':v='f.spin'
        elif n=='r':v='f.pair.r'
        elif n[0] in 'pt':v='(f.'+('ja' if n[0]=='p' else 'jb')+' '+n[1:]+')'
        else:raise ValueError(n)
        a.append(v if i==1 else '('+v+'.pow '+str(i)+')')
    if k!=1 or not a:a.insert(0,num(k))
    x=a[0]
    for v in a[1:]:x='('+x+'.mul '+v+')'
    return '('+x+'.change (b := '+goal+') (by push_cast;ring))'

def build():
    jets()
    for k,(row,hi,w,head,groups,q0,a0) in norms().items():
        den=lcm(*[int(t.q) for g in groups.values() for _,t in g.terms()])
        if k=='M':den=lcm(den,49)
        print('scale',k,den)
        s='variable {A B : E} {J : F}\n\n'
        defs=[]
        for i,(a,g) in enumerate(groups.items()):
            goal=str(sy.simplify(a/7))
            f=den*g
            key='tie'+k+str(i)
            defs.append(key)
            s+=f"""def {key} (z : Jet F) : F :=
    {poly(r,f,nm)}

{beat(3,'a homogeneous component of the derivative errors')}theorem head_{key} (f : TieStep z s J X Y T c A B) :
    s.Top ({key} z) ({goal}) ({poly(r,f,to)}) := by
  exact {add([term(m,v,goal) for m,v in f.terms()])}

"""
        high=ssum([row.n+str(i)+' z' for i in hi])
        low=ssum([row.n+str(i)+' z' for i in range(len(row.gs)) if i not in hi])
        expr=ssum([m+' z' for m in defs])+' + '+str(den)+'*tieRest'+k+' z'
        ext=' + '+str(den//49)+'*z.tieC' if head else ''
        s+=f"""def tieRest{k} (z : Jet F) : F :=
    {low}

set_option maxRecDepth 8192 in
{beat(12,'substitute only the highest groups of the corrected row')}theorem tie_eq{k} (h : Correct z) :
    {expr}{ext} = 0 := by
  have e : {ssum([m+' z' for m in defs])}{ext} = {den}*{high} := by
    simp only [{','.join(defs+['Jet.tieC']+[row.n+str(i) for i in hi])}]
    simp only [h.toFlow.tiep1,h.toFlow.tiep2,h.toFlow.tiet1,h.toFlow.tiet2,
      h.toFlow.tiet3,Function.iterate_zero_apply]
    ring
  unfold tieRest{k}
  have hz := vanish_{row.n} h.{k}
  unfold {row.n} at hz
  linear_combination e + {den}*hz

"""
        for base in [False,True]:
            if not base and k=='M':continue
            ty=('(-2/7)' if base else 'c')
            cut=str(sy.Rational(w-2,7) if base else sy.Rational(w,7)+c)
            pr=[]
            for i,a in enumerate(groups):
                action='change' if a==7*c+w else 'raise'
                tactic='norm_num' if base else ('ring' if action=='change' else 'linarith only [u]')
                pr.append(f'((head_{defs[i]} f).{action} (b := {cut}) (by {tactic}))')
            pr2=[]
            for i,(x,h) in enumerate(row.gs):
                if i in hi:continue
                act='change' if base and dot(x,[14,-4,-2,-2,8])==w-2 else 'raise'
                tactic='norm_num' if base else 'linarith only [l]'
                pr2.append(f'((top_{row.n}{i} f.pair).{act} (b := {cut}) (by {tactic}))')
            calc=add(pr)+'.add ((s.num '+str(den)+').times '+add(pr2)+')'
            extra='' if base else ' (l : -2/7 < c) (u : c < 0)'
            coeff=cast_expr(sy.factor(q0.subs(c,-sy.Rational(2,7)) if base else q0))
            if base:coeff+=' + ('+cast_expr(sy.factor(a0))+')'
            title='tie'+('Last' if base else 'First')+k
            if k=='M':
                value='s.Top z.tieC (12/7) (-49*('+coeff+'))'
                first='have e := ('+calc+')'
                # denominator is 49 times a natural number.
                if den!=49:raise ValueError(den)
                proof="""  have v := tie_eqM h
  rw [one_mul,← neg_eq_iff_add_eq_zero] at v
  rw [← v]
  exact e.neg.trans (by ring)"""
            else:
                value=coeff+' = 0'
                first='have e := ('+calc+').vanishes (tie_eq'+k+' h)'
                proof='  linear_combination e/'+str(den)
            s+=f"""set_option maxRecDepth 16384 in
{beat(18,'collect the two leading orders at the exceptional tie')}theorem {title} (h : Correct z)
    (f : TieStep z s J X Y T {ty} A B){extra} :
    {value} := by
  {first}
  simp only [zero_add,add_zero,nominal,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_div,
    Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,Rat.cast_natCast,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,mul_zero] at e
{proof}

"""
        emit('Tie'+k,'TieJets Layers'+k,'First correction at spin power 8/7 for '+k+'.',s)
