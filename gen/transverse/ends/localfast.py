"""Better speed defect at a fast pole. The two new variables are
B=K+4W² and F=DW+K/4, where W=p-X. Thus DB=8WF. Reduce rW²
by (rB-1)/4. Q bounds F by weight -2 before the projections.
The table in calc() combines the projected equations and derivatives.
First and Other remove the highest f and t jets. On the first branch
apply D-3W then D-8W, on the other D-3W, with extra Q and C terms.
Finish cancels the cubic B term with 20 B W⁴ M. The two independent
rules -3YX=2T and 4Y²=-1 and the leading Q reduce its residue.
"""
from __main__ import r,Row,emit,beat,poly,add,ssum,src,num
from reduce import md,dd
from gen import con
from disk import Ring
from flint import fmpq as Q
q=Ring(['W']+r.names+['A','B']+[f'f{i}' for i in range(10)])
K,X,R,B,W,F=q.get('K X r B W f0')
T=q.g['t0']
for i in range(9):q.der['t'+str(i)]=q.g['t'+str(i+1)]
for i in range(9):q.der['f'+str(i)]=q.g['f'+str(i+1)]
q.der.update(X=X**2+2*R*T-R**2,B=8*W*F,W=W*W+F-B/4,r=-2*R*W,K=2*K*W)
sub=dict(p0=W+X,K=B-4*W**2,H40=q.zero,H50=q.zero,H22=(9*q.g['e']-14)/8)
for i in range(1,7):sub['p'+str(i)]=q.D(sub['p'+str(i-1)])
unit=R*W**2-R*B/4+Q(1,4)
def red(f):
    # Remove W² r, respecting its weight. Cannot use the default order with B before W.
    return divmod(f,unit)[1]

def wt(n):
    if n in ('K','W','X','r'):return {'W':1,'K':2,'X':-3,'r':-2}[n]
    if n.startswith('t') and n[1:].isdigit() and n!='t0':return int(n[1:])-2
    if n.startswith('f') and n[1:].isdigit():return int(n[1:])-2
    return 0
def parts(f):
    groups={}
    for m,c in f.terms():
        d=sum(wt(n)*int(i) for n,i in zip(q.names,m) if i)
        groups.setdefault(d,{})[m]=c
    return {k:q.ctx.from_dict(y) for k,y in sorted(groups.items(),reverse=True)}
def project(k):
    row=Row(k)
    h=sum((f for w,f in row.gs),r.zero)
    z=h.compose(*[sub.get(n,q.g[n]) for n in r.names])
    return red(z)
def trunc(f,h):
    return sum([v for i,v in parts(red(f)).items() if i>=h],q.zero)
pre="""variable {J : F} {A B Z U : E}

namespace FastSpin

variable (f : FastSpin z s J X Y T A B 0 Z)
"""
post="end FastSpin\n"
h4="(h4 : z.c.higher 4 0 = 0) (h2 : z.c.higher 2 2 = (9*z.c.e-14)/8)"
def name(n):
    if n=='W':return 'z.rate'
    if n=='B':return 'z.defB'
    if n.startswith('f') and n[1:].isdigit():return '(z.D^['+n[1:]+'] z.force)'
    return src(n)
def expr(p,fn=name):
    return poly(q,p,fn,'F') if p else '0'
dsimp=','.join([n if n!='h.dr' else 'h.forceR' for n in dd]+['h.forceRule','h.forceB',"Function.iterate_succ_apply'",'Function.iterate_zero_apply'])
def newjets():
    out=''
    for i in range(6):
        if i==0:body='  simp only [Function.iterate_zero_apply,Jet.rate];ring'
        else:body=f"""  rw [Function.iterate_succ_apply',h.defectP{i-1}]
  simp only [{dsimp}]
  ring"""
        out+=beat(5,'differentiate the speed after the second change of variables')+f"""theorem Flow.defectP{i} (h : Flow z) :
    z.D^[{i}] z.p = {expr(sub['p'+str(i)])} := by
{body}

"""
    emit('ForceJets','Force','Derivatives of p in the second speed defect.',out)

def wvar(n,pre=False):
    if n in ('r','X','W','B'):return 'f.w'+n
    if n=='t0':return 'f.wt'
    if n[0]=='t' and n[1:].isdigit():return '(f.wdt.raiseN f.data '+str(int(n[1:])-1)+')'
    if n[0]=='f' and n[1:].isdigit():return '('+('f.w0' if pre else 'v')+'.raiseN f.data '+n[1:]+')'
    return None

def weight(m,c,pre=False):
    a=[]
    # wC takes the real coefficient before mapping it into F. These
    # expressions also occur inside the long sums of weight proofs.
    real=f'({c} : ℝ)'
    for n,e in zip(q.names,m):
        if not e:continue
        v=wvar(n,pre)
        if v:a.append(v if e==1 else '('+v+'.pow '+str(e)+')')
        else:real+=f' * (z.c.{con(n)})^({e} : ℕ)'
    p='(f.wC ('+real+'))'
    for v in a:p='('+p+'.mul '+v+')'
    return p
def bounds(p,i,pre=False):
    return add(['('+weight(m,c,pre)+'.lift ('+str(2*i)+') (by decide))' for m,c in p.terms()])
def define(n,p):
    opt=beat(25,'elaborate the polynomial with mapped real coefficients') if len(p)>64 else ''
    return opt+f'def {n} (z : Jet F) : F :=\n    '+expr(p)+'\n\n'
def bounded(n,p,i,early=False,declare=True):
    assert p
    prec='' if early else ' (v : Weight z s J (-4) z.force)'
    return (define(n,p) if declare else '')+beat(max(3,len(p)//7),'bound the discarded monomials after distributing real scalars')+f"""theorem w{n}{prec} :
    Weight z s J ({2*i}) ({n} z) := by
  have t := {bounds(p,i,early)}
  apply t.eq
  simp only [{n},{','.join(md)},pow_one,pow_zero,Function.iterate_succ_apply',Function.iterate_zero_apply]
  all_goals ring

"""
def initial(k,level):
    row=Row(k)
    # Substitute before any truncation. One cofactor suffices for the
    # whole row, since the four substitutions use the same unit relation.
    raw=sum(f for _,f in row.gs).compose(*[sub.get(n,q.g[n]) for n in r.names])
    coef,z=divmod(raw,unit)
    assert z==project(k)
    key='normal'+k
    names=['strip'+k,'forceLow'+k]
    hi=trunc(z,level)
    out=define(names[0],hi)+define(names[1],z-hi)
    layers=','.join(row.n+str(i) for i in range(len(row.gs)))
    jet=','.join(['h.toFlow.fastK']+['h.toFlow.defectP'+str(i) for i in range(6)])
    op='linear_combination ('+expr(coef)+')*h.toFlow.forceUnit' if coef else 'ring'
    out+=f'''def {key} (z : Jet F) : F := {names[0]} z + {names[1]} z

{beat(350,'collect the complete transformed row modulo the unit relation')}theorem vanish_{key} (h : Correct z) {h4} :
    {key} z = 0 := by
  rw [← vanish_layer{k} h.{k}]
  symm
  simp only [{key},{','.join(names)},{row.n},{layers},h4,h2,{','.join(md)},{jet}]
  {op}

'''
    emit('ForceRaw'+k,'ForceJets Layers'+k,'Substitute the second defect into '+k+'.',out)
    return z,[key]+names

def drop(k,z,names,level):
    old='normal'+k
    key='strip'+k
    hi=trunc(z,level)
    out=pre+'include f\n\n'+bounded('forceLow'+k,z-hi,level-1,declare=False)
    out+='set_option maxRecDepth 16384 in\n'+beat(20,'separate the orders through the second loss')+f"""theorem w{key} (h : Correct z) {h4} (v : Weight z s J (-4) z.force) :
    Weight z s J ({2*(level-1)}) ({key} z) := by
  have t := f.wforceLow{k} v
  have e := vanish_{old} h h4 h2
  unfold {old} at e
  apply ((f.wC (-1)).mul t).lift ({2*(level-1)}) (by decide) |>.eq
  rw [map_neg,map_one]
  linear_combination -e

"""
    emit('ForceCut'+k,'ForceRaw'+k,'Retain the top three orders in '+k+'.',out+post)
    return hi


def forceQ(z,names):
    g=-8*W**2*F+8*W*q.g['f1']
    out=pre+'include f\n\n'+bounded('forceRest',z-g,0,True)
    out+=f"""theorem forceBound (h : Correct z) {h4} :
    Weight z s J (-4) z.force := by
  have g : Weight z s J 0 (8*(z.rate*(z.D z.force))-8*(z.rate^2*z.force)) := by
    apply (((f.wC (-1)).mul f.wforceRest).lift 0 (by decide)).eq
    have t := vanish_normalQ h h4 h2
    simp only [{','.join(names)},Function.iterate_zero_apply,Function.iterate_succ_apply'] at t
    simp only [forceRest,map_neg,map_one,Function.iterate_zero_apply,Function.iterate_succ_apply']
    linear_combination -t
  rcases f.smallForce.strict_or (-2) with ⟨U,u⟩|⟨a,U,l,r,n,u⟩
  · exact ⟨f.memForce,_,u.change (by norm_num)⟩
  have d := f.data.diff f.memForce u
  have v := ((s.num 8).times (f.rate.mul d)).sub
    (((s.num 8).times ((f.rate.pow 2).mul u)).change (by push_cast;ring))
  have m := g.take v (by linarith)
  have y : (a:E)-1 ≠ 0 := by exact_mod_cast (show a-1≠0 by linarith)
  exfalso
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 f.nz) n) y
  linear_combination m/8

"""
    emit('ForceBound','ForceRawQ','The second defect is two orders below a constant by Q.',out+post)
def start(keys='QCMN'):
    newjets()
    for k in keys:
        level=dict(Q=-2,C=0,M=-2,N=1)[k]
        z,names=initial(k,level)
        if k=='Q':forceQ(z,names)
        drop(k,z,names,level)


# The table represents certified approximate equations. The cut j
# means weight at most j-1 for the displayed polynomial.
def calc():
    I,P,j,e=q.get('I P j e')
    t=T
    return [
        ('Qone',-1,[(1,'DQ')]),
        ('Qtwo',0,[(1,'DQone')]),
        ('Qthree',1,[(1,'DQtwo')]),
        ('Cone',1,[(1,'DC')]),
        ('Mone',-1,[(1,'DM')]),
        ('First',2,[(W,'N'),(-16*W**4,'M'),(Q(13,2)*W,'Qthree'),(61*W**2,'Qtwo'),
            ((84*e-92)*W**3,'Qone'),((8*I-16*t)*W,'Cone'),
            ((-32*I+8*P+8*t)*W**2+2*j*W,'C')]),
        ('Second',3,[(1,'DFirst'),(-3*W,'First'),(240*W**4,'Qone'),
            ((112*I-32*P+64*t)*W**3,'C')]),
        ('Third',4,[(1,'DSecond'),(-8*W,'Second'),(960*W**5,'Qone')]),
        ('Other',2,[(W**3,'Mone'),(Q(3,2)*W**2,'Qtwo'),(-Q(9,2)*W**3,'Qone'),
            (t*W/2,'Cone'),((5*I-P+4*t)*W**2,'C')]),
        ('Last',3,[(1,'DOther'),(-3*W,'Other'),((-14*I+4*P-8*t)*W**3,'C')]),
        ('Finish',4,[(1,'Third'),(-40*W,'Last'),(20*B*W**4,'M')])
    ]
def exname(n):
    if n[0] in 'tf' and n[1:].isdigit():
        st='z.T' if n[0]=='t' else 'z.force'
        for i in range(int(n[1:])):st='(z.D '+st+')'
        return st
    return name(n)

def symb(t):
    import sympy as s
    Y,X,U,Z=s.symbols('Y X U Z')
    names={k:s.Symbol(k) for k in q.names}
    names.update(W=Y,r=s.S.One,X=X,t0=s.Symbol('T'))
    for i in range(9):names['f'+str(i)]=[1,-2,2,0,0,0,0,0,0][i]*U*Y**i
    for i in range(1,10):names['t'+str(i)]=[0,1,-1,0,0,0,0,0,0,0][i]*Z*Y**(i-1)
    st=0
    for m,c in t.terms():
        v=s.Rational(str(c))
        for n,a in zip(q.names,m):
            if a:v*=names[n]**int(a)
        st+=v
    return s.expand(st)
def differential():

    d={k:trunc(project(k),l) for k,l in zip("QCMN",[-2,0,-2,1])}
    def file(k):return 'Force'+('Cut' if len(k)==1 else '')+k
    def apply(n,k):
        k=int(k)
        return '('+n+'.lift ('+str(2*k)+') (by decide))'
    for k,l,ps in calc():
        t=q.zero
        terms=[]
        imports=[]
        tags=[]
        for co,key in ps:
            p=co+q.zero
            a=key.removeprefix('D')
            tag='strip'+a
            if file(a) not in imports:imports.append(file(a))
            if tag not in tags:tags.append(tag)
            der=key!=a
            t+=p*(q.D(d[a]) if der else d[a])
            src='(f.w'+tag+' h h4 h2 v)'
            if der:src='('+src+'.raiseD f.data)'
            for m,c in p.terms():
                term='('+weight(m,c)+'.mul '+src+')'
                terms.append(apply(term,l-1))
        co,r0=divmod(t,unit)
        d[k]=trunc(r0,l)

        extra=-r0+d[k]
        out=pre+'include f\n\n'+define('strip'+k,d[k])
        if extra:
            e=extra
            n='tail'+k
            out+=bounded(n,e,l-1)
            tags.append(n)
            terms.append('(f.w'+n+' v)')
        op='linear_combination ('+expr(co,exname)+')*h.toFlow.forceUnit' if co else 'ring'
        st=dsimp.replace('h.','h.toFlow.')
        out+='set_option maxRecDepth 16384 in\n'+beat(50,'combine the differentiated polynomials and reduce by the unit identity')+f"""theorem wstrip{k} (h : Correct z) {h4} (v : Weight z s J (-4) z.force) :
    Weight z s J ({2*(l-1)}) (strip{k} z) := by
  have a := {add(terms)}
  apply a.eq
  simp only [strip{k},{','.join(tags+md)},{st}]
  {op}

"""
        emit(file(k),' '.join(imports),'Eliminate the leading differential terms, step '+k+'.',out+post)
    return d


def residue_expr(f):
    import re
    def conv(m):
        n=m.group()
        if n in ['X','Y','Z','U','B','T']:return n
        return '(s.real (z.c.'+con(n)+'))'
    return re.sub('[a-zA-Z_][a-zA-Z0-9_]*',conv,str(f).replace('**','^'))
def leading(k,t,j):
    terms=[]
    res=symb(parts(t)[j])
    for m,c in t.terms():
        p=num(int(c.p))
        if c.q!=1:p='('+p+'.divNum '+str(c.q)+')'
        w=0
        for n,i in zip(q.names,m):
            if not i:continue
            w+=wt(n)*int(i)
            if n=='X':y='f.strong'
            elif n=='r':y='f.ordinary.r'
            elif n=='W':y='f.rate'
            elif n=='B':y='f.second'
            elif n=='t0':y='f.spin'
            elif n[0]=='t':y='(f.dt '+str(int(n[1:])-1)+')'
            elif n[0]=='f':y='(f.data.jets f.memForce u '+n[1:]+')'
            else:y='(s.const (z.c.'+con(n)+'))'
            if i>1:y='('+y+'.pow '+str(i)+')'
            p='('+p+'.mul '+y+')'
        assert w<=j
        terms.append('('+p+('.change' if w==j else '.raise')+' (b := '+str(j)+') (by norm_num))')
    return 'set_option maxRecDepth 16384 in\n'+beat(25,'evaluate the nominal derivatives and extract the leading coefficient')+f"""theorem residue{k} (u : s.Top z.force (-2) U) :
    s.Top (strip{k} z) {j} ({residue_expr(res)}) := by
  unfold strip{k}
  apply ({add(terms)}).trans
  simp only [nominal]
  push_cast
  ring

"""
def final(d):
    import sympy as s
    Y,X,U,Z,e,T,P=s.symbols('Y X U Z e T P')
    q0=symb(parts(d['Q'])[0])
    factor=15*T*(P+2*T)/2
    r0=symb(d['Finish'])-60*Y**4*(e-2)*(8*e-23)-q0*factor
    v,w=s.div(r0,-3*Y*X-2*T,X)
    co,left=s.div(w,4*Y**2+1,Y)
    assert not left
    text=pre+'include f\n\n'+leading('Q',d['Q'],0)+leading('Finish',d['Finish'],4)
    text+=beat(8,'reduce the last residue by Q, the tilt equation and the fast square')+f"""theorem coefficient (h : Correct z) {h4} :
    z.c.e = 2 ∨ z.c.e = 23/8 := by
  have g := f.forceBound h h4 h2
  obtain ⟨U,u⟩ := g.top
  have w := u.change (show ((-4:ℤ):ℚ)/2=-2 by norm_num)
  have p := (f.wstripQ h h4 h2 g).take (f.residueQ w) (by norm_num)
  have r := (f.wstripFinish h h4 h2 g).take (f.residueFinish w) (by norm_num)
  have y : (z.c.e-2)*(8*z.c.e-23)=0 := by
    apply s.real.injective
    simp only [map_mul,map_sub,map_ofNat,map_zero]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (60:E)≠0) (pow_ne_zero 4 f.nz))
    linear_combination r - ({residue_expr(factor)})*p - ({residue_expr(v)})*f.leadingTilt -
      ({residue_expr(s.expand(co))})*f.sq
  rcases mul_eq_zero.mp y with a|a
  · left;linarith
  right;linarith

"""
    emit('ForceFinal','ForceBound ForceFinish','The two possible fast coefficients, using just the one place.',text+post)
