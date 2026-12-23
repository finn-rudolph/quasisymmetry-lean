"""Group the corrected transverse rows by weights of K, tilt,
differentiation, and the two jet variables. Prove leading coefficients
against the full equations in Lean. No inference from samples."""
from output import write
from fractions import Fraction as Q
from math import lcm
from collections import defaultdict

from correct import identities
from gen import balanced, con
from reduce import jet, poly
from disk import Ring

r,rows,_ = identities()
g = r.g

def groups(f):
    d = defaultdict(dict)
    for m,c in f.terms():
        M = dict(zip(r.names,m))
        x = M['X']
        D = sum(int(v[1])*M[v] for v in M if v[0] in 'pt')
        p,t = (sum(M[v] for v in M if v[0]==j) for j in 'pt')
        key = (M['K']-M['r'], x,D,p,t)
        d[key][m] = c
    return [(key,r.ctx.from_dict(d[key])) for key in sorted(d, reverse=True)]

def dot(w,v):
    return sum(a*b for a,b in zip(w,v))

def emit(name,imports,about,body):
    im='\n'.join('public import QS.Proofs.TransverseEnd'+s for s in imports.split())
    src=f"""module

{im}
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! {about}
The identities use the corrected equations with weak leading coefficients. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {{F E : Type*}} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {{z : Jet F}} {{o : F → ℚ}} {{s : Scale o z.K E}}
variable {{k i b j c : ℚ}} {{X Y P T L : E}} {{I : F}}

{body}
end

end QS.RankTransverse.V
"""
    if name=="InteriorAlg":src=src.replace("import Mathlib.Tactic.Linarith","import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.Positivity")
    src='\n'.join(line.rstrip() for line in src.split('\n'))
    write('End'+name,src)

def beat(n,what):
    return 'set_option maxHeartbeats '+str(n*1000000)+' in -- '+what+'\n'

def mat(w):
    return ' + '.join(n if i==1 else (f'(-{n})' if i==-1 else f'({i})*{n}')
                      for n,i in zip('kibjc',w) if i) or '0'

def add(ps):
    if len(ps)==1:return ps[0]
    if len(ps)<=4:return '('+add(ps[:-1])+'.add '+ps[-1]+')'
    n=len(ps)//2
    return '('+add(ps[:n])+'.add\n    '+add(ps[n:])+')'

def num(n):
    if n<0:return '('+num(-n)+'.neg)'
    if n==1:return 's.one'
    return f'(s.num {n})'

def termproof(m,c,w):
    assert c.q==1
    a=[]
    for n,e in zip(r.names,m):
        if not e:continue
        if n in ('K','r','X','s'):
            v={'K':'d.K','r':'d.r','X':'d.tilt','s':'hI'}[n]
        elif n[0] in 'pt':
            v='(d.'+('fst' if n[0]=='p' else 'snd')+' '+n[1:]+')'
        else:v='(s.const (z.c.'+con(n)+'))'
        a.append(v if e==1 else '('+v+'.pow '+str(e)+')')
    if c!=1 or not a:a.insert(0,num(int(c)))
    t=a[0]
    for v in a[1:]:t='('+t+'.mul '+v+')'
    return '('+t+'.change (b := '+mat(w)+') (by push_cast; ring))'

def src(n):
    if n=='s':return 'I'
    if n[0] in 'pt':return '(z.D^['+n[1:]+'] '+('z.p' if n[0]=='p' else 'z.T')+')'
    return jet(n)

def dst(n):
    if n=='s':return 'L'
    if n in ('K','r'):return '(1:E)'
    if n=='X':return 'X'
    if n[0] in 'pt':
        return '(nominal b '+('j Y P' if n[0]=='p' else 'c Y T')+' '+n[1:]+')'
    return 's.real (z.c.'+con(n)+')'

def srcI(n):
    if n[0]=='t':return '(z.D^['+n[1:]+'] (z.minus I))'
    return src(n)

def ssum(ts):
    if len(ts)<2:return ts[0]
    if len(ts)<=4:return '('+' + '.join(ts)+')'
    n=len(ts)//2
    return '('+ssum(ts[:n])+' +\n    '+ssum(ts[n:])+')'

def poly(r,f,nm,ring=None):
    import reduce
    return ssum([reduce.poly(r,r.ctx.from_dict({m:c}),nm,ring) for m,c in f.terms()])

class Row:
    def __init__(self,k,mode=''):
        self.k,self.mode=k,mode
        self.name=mode+k
        self.n='layer'+self.name
        f=rows[k]
        self.signed=mode.startswith('S') and mode!='Slow'
        if self.signed:
            f=r.sub(f,**{'t'+str(i):-g['s']*(g['p'+str(i)]-g['t'+str(i)]) for i in range(6)})
            if mode.startswith('Shift'):f=r.sub(f,X=g['X']+g['s']*g['r'])
            self.cof,f=divmod(f,g["s"]**2+1)
        self.den=lcm(*(int(c.q) for _,c in f.terms()))
        self.gs=groups(self.den*f)
        self.terms=ssum([self.n+str(i)+' z'+(' I' if self.signed else '') for i in range(len(self.gs))])
        self.shift=mode.startswith("Shift")
        self.fun=lambda n: "(z.X-I*z.r)" if self.shift and n=="X" else srcI(n)
        self.hyp='(d : PairTop z s z.X z.p '+('(z.minus I)' if self.signed else 'z.T')+' k i b j c X Y P T)'
        if self.shift:self.hyp=self.hyp.replace(" z.X "," (z.X-I*z.r) ")
        if self.signed:self.hyp+=' (hI : s.Top I 0 L)'
    def pieces(self):
        t=''
        args=' (I : F)' if self.signed else ''
        for idx,(w,f) in enumerate(self.gs):
            name=self.n+str(idx)
            t+=f'def {name} (z : Jet F){args} : F :=\n    '+poly(r,f,self.fun if self.signed else src)+'\n\n'
            pr=add([termproof(m,c,w) for m,c in f.terms()])
            t+=beat(2,'add the homogeneous monomials')
            t+=f'''theorem top_{name} {self.hyp} :
    s.Top ({name} z{(' I' if self.signed else '')}) ({mat(w)})
      ({poly(r,f,dst)}) := by
  exact {pr}

'''
        return t
    def build(self):
        k=self.k
        name=self.n
        args=' (I : F)' if self.signed else ''
        deps='Rows'
        actual='z.'+k
        rules='Jet.'+k
        if k=='R':
            actual='(z.C - 3*z.T*z.Q/2)'
            rules='Jet.C,Jet.Q'
        if self.signed:
            base=Row(k)
            assert base.den==self.den
            deps='Sign Parts'+k
            hyp='(flow : Flow z) (im : I^2 = -1)'
            lhs=name+' z I'
            sub='rw [show z.X = z.X-I*z.r+I*z.r by ring]; ' if self.shift else ''
            check=f'''  rw [← {base.n}_eq z]
  simp only [{name},{','.join(name+str(i) for i in range(len(self.gs)))},
    {base.n},{','.join(base.n+str(i) for i in range(len(base.gs)))}]
  conv_rhs => {sub}simp only [flow.restoreSpin im]
  linear_combination -({poly(r,self.den*self.cof,self.fun)}) * im'''
            call=name+'_eq flow im'
        else:
            hyp='(z : Jet F)'
            lhs=name+' z'
            check=f'''  simp only [{name},{','.join(name+str(i) for i in range(len(self.gs)))},
    {rules},Function.iterate_succ_apply',Function.iterate_zero_apply]
  ring'''
            call=name+'_eq'
        body=self.pieces()+f'''def {name} (z : Jet F){args} : F :=
    {self.terms}

{beat(120,'reassemble the full corrected polynomial')}theorem {name}_eq {hyp} :
    {lhs} = {self.den}*{actual} := by
{check}

'''
        emit('Parts'+self.name,deps,f'Free homogeneous parts of {self.name}.',body)
        cond=hyp+' ' if self.signed else ''
        emit('Layers'+self.name,'Parts'+self.name,f'Apply the {self.name} identity.',f'''theorem vanish_{name} {cond}(h : {actual} = 0) : {lhs} = 0 := by
  rw [{call},h,mul_zero]

''')

for k in 'QCMN':
    Row(k).build()

import sympy as sy
import re
a,b,c,j,u,v=sy.symbols('a b c j u v')
X,Y,P,T,L=sy.symbols('X Y P T L')
def cast_expr(f,coeff=True):
    st=str(f).replace('**','^')
    def sub(m):
        s=m.group()
        if s in ['X','Y','P','T','L','A','B','Z']:return s
        if s.startswith('h_'):return '(s.real (z.c.'+con(s[2:])+'))'
        if not coeff:return s
        return '('+s+':E)'
    return re.sub('[a-zA-Z_][a-zA-Z0-9_]*',sub,st)

def val(f,wt):
    _,i,b,j,c=wt
    d={'K':1,'r':1,'X':X,'s':L,'t0':T,'p0':P}
    for h in range(1,7):
        for z,e0 in [('p',j),('t',c)]:
            d[z+str(h)]=Y*(e0+(h-1)*b)*d[z+str(h-1)]
    s=0
    for m,t in f.terms():
        l=sy.Rational(str(t))
        for n,e in zip(r.names,m):
            if e:l*=d.get(n,sy.Symbol('h_'+n))**e
        s+=l
    return s

def case(row,name,wt,ext,cond,amp=(X,Y,P,T),drop=None,extra='',simpl=None,reduceL=False,repair=False):
    wt=list(map(sy.sympify,wt))
    ext=sy.sympify(ext)
    cond=[cast_expr(z,False) if not isinstance(z,str) else z for z in cond]
    conditions=' '.join(f'(e{n} : {z})' for n,z in enumerate(cond))
    vars=sorted(set().union(*(f.free_symbols for f in wt+[ext])),key=str)
    free='{'+' '.join(map(str,vars))+' : ℚ}' if vars else ''
    expr=' '.join('('+cast_expr(z,False)+')' for z in wt)
    args=' '.join('('+cast_expr(z)+')' for z in amp)
    assumptions='['+','.join('e'+str(n) for n in range(len(cond)))+']'
    row_name=row.n
    k=row.k
    signed=row.signed
    top=cast_expr(ext,False)
    opt=' (I := I)' if signed else ''
    hyp='(d : PairTop z s z.X z.p '+('(z.minus I)' if signed else 'z.T')+' '+expr+' '+args+')'
    if row.shift:hyp=hyp.replace(" z.X "," (z.X-I*z.r) ")
    if row.mode=="Slow":
        hyp=hyp.replace("z.X z.p (z.minus I)","(z.slowS I) z.slowL (z.slowV I)")
    if signed:hyp+=' (flow : Flow z)'
    if signed:hyp+=' (hI : s.Top I 0 L) (im : I^2 = -1)'
    parts=[]
    lead=0
    bad=[]
    intro=''
    vanish=f"(vanish_{row.n} {('flow im ' if signed else '')}hz)"
    hztype=f'z.{k} = 0'
    if row.mode=="Slow":
        hztype='Correct z'
        vanish=f"(vanish_{row.n} hz im"+(" li lj" if k=='M' else "")+")"
    for n,(w,f) in enumerate(row.gs):
        diff=sy.expand(ext-dot(w,wt))
        test=(drop or {}).get(n)
        proc='top_'+row.n+str(n)+' d'+(' hI' if signed else '')
        if test:
            p=test
        elif repair and w[3]==w[4]==0 and w[2]==0 and w[1] in [0,2] and dot(w,[-2,2,2,0,0])=={'Q':2,'C':4,'M':8}[k]:
            bad.append(n)
            continue
        elif diff==0:
            p=f'(({proc}).change (b := {top}) (by ring))'
            lead+=val(f,wt)
        else:
            p=f'(({proc}).raise (b := {top}) (by linarith only {assumptions}))'
        parts.append(p)
    lead=sy.factor(lead.subs(dict(zip([X,Y,P,T],amp)),simultaneous=True))
    if repair:
        assert len(bad)==2
        hyp+=' (shift : s.Top (z.K*z.X^2+z.r) a X)'
        deg,mul={'Q':(0,-1),'C':(1,5),'M':(3,-35)}[k]
        level=' + '.join(row.n+str(i)+' z I' for i in bad)
        pp=f"((s.const (z.c.e)).sub (s.num 2))"
        if mul!=1: pp=f"({num(mul)}.times {pp})"
        if deg:pp=f"({pp}.times (d.r.pow {deg}))"
        base=f"({mul})*(algebraMap ℝ F z.c.e-2)*z.r^{deg}*(z.K*z.X^2+z.r)"
        value=f"({mul})*(s.real z.c.e-2)*X"
        eq='ring' if deg==0 else f'linear_combination -({mul})*(algebraMap ℝ F z.c.e-2)*z.r^{deg-1}*z.X^2*flow.unit'
        if name.endswith("End"):lead=sy.factor(lead+mul*(sy.Symbol('h_e')-2)*X)
        op='change (by push_cast;ring)' if name.endswith("End") else 'raise (by push_cast; linarith only '+assumptions+')'
        intro=f"""  have aux : s.Top ({level}) ({top}) ({value if name.endswith("End") else 0}) := by
    rw [show {level} = {base} by
      unfold {row.n}{bad[0]} {row.n}{bad[1]}
      {eq}]
    have l := ({pp}.mul shift)
    exact (l.{op}).trans (by ring)
"""
        if not deg:
            intro=intro.replace('    have l :=','    rw [pow_zero,mul_one]\n    have l :=')
        parts.append('aux')
        lhs=ssum([row.n+str(i)+' z I' for i in range(len(row.gs)) if i not in bad]+['('+level+')'])
        intro+=f"""  have hh : {lhs} = 0 := by
    rw [← {vanish}]
    unfold {row.n}
    ring
"""
        vanish='hh'
    remainder=""
    if reduceL:
        hyp+=" (im' : L^2 = -1)"
        co,res=sy.div(sy.expand(lead),L**2+1,L)
        lead=sy.factor(res)
        remainder=" - ("+cast_expr(co)+")*im'"
    result=cast_expr(lead)
    pr=add(parts)
    return ('set_option maxRecDepth 8192 in\n'+beat(18,'compare the group weights and evaluate the surviving jets')+
        f'''theorem edge_{name}{row.name} {free} {conditions} {extra}
    (hz : {hztype}) {hyp} :
    {result} = 0 := by
{intro}  have h := {pr}.vanishes {vanish}
  simp only [zero_add,add_zero,nominal,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,Rat.cast_natCast,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
  linear_combination h{remainder}

''')


q,h=Row('Q'),Row('C')
eq=[]
# Greater of X and L, excess spin. Includes bounded X,L with 1<c.
for k,n,lo in [(2,'Inf','-(1/2:ℚ) < a'),(-2,'Zer','2 < a')]:
    for row,m in [(q,2),(h,3)]:
        eq.append(case(row,n+'Match',[k,a,a,a,k+2*a],2*a+m*(k+2*a),[lo]))
    eq.append(case(q,n+'Faster',[k,a,b,b,k+a+b],2*b+2*(k+a+b),[lo,'a < b'],(X,Y,k//2*Y,T)))
emit('Match','LayersQ LayersC','Dominant spin on the upper Riccati bound.', ''.join(eq))

q,h=Row('Q'),Row('C')
eq=[]
for k,n,lo in [(2,'Inf',['0 < b','1 < c']),(-2,'Zer',['2 < b'])]:
    eq.append(case(q,n+'Excess',[k,b,b,b,c],2*b+2*c,lo+['b < c','c < 2*b+'+str(k)]))
    eq.append(case(q,n+'Cancel',[k,b,b,b,b],4*b,['1 < b' if k==2 else '2 < b']))
eq.append(case(h,'Excess',[2,b,b,b,b+1],5*b+3,['0 < b'],(b*Y,Y,(b+1)*Y,T)))
for row,m in [(q,2),(h,3)]:
    eq.append(case(row,'Subfast',[2,b,b,b,1],2*b+m,['0 < b','b < 1'],(0,Y,Y,T)))
    eq.append(case(row,'Unitfast',[2,1,1,1,1],2+m,[],(0,Y,Y,T)))
eq.append(case(h,'Lowfast',[2,0,1,1,c],4+c,['0 < c','c < 1'],(X,Y,Y,T)))
emit('Spin','LayersQ LayersC','Excess spin and speed at most linear.', ''.join(eq))


for name in ['ShiftQ','ShiftC','SQ','SC','SM']:
    Row(name[-1],name[:-1]).build()

q,h=Row('Q','Shift'),Row('C','Shift')
eq=[]
for k,n,lo in [(2,'Inf','1 < b'),(-2,'Zer','2 < b')]:
    amp=(X,Y,k//2*Y,T)
    eq.append(case(q,n+'Speed',[k,0,b,b,c],3*b+c,[lo,'c < b',f'{k}-b < c'],amp))
    for row,m in [(q,2),(h,3)]:
        eq.append(case(row,n+'SpeedEnd',[k,0,b,b,k-b],k+m*b,[lo],amp))
eq.append(case(q,'ZerTiltSpeed',[-2,a,b,b,b-2+a],4*b-2+a,
    ['2 < b','0 < a','a < 2'],(X,Y,-Y,T)))
eq.append(case(h,'ZerSpeedTie',[-2,0,b,b,-b],3*b,['2 < b'],(X,Y,-Y,T)))
emit('SignedSpeed','LayersShiftQ LayersShiftC','The small component at excess speed.', ''.join(eq))

def dropped(row,top,subs,rewrites):
    """Remove layers vanishing identically under explicit hypotheses."""
    out={}
    for i,(w,f) in enumerate(row.gs):
        if r.sub(f,**subs): continue
        val=row.n+str(i)+' z'+(' I' if row.signed else '')
        out[i]=(f'(Scale.Top.add_zero s ({val}) ({cast_expr(top,False)}) '
             +f'(by simp only [{row.n}{i},{rewrites}];ring))')
    return out

def noIJ(row,top):
    return dict(extra='(li : z.c.I = 0) (lj : z.c.j = 0)',
                drop=dropped(row,top,{'I':0,'j':0},'li,lj,map_zero'))

def pi0(row,top):
    return dict(extra='(pi0 : z.c.higher 1 3 = z.c.e*z.c.j/4)',
                drop=dropped(row,top,{'H13':g['e']*g['j']/4},'pi0,map_div₀,map_mul,map_ofNat'))

q,h=Row('Q','S'),Row('C','S')
tests=[]
for k,n,lo in [(2,'Inf','1 < b'),(-2,'Zer','2 < b')]:
    amp=(b*Y,Y,(b+k//2)*Y,T)
    tests.append(case(q,n+'First',[k,b,b,b,c],3*b+c,[lo,'c < b',('2-b < c' if k==2 else '-b < c')],amp))
    for row,m in [(q,2),(h,3)]:
        tests.append(case(row,n+'Last',[k,b,b,b,k-b],m*b+k,[lo],amp,
                          **(noIJ(row,m*b+k) if k==-2 else {})))
amp=(b*Y,Y,(b-1)*Y,T)
tests.append(case(h,'ZerJump',[-2,b,b,b,b-2],5*b-2,['2 < b'],amp))
for row,m in [(q,2),(h,3)]:
    tests.append(case(row,'ZerReality',[-2,b,b,b,-b],m*b,['2 < b'],amp))
tests.append(case(q,'ZerSecond',[-2,b,b,b,c],3*b+c,['2 < b','c < -b','-b-2 < c'],amp,**noIJ(q,3*b+c)))
tests.append(case(h,'ZerHalf',[-2,b,b,b,-3*b/2],5*b/2,['2 < b','b < 4'],amp,**noIJ(h,5*b/2)))
emit('Cancel','LayersSQ LayersSC','The small signed component for large tilt.', ''.join(tests))

m=Row('M')
es=[]
for n,w,cond in [('Small',1,['0 < b','b ≤ 1'])]:
    es.append(case(m,'Pi'+n,[2,b,b,b,w],2+3*b,cond,(b*Y,Y,(b+1)*Y,T)))
emit('Pivot','LayersM','The profile restriction before using the lower coefficients of M.', ''.join(es))

m=Row('M','S')
es=[case(m,'PiBig',[2,b,b,b,2-b],2+3*b,['1 < b','b < 2'],(b*Y,Y,(b+1)*Y,T))]
for k,n,cond,sub in [(2,'Large',['2 < b'],{}),(2,'Middle',['1 < b','b < 2'],pi0(m,4*b)),
                     (-2,'Zero',['2 < b'],noIJ(m,4*b))]:
    es.append(case(m,'Outer'+n,[k,b,b,b,k-b],4*b,cond,(b*Y,Y,(b+k//2)*Y,T),**sub))
emit('Outer','LayersSM','The common determinant outside the linear regime.', ''.join(es))


for k,m in zip('QCMN',[2,2,2,3]):
    row=Row(k)
    es=[]
    for w,n,cond in [(b,'Sub',['0 < b','b < 1']),(sy.Integer(1),'Lin',[])]:
        amp=(Y*w,Y,(w+1)*Y,T)
        ext=m*w+{'Q':2,'C':3,'M':2,'N':4}[k]
        es.append(case(row,n+'Tilt',[2,w,w,w,1],ext,cond,amp,
                        **(pi0(row,ext) if k=='M' else {})))
    emit('Tilt'+k,'Layers'+k,'Tilt growing at most linearly, allowing zero spin amplitude.', ''.join(es))

eq=[]
for k,m in zip('QCM',[8,10,14]):
    row=Row(k)
    eq.append(case(row,'WeakZero',[-2,2,2,2,2],m,[],(X,Y,X-Y,T)))
emit('WeakZero','LayersQ LayersC LayersM','The weak bounds at zero curvature.', ''.join(eq))


def leading(row,wt,amp,ext):
    return sy.factor(sum(val(f,wt) for w,f in row.gs if dot(w,wt)==ext).subs(
      dict(zip([X,Y,P,T],amp)),simultaneous=True))

def highN():
    # N is already grouped. Only the components above weight twelve
    # need the signed change of variables, so use existing proofs on
    # the rest and combine with the newly signed part.
    ordinary=Row('N')
    fixed=[2,2,2,2,2]
    signed=[2,2,2,2,0]
    high=[i for i,(w,f) in enumerate(ordinary.gs) if dot(w,fixed)>12]
    left=sum(ordinary.gs[i][1] for i in high)
    row=Row('N','High')
    row.signed=True
    row.fun=srcI
    row.hyp=row.hyp.replace('z.T k','(z.minus I) k')+' (hI : s.Top I 0 L)'
    cof,right=divmod(r.sub(left,**{'t'+str(i):-g['s']*(g['p'+str(i)]-g['t'+str(i)]) for i in range(6)}),g['s']**2+1)
    row.gs=groups(right)
    term=ssum([row.n+str(i)+' z I' for i in range(len(row.gs))])
    lo=ssum([ordinary.n+str(i)+' z' for i in range(len(ordinary.gs)) if i not in high])
    hi=ssum([ordinary.n+str(i)+' z' for i in high])
    body=row.pieces()+f'''def upperN (z : Jet F) : F := {hi}

def lowerN (z : Jet F) : F := {lo}

def highN (z : Jet F) (I : F) : F := {term}

set_option maxRecDepth 8192 in
{beat(30,"convert just the degree seven part")}theorem highN_rewrite (flow : Flow z) (im : I^2 = -1) : highN z I = upperN z := by
  simp only [highN,upperN,{','.join(row.n+str(i) for i in range(len(row.gs)))},
    {','.join(ordinary.n+str(i) for i in high)}]
  conv_rhs => simp only [flow.restoreSpin im]
  linear_combination -({poly(r,cof,row.fun)})*im

set_option maxRecDepth 8192 in
{beat(8,'reorder the homogeneous groups')}theorem vanish_bothN (flow : Flow z) (im : I^2 = -1) (hz : z.N = 0) :
    highN z I + lowerN z = 0 := by
  rw [highN_rewrite flow im,← vanish_layerN hz]
  unfold upperN lowerN layerN
  ring

'''
    # rw ← vanish_layerN would rewrite numeral zeros in indices only if
    # they have the same type F, so the terms here are unaffected.
    parts=[]
    lead=0
    for r0,wt,amp in [(row,signed,(2*Y,Y,3*Y,T)),(ordinary,fixed,(2*Y,Y,3*Y,-3*L*Y))]:
        ps=[]
        f0=0
        for i,(w,f) in enumerate(r0.gs):
            if r0 is ordinary and i in high:continue
            pr='top_'+r0.n+str(i)+(' d hI' if r0 is row else ' p')
            if dot(w,wt)==12:
                ps.append(f'(({pr}).change (b := 12) (by ring))')
                f0+=val(f,wt)
            else:
                assert dot(w,wt)<12
                ps.append(f'(({pr}).raise (b := 12) (by norm_num))')
        lead+=sy.sympify(f0).subs(dict(zip([X,Y,P,T],amp)),simultaneous=True)
        parts.append(add(ps))
    quo,res=sy.div(sy.expand(lead),L**2+1,L)
    res=sy.factor(res)
    body+=f'''set_option maxRecDepth 8192 in
{beat(24,"evaluate the two groups at exponent two")}theorem edge_TwoN (hz : z.N = 0)
    (d : PairTop z s z.X z.p (z.minus I) 2 2 2 2 0 (2*Y) Y (3*Y) T)
    (p : PairTop z s z.X z.p z.T 2 2 2 2 2 (2*Y) Y (3*Y) (-3*L*Y))
    (flow : Flow z) (hI : s.Top I 0 L) (im : I^2 = -1) (im' : L^2 = -1) :
    {cast_expr(res)} = 0 := by
  have h := ({parts[0]}.add {parts[1]}).vanishes (vanish_bothN flow im hz)
  simp only [zero_add,add_zero,nominal,Rat.cast_add,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero,Rat.cast_natCast,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at h
  linear_combination h - ({cast_expr(quo)})*im'

'''
    emit('HighN','LayersN Sign','Only change variables in the top of N at quadratic growth.',body)

highN()


def face():
    for n,w in zip("QCM",[8,10,14]):
        row=Row(n,'S')
        result=[]
        for tag,lo,hi,cond,ext,exc in [
            ("First",-2,2,['-2 < c','c < 2'],c,False),
            ("Real",-2,-2,[],-2,False),
            ("Second",-4,-2,['-4 < c','c < -2'],c,True),
            ("End",-4,-4,[],-4,True)]:
            for side in ["Left","Right"]:
                if tag!="First" and side=="Left":continue
                if n=="M" and (tag=="Real" or side=="Left"):continue
                wt=[-2,2,2,2,ext]
                top=w-2+ext
                ext0=noIJ(row,top) if exc else {}
                for a0 in [lo,hi]:
                    for i,(weight,f) in enumerate(row.gs):
                        if i in ext0.get('drop',{}):continue
                        assert dot(weight,[-2,2,2,2,a0])<=w-2+a0
                amp=(L,-L*P,L*(P+1),T) if side=="Left" else ((2*P+1)*L,L*P,L*(P+1),T)
                result.append(case(row,'Face'+tag+side,wt,top,cond,amp,**ext0,reduceL=True))
        emit('Face'+n,'LayersS'+n,'Nonzero leading speed at zero curvature.', ''.join(result))

face()


def minor():
    for name,w in zip("QCM",[8,10,14]):
        row=Row(name,"S")
        result=[]
        for tag,side,d,cond,exc in [
            ("Tie",1,a,[],False),("Below",1,c,['-a < c','c < a'],False),
            ("Opp",-1,c,['-2 < c','c < a'],False),("Real",-1,-2,[],False),
            ("Next",-1,c,['-4 < c','c < -2'],True),("End",-1,-4,[],True)]:
            if tag in ["Real","Below","Tie","Opp","Next"] and name=="M":continue
            if tag=="Tie" and name=="Q":continue
            wt=[-2,2,2,a,d]
            top=w-4+a+d
            ext0=noIJ(row,top) if exc else {}
            pts={'Tie':[(0,0),(2,2)],'Below':[(0,0),(2,-2),(2,2)],
               'Opp':[(0,-2),(0,0),(2,-2),(2,2)],
               'Real':[(0,-2),(2,-2)],'Next':[(0,-4),(2,-4),(0,-2),(2,-2)],
               'End':[(0,-4),(2,-4)]}[tag]
            for i,(weight,f) in enumerate(row.gs):
                if i in ext0.get('drop',{}):continue
                if any(dot(weight,[-2,2,2,b0,d0])>w-4+b0+d0 for b0,d0 in pts):
                    # The next and last levels regroup precisely this pair as
                    # a multiple of K X² + r. See the shift hypothesis in case().
                    assert exc and weight[2:]==(0,0,0) and weight[1] in (0,2)
                    assert dot(weight,[-2,2,2,0,0])==w-6
            result.append(case(row,'Minor'+tag,wt,top,['0 < a','a < 2']+cond,(side*L,side*L,P,T),
               **ext0,reduceL=True,repair=exc))
        emit('Minor'+name,'LayersS'+name,'Vanishing leading KT with one smaller pole.', ''.join(result))
minor()


def slow(emit0=False):
    R=Ring(r.names)
    K,h,X,I,p,t=r.get('K r X s p0 t0')
    R.jets('p',8);R.jets('t',8)
    R.rules=[K*h-1,I**2+1]
    R.der.update(X=X**2+t,K=2*K*p,r=-2*h*p)
    d={'X':X+I*h,'p0':X+I*h+p,'t0':-I*K*t/2}
    for k in range(1,6):
        for j in 'pt':
            d[j+str(k)]=R.D(d[j+str(k-1)])
    G={}
    for k in 'QCM':
        row=Row(k,'S')
        f=sum(f for w,f in row.gs)
        G[k]=R.sub(f,**d)
        if k=='M':G[k]=R.red(G[k]-3*h**2*G['C'])
    q=G['Q']
    z0=R.red(I*K*q)
    v1=g['t1']
    coef=R.coeff(z0,t1=1,K=0,r=0)
    F={1:R.red(v1-z0/coef)}
    for j in range(1,4):F[j+1]=R.D(F[j])
    if emit0:
        jets_slow(d)
        slow_row('Q',G['Q'],d,R,G,F,{})
    for k,cut in [('C',0),('M',1)]:
        f=G[k]
        if k=='M':
            f=R.sub(f,I=0,j=0)
        mult=defaultdict(lambda:R.zero)
        for j in range(f.degrees()[1],cut-1,-1):
            for i in range(4,0,-1):
                part=R.coeff(f,r=j,K=0)*h**j
                v=g['t'+str(i)]
                while part and part.degrees()[R.idx['t'+str(i)]]>0:
                    co,_=divmod(part,v)
                    mult[i]+=co
                    f=R.red(f+co*(F[i]-v))
                    if k=='M':f=R.sub(f,I=0,j=0)
                    part=R.coeff(f,r=j,K=0)*h**j
        if emit0:slow_row(k,f,d,R,G,F,mult)


def slow_nm(n):
    if n=='X':return '(z.slowS I)'
    if n[0] in 'pt':return '(z.D^['+n[1:]+'] '+('z.slowL' if n[0]=='p' else '(z.slowV I)')+')'
    return src(n)

def jets_slow(d):
    import reduce
    simp=[u for u in reduce.dd if u not in ["h.dX","h.dK","h.dr"]]+[
          'h.der.deriv_eq_zero_of_sq_eq_neg_one im','h.dSlowS im','h.dSlowK','h.dSlowr']
    pre=''
    for k in "pt":
        for j in range(5):
            base='z.p' if k=='p' else '(z.minus I)'
            prev=k+str(j-1)
            if j==0:
                proof='  simpa using h.slowp I' if k=='p' else '  simp only [Function.iterate_zero_apply];rw [h.slowq im];ring'
            else:
                proof=f"""  rw [Function.iterate_succ_apply',h.slow{prev} im]
  simp only [{','.join(simp)},Function.iterate_succ_apply',Function.iterate_zero_apply]
  ring"""
            n=k+str(j)
            # At j=0 simp alone may not reorder the three summands.
            if k=='p' and j==0:proof='  simp only [Function.iterate_zero_apply];rw [h.slowp I];ring'
            pre+=beat(2,'differentiate the jet substitution')+f"""theorem Flow.slow{n} (h : Flow z) (im : I^2 = -1) :
    z.D^[{j}] {base} = {poly(r,d[n],slow_nm,'F')} := by
{proof}

"""
    emit('SlowJets','SlowDefs','Arclength jets in the shifted coordinates.',pre)

def slow_row(k,f,d,R,G,F,mult):
    row=Row(k,"Slow")
    row.signed=True
    row.fun=slow_nm
    row.hyp=row.hyp.replace('z.X z.p z.T','(z.slowS I) z.slowL (z.slowV I)')+' (hI : s.Top I 0 L)'
    row.den=lcm(*(int(c.q) for _,c in f.terms()))
    row.gs=groups(row.den*f)
    row.terms=ssum([row.n+str(i)+' z I' for i in range(len(row.gs))])
    body=row.pieces()+f"def {row.n} (z : Jet F) (I : F) : F :=\n    {row.terms}\n\n"
    eq=[]
    for tag,h0,cond in [('Mid',c,['0 < c','c < 2*b']),('Max',2*b,[]),('Unit',0,[]),
          ('Low',c,['-b < c','c < 0']),('Bottom',-b,[])]:
        if k=='M' and tag!='Bottom':continue
        if k=='C' and tag=='Low':continue
        top={'Q':2+b+h0,'C':3*b+h0,'M':2+3*b}[k]
        if k=='M':ext0=dict(extra='(li : z.c.I = 0) (lj : z.c.j = 0)')
        else:ext0=noIJ(row,top) if tag in ['Low','Bottom'] else {}
        eq.append(case(row,'Slow'+tag,[-2,b,b,b,h0],top,['0 < b','b < 2']+cond,(X,Y,-Y,T),**ext0))
    emit('SlowParts'+k,'SlowJets','Group the shifted row by exponents.',body)
    if k=='Q':
        bare=Row('Q','S')
        f0=sum(z for w,z in bare.gs)
        f1=f0.compose(*[d.get(n,x) for n,x in r.g.items()])
        c1,f2=divmod(f1,R.rules[0])
        c2,f3=divmod(f2,R.rules[1])
        assert f3==f
        pr=f"""set_option maxRecDepth 8192 in
{beat(6,'change the signed Q variables')}theorem vanish_layerSlowQ (h : Correct z) (im : I^2 = -1) :
    layerSlowQ z I = 0 := by
  have hz := vanish_layerSQ h.toFlow im h.Q
  have e : layerSlowQ z I = {row.den}*layerSQ z I := by
    simp only [layerSlowQ,layerSQ,{','.join(row.n+str(i) for i in range(len(row.gs)))},
      {','.join(bare.n+str(i) for i in range(len(bare.gs)))}]
    conv_rhs => simp only [h.toFlow.slowX I,{','.join('h.toFlow.slow'+n+' im' for n in d if n!='X' and int(n[1:])<5)}]
    linear_combination -({poly(r,c1*row.den,slow_nm,'F')})*h.unit - ({poly(r,c2*row.den,slow_nm,'F')})*im
  rw [e,hz,mul_zero]

"""
        emit('SlowEqQ','SlowPartsQ LayersSQ','The first equation in shifted variables.',pr)
    import slow_cert as slow_certificate
    slow_certificate.prove(k,f,d,R,G,F,mult,row)
    emit('Slow'+k,'SlowEq'+k,'Leading equations with a zero speed residue.', ''.join(eq))


slow(True)

def lowspin():
    bands=[("Warm",1,["-(1/2:ℚ)<b","b<0"]),("Half",1,[]),("Cool",2+2*b,["-1<b","b< -(1/2:ℚ)"])]
    for k in "QCMN":
        f=Row(k)
        es=[]
        if k in 'CN':
            es.append(case(f,'Nondecay',[2,0,0,0,1],3 if k=='C' else 4,[],(0,Y,Y,T)))
        for tag,d,cond in bands:
            j=-sy.Rational(1,2) if tag=='Half' else b
            wt=[2,j,j,j,d]
            amp=(X,Y,X+Y,T)
            if k=='M':
                es.append(case(f,tag+'Top',wt,2,cond,amp))
            modes=['Regular','Zero']
            if k=='C' and tag=='Cool':modes=['Common']
            for mode in modes:
                if mode=='Zero' and k in 'MN':continue
                if mode=='Zero' and k=='C' and tag!='Warm':continue
                if k=='N' and tag!='Warm':continue
                ex={'Q':2+2*j,'C':2 if tag=='Cool' else 3+2*j,'M':2+2*j,'N':4+3*j}[k]
                ext={}
                if k in 'MN':ext=dict(extra='(h4 : z.c.higher 4 0 = 0)',
                    drop=dropped(f,ex,{'H40':0},'h4,map_zero'))
                for idx,(wei,f1) in enumerate(f.gs):
                    if idx in ext.get("drop",{}):continue
                    assert all(sy.expand(dot(wei,wt)-ex).subs(b,b0)<=0 for b0 in {
                        "Warm":[-sy.Rational(1,2),0],"Cool":[-1,-sy.Rational(1,2)],"Half":[0]}[tag])
                a0=(0,Y,Y,T) if mode=='Zero' else ((j*Y,Y,(j+1)*Y,T if tag=='Warm' else 0) if mode=='Regular' else amp)
                es.append(case(f,tag+mode,wt,ex,cond,a0,**ext))
        emit('Cool'+k,'Layers'+k,'At most linear spin with bounded tilt and speed.', ''.join(es))
lowspin()


def excess():
    q=Row('Q')
    rows['R']=rows['C']-3*g['t0']*rows['Q']/2
    h=Row('R')
    # Use the same summation as an ordinary row but take its equation as
    # a combination of C and Q. Simplify the combination before grouping.
    expr="(z.C - 3*z.T*z.Q/2)"
    h.build()
    E=[]
    for n,x in [('Match',b*Y),('Zero',0)]:
        E.append(case(q,'LargeSpin'+n,[2,b,b,b,c],2*b+2*c,
             ['-(1/2:ℚ) < b','b ≤ 0','1 < c','c < 2*b+2'],(x,Y,x+Y,T)))
    for n,w,t,cond in [('Before',6-3*c,c,['1 < c','c < 8/7']),('After',4*c-2,c,['8/7 < c','c < 6/5']),
                 ('Tie',sy.Rational(18,7),sy.Rational(8,7),[])]:
        E.append(case(h,'LargeSpin'+n,[2,3*t-4,2-2*t,2-2*t,t],w,cond,(X,Y,Y,T)).replace('z.R',expr))
    emit('Excess','LayersQ LayersR','Both sides of the exceptional spin exponent 8/7.', ''.join(E))

excess()




import fast_cert
import trial
import tie
import inside
import mixed
import corner
import matched
import localfast

fast_cert.go(True)
fast_cert.spin_c()
trial.gen('QC')
trial.second('MN')
tie.build()
inside.build()
mixed.build()
mixed.eliminate()
corner.third_alg()
corner.basic()
matched.build()
corner.edges()
localfast.start('QCMN')
localfast.final(localfast.differential())
