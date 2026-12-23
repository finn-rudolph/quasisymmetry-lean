"""Constant K. E=1/T, A=E X, B=E² DT. Differentiate by E D.
Use Q to solve for E³ D²T, then express C,M,N as ordinary polynomials.
The formulas used over the valuation ring have denominators cleared.
"""
from correct import identities, cofactor
from reduce import *
from gen import jetpoly
from disk import Ring
from math import lcm
from collections import defaultdict

r,rows,rel=identities()
names='K r I P e j P1 A1 H40 H31 H22 H13 H04 H50 H41 H32 H23 H14 H05'.split()
s=Ring(['E','A','B','U','V','S']+names)
E,A,B,U,V,S,K,R=s.get('E A B U V S K r')
s.K=K
s.r=R
s.rules=[K*R-1]
s.der={'E':-B*E,'A':A*A-A*B+2*R*E-R**2*E**2}
def weight(n):
    if n=='X':return 1
    if n[0] in ('p','t'):return 1+int(n[1:])
    return 0
def wt(k):
    return max(sum(weight(n)*d for n,d in zip(r.names,m)) for m,c in rows[k].terms())
def form(f,env,target):
    y=s.zero
    for m,c in f.terms():
        w=0
        v=s.const(c)
        for n,d in zip(r.names,m):
            if not d:continue
            j=weight(n)
            if j:
                v*=env[n]**d
                w+=j*d
            else:v*=s.g[n]**d
        assert w<=target
        y+=v*E**(target-w)
    return y
env=dict(X=A,p0=A,t0=s.one,t1=B,t2=s.zero)
for i in range(1,3):
    x=env['p'+str(i-1)]
    env['p'+str(i)]=s.D(x)+i*B*x
s.der['B']=s.red(-3*form(rows['Q'],env,4)/8-2*B**2)
for j,v in [('p',A),('t',s.one)]:
    for i in range(1,6):
        v=s.red(s.D(v)+i*B*v)
        env[j+str(i)]=v
scaled={k:s.red(form(rows[k],env,wt(k))) for k in 'QCMN'}
assert not scaled['Q']
scaled['M']=s.red(K*scaled['M'])
s.rules=[]
scaled['Cd']=s.D(scaled['C'])
scaled['Md']=s.D(scaled['M'])
den={k:lcm(*(int(c.q) for _,c in f.terms())) for k,f in scaled.items()}
ff={k:den[k]*f for k,f in scaled.items()}
def co(n):
    return jet(n)
def fx(n):
    if n in s.names[:6]:return n
    return jet(n)
def nm(n):
    if n=="S":return "L"
    if n in s.names[:6]:return n
    return 'd.'+n
def pdata():
    t='structure Params (R : Type*) where\n'
    t+=''.join('  '+q+' : R\n' for q in names)+'\n'
    t+='variable {R S : Type*} [CommRing R] [CommRing S]\n\n'
    t+='def Params.map (d : Params R) (f : R →+* S) : Params S where\n'
    t+=''.join(f'  {n} := f d.{n}\n' for n in names)+'\n'
    t+=vs
    t+='def Jet.params (z : Jet F) : Params F where\n'
    t+=''.join(f'  {n} := {jet(n)}\n' for n in names)+'\n'
    return t

def pdef(n,f,variables='E A B',mapping=True):
    args='(d : Params R) ('+variables+' : R)'
    # The pole rows exhausted 30M in synthesis. Their isotropic remainders
    # retain nearly all the same terms over the same generic ring.
    budget=350000000 if n in ('poleMd','poleN','gammaMd','gammaN') else None
    t=''
    if budget:
        t+=f'set_option maxHeartbeats {budget} in -- resolve numerals and powers in the complete {n} polynomial\n'
    op=n+' d '+variables
    args1=' '.join('(φ '+v+')' for v in variables.split())
    t+=f'def {n} {args} : R :=\n    '
    t+=poly(s,f,nm,'R')+'\n\n'

    if mapping:
        t+=f'''set_option maxHeartbeats {budget or 3500000} in -- map every monomial of the cleared polynomial
theorem map_{n} (φ : R →+* S) {args} :
    φ ({op}) = {n} (d.map φ) {args1} := by
'''
        t+=simp([n,'Params.map']+md)+'\n'
    return t
def exp(n):return [n]
def pc(n,f):
    q,rem=divmod(f,K*R-1)
    assert not rem,rem
    if not q:return '', '  ring\n\n'
    name='coef'+n
    t=pdef(name,q,mapping=False)
    return t, '  linear_combination (norm := (simp only ['+', '.join(exp(name)+['Jet.params'])+']; ring1)) ('+name+' z.params E A B) * h.unit\n\n'
if __name__=='__main__':
    for k,f in scaled.items():print(k,len(f),den[k])

scope=vs+"variable {R : Type*} [Field R] [CharZero R] {E A B : F}\n\n"
generic='variable {R S : Type*} [CommRing R] [CommRing S]\n\n'
dto=[j.replace('h.der','h.rule') for j in dd if j not in ['h.dX','h.dK','h.dr']]+["h.dK'","h.dr'","h.dA","h.dE"]
def scaled_key(n):
    w=weight(n)
    if n=='X':return 'A'
    if w==0:return jet(n)
    return '('+('E' if w==1 else 'E'+power(w))+' * '+jet(n)+')'
def homogeneous(k):
    # Replace each arclength jet by its weighted counterpart.
    terms=[]
    w=wt(k[0])
    for m,c in rows[k].terms():
        extra=w-sum(weight(n)*d for n,d in zip(r.names,m))
        term=poly(r,r.ctx.from_dict({m:c}),scaled_key,'F')
        if extra:term='E'+power(extra)+' * ('+term+')'
        terms.append(term)
    return f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in -- homogenize each jet by its differential weight
theorem AtPole.hom_{k} (h : AtPole z E A B) :
    {balanced(terms)}
    = E ^ {w} * z.{k} := by
  rw [← h.a]
'''+simp(unfold(k))+'  ring\n\n'

def pc1(n,f):
    q,rem=divmod(f,K*R-1)
    assert not rem,rem
    if not q:return '', None
    name='coef'+n
    return pdef(name,q,mapping=False),name

def lc(name,expr=None):
    if name:
        v=['Jet.params']+exp(name)
        expr=(expr+' + ' if expr else '')+f'({name} z.params E A B) * h.unit'
        return '  linear_combination (norm := (simp only ['+', '.join(v)+']; ring1)) '+expr+'\n\n'
    return ('  linear_combination '+expr if expr else '  ring')+'\n\n'

def subst_at(k):
    tags=[]
    for n,d in zip(r.names,rows[k].degrees()):
        if d>0 and n[0] in 'pt':
            tags.append('h.'+dict(t0='e',t1='b').get(n,n))
    return simp(tags,more=' at hx')

def solve_q():
    q=rows['Q']
    c,name=pc1('Qfix',-3*form(q,env,4)/8)
    return homogeneous('Q')+c+f'''theorem AtPole.t2 (h : AtPole z E A B) :
    E ^ 3 * {jet("t2")} = {poly(s,env['t2'],fx,'F')} := by
  have hx := h.hom_Q
  rw [h.Q, mul_zero] at hx
'''+subst_at('Q').replace('h.t2, ','').replace(', h.t2]',']')+lc(name,'(3 / 8) * hx')+f'''theorem AtPole.dB (h : AtPole z E A B) :
    z.del E B = {poly(s,s.der["B"],fx,'F')} := by
  have hx := h.next 1 h.b
  rw [Nat.cast_one] at hx
  linear_combination h.t2 - hx

'''

def diff_stage(m):
    n=m[0]+str(int(m[1:])-1)
    i=int(n[1:])
    co,cf=pc1(m,s.D(env[n])+(i+1)*B*env[n]-env[m])
    v=co+('set_option maxRecDepth 8192 in\n' if i>=3 else '')+f'''set_option maxHeartbeats 150000000 in -- differentiate one jet of the scaled flow
theorem AtPole.{m} (h : AtPole z E A B) :
    E ^ {i+2} * {jet(m)} = {poly(s,env[m],fx,'F')} := by
  rw [h.next {i} h.{n}]
'''
    v+=simp(dto+(['h.dB'] if m!='p2' else []))
    return v+lc(cf)

def solve(k):
    n=k[0]
    w=wt(n)
    f=form(rows[k],env,w)*den[n]
    if k=='M':f*=K
    rhs=ff[k]
    c,cf=pc1(k+'fix',rhs-f)
    mul=str(den[n])+(' * z.K' if k=='M' else '')
    body=homogeneous(k)+c
    body+=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in -- substitute the five scaled jets into the corrected row
theorem AtPole.val_{k} (h : AtPole z E A B) :
    pole{k} z.params E A B = {mul} * (E ^ {w} * z.{k}) := by
  have hx := h.hom_{k}
'''
    body+=subst_at(k)
    body+=simp(exp('pole'+k)+['Jet.params'])
    body+=lc(cf,'('+mul+') * hx')
    return body

def dcase(k):
    name='pole'+k
    factor=den[k+'d']//den[k]
    t=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 150000000 in -- use the scaled vector field before passing to the valuation ring
theorem AtPole.der_{k} (h : AtPole z E A B) :
    pole{k}d z.params E A B = {factor} * z.del E (pole{k} z.params E A B) := by
'''
    return t+simp(exp(name)+exp(name+'d')+['Jet.params']+dto+['h.dB'])+'  ring\n\n'

def build_poles():
    prev='Params'
    for k in ['C','M','Cd','Md','N']:
        tag='Pole'+k
        body=generic+pdef('pole'+k,ff[k])
        emit(tag,prev,'Cleared polynomial '+k+' in the pole coordinates.',body)
        prev=tag

def build_fixed():
    emit('Params','Flow Place','Profile parameters of the scaled equations.',pdata())
    build_poles()
    t=scope+diff_stage('p2')+solve_q()
    emit('ScaleQ','Scale PoleN','Solve Q for the scaled torsion acceleration.',t)
    prev='ScaleQ'
    for i in (3,4,5):
        t=scope+diff_stage('p'+str(i))+diff_stage('t'+str(i))
        emit('Scale'+str(i),prev,'Scaled p and T jets of order '+str(i)+'.',t)
        prev='Scale'+str(i)
    for k in ['C','M','Cd','Md','N']:
        t=scope+(solve(k) if k[-1]!='d' else dcase(k[0]))
        emit('Scale'+k,prev,'Constant curvature, normalize '+k+'.',t)
        prev='Scale'+k
if __name__=='__main__':build_fixed()
