"""Recompute only the relevant homogeneous parts of the raw recurrence.
Weights in half units. A cut at p keeps weights >= p. D lowers weight
by one after replacing T with T-r/2. We record the exact coefficient
identity at every retained weight, and inductive bounds on all errors.
"""
from gen import steps,degree,con
from reduce import jet,dd,md
from collections import defaultdict
from itertools import product
from __main__ import emit,beat,add,ssum,poly

r,original=steps()
K,X,t,iv=r.get('K X t0 r')
r.der['X']=X**2+2*iv*t
# The input recurrence takes derivatives of previously solved quantities
# and only uses p,T themselves as free jets.
def sparse(m):
    return [(n,int(i)) for n,i in zip(r.names,m) if i]
def split(f,weights):
    pieces=defaultdict(dict)
    for m,c in f.terms():
        k=sum(weights[n]*i for n,i in sparse(m))
        pieces[k][m]=c
    return {a:r.ctx.from_dict(ps) for a,ps in sorted(pieces.items(),reverse=True)}
def project0():
    ds={n:0 for n in r.names}
    for i in range(7):
        ds['p'+str(i)]=-1-i
        ds['t'+str(i)]=2-i
    ds.update(K=4,r=-4,X=-1)
    rs,vs,cs,ps={},{},{},{}
    for k,f in original.items():
        if k.startswith('R') and k not in ('R40','R42'):continue
        for n,i in zip(r.names,f.degrees()):
            if i and n.startswith('t'):assert n=='t0'
        rs[k]=r.sub(f,H40=0,H50=0,t0=t+iv/2)
        a=r.sub(rs[k],**vs)
        cs[k],vs[k]=divmod(a,K*iv-1)
        ps[k]=split(vs[k],ds)
        ds[k]=max(ps[k])
        if not k.startswith('R'):
            vs['D'+k]=r.D(vs[k])
            ds['D'+k]=ds[k]-1
    assert ds['R40']==2 and ds['R42']==4
    req={'R40':2,'R42':4}
    used=defaultdict(set)
    for k in reversed(list(rs)):
        if k not in req:continue
        for m,c in rs[k].terms():
            high=sum(ds[n]*i for n,i in sparse(m))
            for n,i in sparse(m):
                a=n.removeprefix('D')
                if a not in rs:continue
                used[a].add(n)
                p=ds[a]-max(0,high-req[k])
                req[a]=min(req.get(a,p),p)
    return ds,rs,vs,cs,ps,req,used
ds,rs,vs,cs,ps,req,used=project0()
for k in req:
    ps[k]={i:f for i,f in ps[k].items() if i>=req[k]}

def name(k,i):
    return 'piece'+k+('_m'+str(-i) if i<0 else '_'+str(i))
def indexcap(i):
    return ('m'+str(-i)) if i<0 else str(i)
def smooth(n):return jet(n).replace('z.T','z.adjust')

def levels(k):
    a=k.removeprefix('D')
    if a not in ps:return [ds[k]]
    return [j-int(a!=k) for j in ps[a]]
def deriv(k):
    a=k.removeprefix('D')
    return int(k!=a)
def epart(k,j):
    n=deriv(k)
    z=name(k[n:],j+n)+' z'
    return ('z.D ('+z+')') if n else z
def hpart(k,i):
    n=deriv(k)
    z='d.bound'+name(k[n:],i+n)
    return '('+z+'.diff d)' if n else z
def source(k):
    return [n for n,i in zip(r.names,rs[k].degrees()) if i and n.removeprefix('D') in rs]
def mixterm(m,c):
    coef=[]
    tags=[]
    for n,i in sparse(m):
        if n in rs or n.removeprefix('D') in rs:tags.extend([n]*i)
        elif n in ('K','r','X','p0','t0'):tags.extend([n]*i)
        else:coef.append('z.c.'+con(n)+(f' ^ {i}' if i>1 else ''))
    if c!=1 or not coef:coef.insert(0,'('+str(c)+')')
    real='('+' * '.join(coef)+')'
    tags.sort(key=lambda k:len(levels(k)))
    return real,tags


def fold(seq,sep):
    # agree with ssum
    if len(seq)==1:return seq[0]
    if len(seq)<=4:return sep(fold(seq[:-1],sep),seq[-1])
    n=len(seq)//2
    return sep(fold(seq[:n],sep),fold(seq[n:],sep))
def mul(seq):return fold(seq,lambda a,b:'('+a+'.mul '+b+')')
def wt(k):
    return '(d.wC '+k+')' if k.startswith('(') else ('(d.w'+k[1:]+'.diff d)' if deriv(k) else 'd.w'+k)
def total(k):return 0 if k.startswith('(') else ds[k]
# Record which bounds the trim proofs use. A product can use either
# a bound on a whole row or bounds on individual homogeneous pieces.
caps=defaultdict(set)
whole_bounds=set()
piece_bounds=set()
def product_bound(tags):
    whole_bounds.update(n.removeprefix('D') for n in tags if n.removeprefix('D') in rs)
    return mul([wt(n) for n in tags])
def cutname(k,c):
    return 'trim'+k+'_'+indexcap(c)
def trim(tags,c):
    high=sum(total(n) for n in tags)
    if high<c:
        return '('+product_bound(tags)+'.drop ('+str(c)+') (by decide))'
    k=tags[0]
    rest=tags[1:]
    h=total(k)
    if k.startswith('(') or k.removeprefix('D') not in rs:
        if not rest:return '('+wt(k)+'.keep ('+str(c)+'))'
        return '('+trim(rest,c-h)+'.left '+wt(k)+')'
    low=c-high+h
    n=deriv(k)
    assert low+n>=req[k[n:]]
    caps[k].add(low)
    call='d.'+cutname(k,low)
    if not rest:return call
    opts=[j for j in levels(k) if j>=low]
    piece_bounds.update(name(k[n:],j+n) for j in opts)
    blocks=['(('+trim(rest,c-j)+'.left '+hpart(k,j)+').weaken ('+str(c)+') (by decide))' for j in opts]
    return '('+call+'.expandAt '+product_bound(rest)+' ('+str(c)+') (by decide) '+fold(blocks,lambda a,b:'(Trim.split '+a+' '+b+')')+')'
proofs={}
for k in req:
    proofs[k]=add(['('+trim([v]+n,req[k])+'.weaken ('+str(req[k])+') (by decide))' for m,c in rs[k].terms() for v,n in [mixterm(m,c)]])

defs={k:['Jet.'+k] for k in req}

pre="""variable {J : F}

namespace Survey
variable (d : Survey z s J Y)
include d

"""
def inpDefs(k):
    inp,pr,names=defaultdict(list),defaultdict(list),defaultdict(set)
    for m,c in rs[k].terms():
        real,tags=mixterm(m,c)
        high=sum(ds[n] for n in tags)
        if high<req[k]:continue
        choices=[[(ds[n],smooth(n),wt(n),None)] if n.removeprefix('D') not in rs else
            [(a,epart(n,a),hpart(n,a),name(n[deriv(n):],a+deriv(n))) for a in levels(n)
              if ds[n]-a<=high-req[k]] for n in tags]
        for w in product(*choices):
            g=sum(j for j,*_ in w)
            if g<req[k]:continue
            inp[g].append('algebraMap ℝ F '+real+''.join(' * '+e for _,e,_,_ in w))
            pr[g].append(fold([wt(real)]+[v for _,_,v,_ in w],lambda a,b:'('+a+'.mul '+b+')') if len(w)<=3 else
              leftmul([wt(real)]+[v for _,_,v,_ in w]))
            names[g].update(z for _,_,_,z in w if z)
    return inp,pr,names
def leftmul(ts):
    a=ts[0]
    for t in ts[1:]:a='('+a+'.mul '+t+')'
    return a

def prove(k):
    inp,pr,ns=inpDefs(k)
    # A full weight estimate needs every piece. Relaxing to a higher
    # cutoff needs only the pieces discarded by that cut.
    for j in ps[k]:
        if k in whole_bounds or any(j<c+deriv(n) for n in used[k] for c in caps[n]):
            piece_bounds.add(name(k,j))
    cs0=split(cs[k],ds)
    s=pre
    for j,y in ps[k].items():
        if len(y)>150:s+='set_option maxRecDepth 16384 in\n'
        if len(y)>64:s+=beat(32 if k in ('R40','R42') else 3,'elaborate the projected polynomial with its scalar coefficients')
        s+=f"""def {name(k,j)} (z : Jet F) : F := {poly(r,y,smooth,'F')}

"""
    def tag(j):return 'terms'+k+'_'+indexcap(j)
    rules=md+['d.adjusted' if n=='h.dX' else n.replace('h.','d.data.flow.') for n in dd]
    for j in sorted(inp,reverse=True):
        f=ps[k].get(j)
        co=cs0.get(j)
        n=tag(j)
        t=name(k,j)
        names=sorted(ns[j])+[n]+([t] if f else [])
        sz=len(inp[j])+len(f or [])+len(co or [])
        eq='linear_combination ('+poly(r,co,smooth,'F')+')*d.data.flow.unit' if co else 'all_goals ring'
        if len(inp[j])>150:s+='set_option maxRecDepth 16384 in\n'
        if len(inp[j])>64:s+=beat(2,'elaborate the sum of recurrence products')
        s+=f"""def {n} (z : Jet F) : F := {ssum(inp[j])}

set_option maxRecDepth 16384 in
{beat(max(3,sz//10+3),'collect this weight after the unit and derivative identities')}theorem eq_{n} :
    {n} z = {t+' z' if f else '0'} := by
  simp only [{','.join(names+rules)}]
  {eq}

"""
        if f and t in piece_bounds:
            piece_bounds.update(ns[j])
            s+=f"""{beat(max(2,len(pr[j])//12),'propagate bounds for the retained homogeneous products')}theorem bound{t} :
    Weight z s J ({j}) ({t} z) := by
  rw [← d.eq_{n}]
  exact {add(['('+b+'.lift ('+str(j)+') (by decide))' for b in pr[j]])}

"""
    inp0=ssum([tag(j)+' z' for j in sorted(inp,reverse=True)])
    out=ssum([epart(k,j) for j in ps[k]])
    unfold=','.join(tag(j) for j in sorted(inp,reverse=True))
    eqs=','.join('d.eq_'+tag(j) for j in sorted(inp,reverse=True))
    opt=max(4,(sum(len(a) for a in inp.values())+len(rs[k]))//16+4)
    s+=f"""set_option maxRecDepth 16384 in
{beat(opt,'collect retained products by weight and estimate the original recurrence')}theorem main{k} :
    Trim z s J ({req[k]}) z.{k} ({out}) := by
  have p := {proofs[k]}
  apply p.change
  · simp only [{','.join(defs[k]+['d.h4','d.h5','d.reassemble']+md)}]
    all_goals ring
  trans {inp0}
  · unfold {unfold.replace(',',' ')}
    all_goals ring
  simp only [{eqs},zero_add,add_zero]
  all_goals ring

"""
    if k[0]=='R':return s+'end Survey\n'
    high=ds[k]
    if k in whole_bounds:
        s+=f"""theorem w{k} : Weight z s J ({high}) z.{k} :=
  d.main{k}.total {add(['('+hpart(k,j)+'.lift ('+str(high)+') (by decide))' for j in ps[k]])} (by decide)

"""
    for n in sorted(used[k]):
        flag=deriv(n)
        for c in sorted(caps[n]):
            low=c+flag
            remain=[i for i in ps[k] if i>=low]
            extra=[i for i in ps[k] if i<low]
            out=ssum([epart(n,j-flag) for j in remain])
            h='d.main'+k
            if extra:
                proof=add(['('+hpart(k,j)+'.lift ('+str(low)+' - 1) (by decide))' for j in extra])
                h+=' .relax ('+str(low)+') (by decide) '+proof+' (u := '+ssum([epart(k,j) for j in remain])+') (by ring)'
            elif low!=req[k]:
                h+=' .weaken ('+str(low)+') (by decide)'
            h=h.replace(' .','.')
            if flag:
                code='by\n  have t := ('+h+').diff d\n  simpa only [d.data.flow.der.add] using t.weaken ('+str(c)+') (by decide)'
            else:code=h
            s+=f"""theorem {cutname(n,c)} : Trim z s J ({c}) ({smooth(n)}) ({out}) :=
  {code}

"""
    return s+'end Survey\n'

def build():
    # Propagate demand for product bounds back to earlier disk degrees.
    texts={k:prove(k) for k in reversed(rs) if k in req}
    prev='Budget'
    for k in rs:
        if k not in req:continue
        tag='Slice'+k
        emit(tag,prev,'Keep exactly the required homogeneous parts of '+k+'.',texts[k])
        prev=tag
