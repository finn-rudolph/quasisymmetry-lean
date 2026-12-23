"""Membership in the seven-generator field after separating the high jets."""
from reduce import vs,jet,poly,defin,unfold
from correct import identities
from gen import emit,balanced,simp
r,rows,rel=identities()

def fold(op,items):
    out=items[0]
    for x in items[1:]:out=f'({op} {out} {x})'
    return out
def balmem(xs):
    if len(xs)<=4:return fold('S.add_mem',xs)
    j=len(xs)//2
    def layer(ys):
        return ys if len(ys)<=4 else ['\n      '+balmem(ys)]
    return fold('S.add_mem',layer(xs[:j])+layer(xs[j:]))
def mem(m,c):
    ls=[]
    def nat(i):return 'S.one_mem' if i==1 else '(ofNat_mem S '+str(i)+')'
    if c!=1:
        e=nat(abs(c.p))
        if c<0:e='(S.neg_mem '+e+')'
        if c.q!=1:e='(S.div_mem '+e+' '+nat(c.q)+')'
        ls.append(e)
    for n,i in zip(r.names,m):
        if i:
            h='h'+n if n in ('K','r','X') or n[0] in 'pt' else '(S.algebraMap_mem _)'
            if i>1:h='(pow_mem '+h+' '+str(i)+')'
            ls.append(h)
    return fold('S.mul_mem',ls) if ls else 'S.one_mem'
t=vs
p,t0,p2,t2,p3,t3=r.get('p0 t0 p2 t2 p3 t3')
for k,lead in [('Q',(p*p2+t0*t2)*8/3),('C',t0*p3-p*t3)]:
    f=rows[k]-lead
    name='low'+k
    t+=defin(name,r,f)
    t+=f'''set_option maxHeartbeats 3000000 in -- split off the leading arclength derivatives
theorem Jet.top{k} (z : Jet F) : z.{k} = z.{name} + ({poly(r,lead)}) := by
'''+simp(unfold(k)+unfold(name))+'  ring\n\n'
    args=['K','r','X','p0','t0','p1','t1']+(['p2','t2'] if k=='C' else [])
    bindings='\n    '.join(f'(h{n} : {jet(n)} ∈ S)' for n in args)
    t+=f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in -- verify membership one monomial at a time
theorem Jet.mem_{name} (S : IntermediateField ℝ F)
    {bindings} : z.{name} ∈ S := by
'''
    terms=[mem(m,c) for m,c in f.terms()]
    t+=simp(unfold(name))+'  exact '+balmem(terms)+'\n\n'
t='\n'.join(line.rstrip() for line in t.split('\n'))
emit('Polar','Equations System','Leading derivatives in Q and C and their lower jet fields.',t)
