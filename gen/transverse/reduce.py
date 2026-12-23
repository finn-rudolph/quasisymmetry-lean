"""Expand the triangular solves in a field, imposing the two rates and
K r = 1. Each step records the cofactor of that unit identity. The generated
Lean proof takes the disk equations through the checked jet comparison."""
from gen import steps, emit, simp, balanced, con, env, degree, Disk, power, poly as polynomial
from flint import fmpq

def evaluate():
    r,rows=steps()
    # d.D reduces mod K r - 1. Take unreduced derivatives here, since the
    # cofactor in Lean must include reductions in the differentiated terms.
    value={}
    cof={}
    for k,f in rows.items():
        a=r.sub(f,**value)
        cof[k],value[k]=divmod(a,r.K*r.r-1)
        if k[0]!='R':value['D'+k]=r.D(value[k])
    return r,rows,value,cof

def jet(s):
    if s[0] in 'pt' and s[1:].isdigit():
        base='z.'+('p' if s[0]=='p' else 'T')
        for _ in range(int(s[1:])):
            base='z.D ('+base+')'
        return base
    if s in ('K','r','X'):return 'z.'+s
    if s[0] in 'WNLfR':return 'z.'+s
    if s.startswith('D'):return 'z.D ('+jet(s[1:])+')'
    return 'algebraMap ℝ F (z.c.'+con(s)+')'

def poly(r,f,nm=jet,ring=None):
    return polynomial(r,f,nm,ring)

vs="""open QS.MomentField

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

"""
flow="""structure Flow (z : Jet F) : Prop extends Rates z where
  der : IsRealDeriv z.D

"""
md='map_add map_sub map_mul map_div₀ map_neg map_pow map_ofNat map_one map_zero'.split()
dd='''h.der.mul h.der.add h.der.neg h.der.sub h.der.const h.der.zero h.der.one h.der.div_ofNat
 h.der.ofNat h.der.pow Nat.reduceAdd Nat.reduceSub Nat.cast_ofNat Nat.cast_one Nat.cast_zero
 zero_mul mul_zero zero_add add_zero pow_zero pow_one h.dX h.dK h.dr'''.split()
def unfold(k):
    return ['Jet.' + k]

def defin(k,r,f,fn=jet):
    # Pending metavariable synthesis exhausted 30M on vN31, coN31 and coN22.
    # The downstream L22 and R43 expansions have comparable monomial counts.
    opt=''
    if k in ('vN31','coN31','coN22','vL22','vR43','coR43'):
        opt='set_option maxHeartbeats 350000000 in -- resolve numerals and powers in the complete fourth-order expansion\n'
    return opt+f'def Jet.{k} (z : Jet F) : F :=\n    '+poly(r,f,fn,'F')+'\n\n'

def proof(k,r,rows,value,cof):
    deps=sorted({n.removeprefix('D') for n,e in zip(r.names,rows[k].degrees())
                   if e>0 and n.removeprefix('D') in rows})
    t=defin('v'+k,r,value[k])
    if cof[k]:
        t+=defin('co'+k,r,cof[k])
    t+=f"""set_option maxRecDepth 8192 in
set_option maxHeartbeats {2000000 if degree(k)==2 else 30000000 if degree(k)==3 else 350000000} in -- differentiate the previous solves and collect over the unit relation
theorem Flow.val_{k} (h : Flow z) : z.{k} = z.v{k} := by
"""
    t+=simp(unfold(k)+unfold('v'+k)+['h.val_'+n for n in deps]+sum((unfold('v'+n) for n in deps),[])+md+dd)
    if cof[k]:
        t+='  linear_combination (norm := (simp only ['+', '.join(unfold('co'+k))+']; ring1)) z.co'+k+' * h.unit\n\n'
    else:t+='  try ring\n\n'
    return t

if __name__=='__main__':
    data=evaluate()
    r,rows,value,cof=data
    for k in rows:
        print(k,len(rows[k]),len(value[k]),len(cof[k]))
    emit('Flow','Two QS.Lib.MomentFieldDeriv','The derivation on a transverse jet.',vs+flow)
    prev='Flow'
    # The other two fourth-order rows are used directly by the bounded
    # projection. Only expand the dependency closure of R43 here.
    need={'R43','R30','R32','R20'}
    for k in reversed(rows):
        if k in need:
            need.update(n.removeprefix('D') for n,e in zip(r.names,rows[k].degrees())
                        if e>0 and n.removeprefix('D') in rows)
    for name,m,tags,extra in [
        ('Low',2,'WNLfR',''), ('Mid',3,'WNLfR',' ThreeRows'),
        ('RawTangent',4,'W',' FourRows'), ('RawNormal',4,'N',''),
        ('RawArea',4,'L',''), ('RawR43',4,'R','')]:
        body=vs+''.join(proof(k,*data) for k in rows
                        if k in need and degree(k)==m and k[0] in tags)
        emit(name,prev+extra,'Degree '+str(m)+' in the field with K r = 1.',body)
        prev=name
