"""Differential multipliers for the four corrected V rows.
Normalize every derivative before forming linear combinations.
All comparisons use the centered transverse gauge and retain H40."""
from gen import Disk, emit, simp
from reduce import defin, poly, unfold, vs, dd
from flint import fmpq_mpoly
from pathlib import Path
import json

def identities():
    # The differential multipliers are the small input, in V coordinates.
    # Construct every row from the disk, in triangular order. Keep the
    # derivative bounds here explicit, as in Flow.correct.
    r=Disk('V',4,'c30 c21 c12 I4 e31 e13 e22 j4',bc=1)
    r.run()
    rows={'vR'+k:r.sub(r.rows[int(k[0]),int(k[1])],d=0,H31=0)
          for k in ('20','32','30','43')}
    terms=json.loads(Path(__file__).with_name('multipliers.json').read_text())
    rel={}
    for k,order in [('Q',3),('C',1),('M',1),('N',0)]:
        rel[k]={tag:fmpq_mpoly(f,r.ctx) for tag,f in terms[k].items()}
        rows[k]=r.red(sum(f*rows[tag] for tag,f in rel[k].items()))
        for i in range(order):
            rows[k+'d'*(i+1)]=r.D(rows[k+'d'*i])
    r.rules=[]
    return r,rows,rel

def cofactor(k,r,p):
    q,rem=divmod(p,r.K*r.r-1)
    assert not rem
    if not q:return '', '  ring\n\n'
    if len(q)<40:
        return '', '  linear_combination ('+poly(r,q)+') * h.unit\n\n'
    name='co'+k
    txt=defin(name,r,q)
    return txt,'  linear_combination (norm := (simp only ['+', '.join(unfold(name))+']; ring1)) z.'+name+' * h.unit\n\n'

def identity(r,rows,k,terms):
    co,proof=cofactor(k,r,sum(x*rows[tag] for tag,x in terms.items())-rows[k])
    t=co
    equation=' +\n      '.join('('+poly(r,x)+') * z.'+tag for tag,x in terms.items())
    t+=f"""set_option maxRecDepth 8192 in
set_option maxHeartbeats 180000000 in -- collect the differential combination over K r = 1
theorem Flow.identity_{k} (h : Flow z) :
    {equation} = z.{k} := by
"""
    t+=simp(unfold(k)+sum((unfold(key) for key in terms),[]))
    t+=proof
    return t

def diff(r,rows,k):
    s=k[:-1]
    t=defin(k,r,rows[k])
    co,proof=cofactor(k,r,r.D(rows[s])-rows[k])
    t+=co
    t+=f"""set_option maxRecDepth 8192 in
set_option maxHeartbeats 180000000 in -- take a jet derivative with the transverse rates
theorem Flow.diff_{s} (h : Flow z) : z.D z.{s} = z.{k} := by
"""
    t+=simp(unfold(k)+unfold(s)+dd)
    t+=proof
    return t

if __name__=='__main__':
    r,rows,rel=identities()
    for k,terms in rel.items():
        for tag in list(terms):
            if not terms[tag]:del terms[tag]
        print(k,len(rows[k]),{s:str(v) if len(v)<10 else len(v) for s,v in terms.items()})
    # Users of the four rows need no triangular solves or cofactors.
    emit('Equations','Flow','The four corrected jet polynomials.',
         vs+''.join(defin(k,r,rows[k]) for k in 'QCMN'))
    for k,deps,derivs in [('Q','Equations Low',['Qd','Qdd','Qddd']),('C','Q Mid',['Cd']),
                          ('M','C',['Md']),('N','M RawR43',[])]:
        emit(k,deps,'Corrected '+k+' by differential subtraction.',
             vs+identity(r,rows,k,rel[k])+''.join(diff(r,rows,t) for t in derivs))
