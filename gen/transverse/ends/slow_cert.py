"""Differentiated reduction for KT=1. Run via rows.py slowproof."""
from __main__ import Row, emit, beat, slow_nm, ssum, poly, r, g, groups
import reduce
from collections import defaultdict

def expr(f):
    return poly(r,f,slow_nm,'F') if f else '0'

def parts(name,f):
    assert f
    return f'def {name} (z : Jet F) (I : F) : F :=\n    '+expr(f)+'\n\n',name

def collect(f,R):
    a,f=divmod(f,R.rules[0])
    b,f=divmod(f,R.rules[1])
    return a,b,f

def correction(a,b,h='h'):
    return (' + ('+expr(a)+')*'+h+'.unit' if a else '')+(' + ('+expr(b)+')*im' if b else '')

def derivatives(R,G,F):
    # F[i] - t_i is the (i-1)st derivative of -I K Q/12.
    old='layerSlowQ,'+','.join('layerSlowQ'+str(i) for i in range(len(groups(G['Q']))))
    simp=[u for u in reduce.dd if u not in ["h.dX","h.dK","h.dr"]]+[
          'h.der.deriv_eq_zero_of_sq_eq_neg_one im','h.toFlow.dSlowS im','h.toFlow.dSlowK','h.toFlow.dSlowr']
    for i in range(1,5):
        name='slowDiff'+str(i)
        f=F[i]-g['t'+str(i)]
        body,names=parts(name,f)
        if i==1:
            a,b,v=collect(f+g['s']*g['K']*G['Q']/12,R)
            assert not v
            pr=f"""  have e : slowDiff1 z I + I*z.K*layerSlowQ z I/24 = 0 := by
    simp only [{names},{old}]
    linear_combination 0*im{correction(a,b)}
  rw [vanish_layerSlowQ h im] at e
  simpa using e"""
        else:
            prv='slowDiff'+str(i-1)
            pr=f"""  have e : z.D ({prv} z I) = {name} z I := by
    simp only [{names},{old},{','.join(simp)},Function.iterate_succ_apply',Function.iterate_zero_apply]
    ring
  rw [← e,vanish_{prv} h im,h.der.zero]"""
        body+='set_option maxRecDepth 8192 in\n'+beat(24,'differentiate the triangular substitution')+f"""theorem vanish_{name} (h : Correct z) (im : I^2 = -1) : {name} z I = 0 := by
{pr}

"""
        emit('SlowDiff'+str(i),('SlowDiff'+str(i-1) if i>1 else 'SlowEqQ'),'Derivatives of the rule for DV.',body)
        old=names

def raw(k,d,R):
    row=Row(k,'S')
    kill=k=='M'
    ex=' (li : z.c.I = 0) (lj : z.c.j = 0)' if kill else ''
    simp=',li,lj,map_zero,mul_zero,zero_mul,add_zero,zero_add,zero_pow,Nat.ofNat_pos' if kill else ''
    # Take the entire signed row through the change of variables.
    original=sum(p for _,p in row.gs)
    if kill:original=r.sub(original,I=0,j=0)
    transformed=original.compose(*[d.get(n,x) for n,x in g.items()])
    a,b,t=collect(transformed,R)
    nm='slowRaw'+k
    body,names=parts(nm,t)
    simpjet='h.toFlow.slowX I,'+','.join('h.toFlow.slow'+n+' im' for n in d if n!='X' and int(n[1:])<5)
    layers=','.join(row.n+str(i) for i in range(len(row.gs)))
    body+=beat(180,'substitute the shifted jets in the complete signed row')+f'''theorem vanish_{nm} (h : Correct z) (im : I^2 = -1){ex} :
    {nm} z I = 0 := by
  rw [← vanish_layerS{k} h.toFlow im h.{k}]
  simp only [{names},{row.n},{layers}{simp}]
  conv_rhs => simp only [{simpjet}]
  symm
  linear_combination 0*im{correction(a,b)}

'''
    emit('SlowRaw'+k,'SlowJets LayersS'+k,'The signed row in shifted coordinates.',body)
    return names,t

def prove(k,f,d,R,G,F,mult,row):
    if k=='Q':
        derivatives(R,G,F)
        return
    # Build the unreduced equations once and collect their normal forms.
    key='slowRaw'+k
    names,f0=raw(k,d,R)
    RAW[k]=names,f0
    if k=='M':
        names+=','+RAW['C'][0]
        f0=r.sub(f0-3*g['r']**2*RAW['C'][1],I=0,j=0)
    assert R.red(f0)==(G[k] if k=='C' else r.sub(G[k],I=0,j=0))
    assemble(k,f,R,F,mult,row,names,f0)
RAW={}


def assemble(k,f,R,F,mult,row,names,f0):
    kill=k=="M"
    ex=" (li : z.c.I = 0) (lj : z.c.j = 0)" if kill else ""
    simp=",li,lj,map_zero,mul_zero,zero_mul,add_zero,zero_add,zero_pow,Nat.ofNat_pos" if kill else ""
    facts=f"(vanish_slowRaw{k} h im"+(" li lj)" if kill else ")")
    rhs=f"slowRaw{k} z I"
    if kill:
        facts+=' - 3*z.r^2*(vanish_slowRawC h im)'
        rhs+=' - 3*z.r^2*slowRawC z I'
    rem=f0
    for i,v in mult.items():
        u=F[i]-g['t'+str(i)]
        names+=','+parts('slowDiff'+str(i),u)[1]
        if kill:u=r.sub(u,I=0,j=0)
        rem+=v*u
        facts+=' + ('+expr(v)+')*(vanish_slowDiff'+str(i)+' h im)'
        rhs+=' + ('+expr(v)+')*slowDiff'+str(i)+' z I'
    a,b,t=collect(row.den*(f-rem),R)
    assert not t
    cofs=[]
    cofac=''
    for v,lemma,key in [(a,'h.unit','K'),(b,'im','I')]:
        if v:
            nm='cofSlow'+k+key
            s,p=parts(nm,v)
            cofs.append(s)
            names+=','+p
            cofac+=' + ('+expr(v)+')*'+lemma
    # Keep large cofactors as short named blocks in the statement.
    E=''.join(' + cofSlow'+k+key+' z I*'+l for v,key,l in [(a,'K','(z.K*z.r-1)'),(b,'I','(I^2+1)')] if v)
    simpnames=row.n+','+','.join(row.n+str(i) for i in range(len(row.gs)))+','+names
    body=''.join(cofs)+f"""set_option maxRecDepth 16384 in
{beat(55 if k=="C" else 90,'expand the exact differential multipliers and combine the K and I cofactors')}private theorem reduceSlow{k}{ex} (zI : I = I) :
    {row.n} z I = {row.den}*({rhs}){E} := by
  simp only [{simpnames}{simp}]
  ring

set_option maxRecDepth 8192 in
{beat(3,'collect the derivative multiples')}theorem vanish_{row.n} (h : Correct z) (im : I^2 = -1){ex} :
    {row.n} z I = 0 := by
  rw [reduceSlow{k}{' li lj' if kill else ''} rfl]
  linear_combination {row.den}*({facts}) + (cofSlow{k}K z I)*h.unit + (cofSlow{k}I z I)*im

"""
    emit('SlowEq'+k,'SlowParts'+k+' SlowRaw'+k+(' SlowRawC' if kill else '')+' SlowDiff'+str(max(mult)),
        'The full triangular reduction against the signed rows.',body)
