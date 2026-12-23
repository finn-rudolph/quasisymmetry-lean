"""Leading Q,C for T at twice the weight, and C,N at weight one.
Use the same representation of the scaled jet for either weighting.
The integer polynomials can be specialized through any ring map."""
from signjets import *
def weight(n,j):
    if n=='X':return 1
    if n[0] in 'pt':return int(n[1:])+(1 if n[0]=='p' else j)
    return 0

def norm(k,j):
    den=lcm(*(int(c.q) for _,c in rows[k].terms()))
    def wt(m):return sum(weight(n,j)*d for n,d in zip(r.names,m))
    w=max(wt(m) for m,c in rows[k].terms())
    out=s.zero
    for m,c in rows[k].terms():
        term=E**(w-wt(m))*den*c
        for n,d in zip(r.names,m):
            if d:term*=s.g['Z' if n=='X' else n]**d
        out+=term
    return den,w,out

def build(k,j,prev):
    den,w,out=norm(k,j)
    tag='weight'+k+str(j)
    print(tag,'denominator',den,'weight',w,'terms',len(out))
    t=generic+pdef(tag,out)+vs+f'''
set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in -- clear the jet scaling and collect the whole row
theorem Jet.{tag}_eq (z : Jet F) (H : F) :
    {tag} z.params (z.weighted H {j}) = {den}*H^{w}*z.{k} := by
'''+simp([tag]+unfold(k)+['Jet.weighted','Jet.params',"Function.iterate_succ_apply'",'Function.iterate_zero_apply','Nat.reduceAdd'])+'  ring\n\n'
    emit('Weight'+k+str(j),prev,'Homogenize '+k+' with spin weight '+str(j)+'.',t)

if __name__=='__main__':
    build('Q',2,'Weighted Equations')
    build('C',2,'WeightQ2')
    build('C',1,'WeightC2')
    build('N',1,'WeightC1')
