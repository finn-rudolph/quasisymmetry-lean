from output import OUT
from fast_higher import a,B,b,names,slot,out,low,solv,g
from late import bal, const, fmt, raw, power, file, maps
from collections import defaultdict
import sys

def var(n):
    if n in ('t','Z','R','H'):return {'t':'w.u.coeff 1','Z':'w.v.coeff 2','R':'w.u.coeff 3','H':'w.u.coeff 4'}[n]
    x='w.'+n[0]+'.coeff '+n[1]
    for _ in n[2:]:x='w.L ('+x+')'
    return x

def render(f):
    m=defaultdict(dict)
    for u,k in f.terms():
        v=list(u)
        for i in (0,1,2,3):v[i]=0
        for i in range(len(a.names),len(v)):v[i]=0
        m[tuple(x-y for x,y in zip(u,v))][tuple(v[:len(a.names)])]=k
    return bal([' * '.join([const(a.ctx.from_dict(q))]+[power(var(n),i)
            for n,i in zip(B.names,u) if i]) for u,q in m.items()])

def vars():
    return '''open QS.ParticularAlg.Fast

variable [CharZero F] [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  {w : Frame F} {c : Profile}

'''
indices=[(k,n,i) for i in range(4,9) for k,n in zip(('Ric','Q','C'),'xvu') if i<8 or n!='u']
# Keep the full input table. At order seven only the angular solution
# enters the later solves and residuals.
solves=[(k,n,i) for k,n,i in indices if i!=7 or n=='u']
extra=[('N',4),('M',5),('M',6),('N',6),('M',7),('M',9)]
def source():
    inputs=vars()
    for k,i in [(k,i) for k,n,i in indices]+extra:
        inputs+=f'def moment{k}{i} (w : Frame F) (c : Profile) : F :=\n    {render(out[k][i])}\n\n'
    s=vars()+'''set_option maxHeartbeats 4000000 in -- assemble the finite coefficient table
/-- The remaining nontrivial rows in the Taylor table. The row name
is followed by the index after multiplying the arclength equations
by z², z⁴, z⁵, z⁵, z⁷ for Riccati, Q, C, M, N. -/
structure Moments (w : Frame F) (c : Profile) : Prop where
'''
    for k,i in [(k,i) for k,n,i in indices]+extra:
        s+=f'  {k}{i} : moment{k}{i} w c = 0\n'
    file('Moments','Coefficients',s+'\n')
    s=inputs+'\nnamespace Values\n\n\n'
    for k,n,i in solves:
        if n=='u' and i==4:continue
        key=slot(n,i)
        s+=f'def {key} (w : Frame F) (c : Profile) : F :=\n    {render(solv[key])}\n\n'
    file('Coefficients','Book Shift',s+'end Values\n\n')

def context():
    return vars()+'''namespace Moments

variable (m : Moments w c) (s : Initial w c)
include m s

'''
def solve():
    s=context()
    done={}
    slog='''map_add,map_neg,map_sub,map_zero,log_real w.L,w.L.leibniz,w.L.leibniz_pow,
      w.L.map_intCast,w.L.map_natCast,log_num w.L,w.L.map_one_eq_zero,
      nsmul_eq_mul,smul_eq_mul,zero_mul,mul_zero,zero_add,add_zero,smul_zero,
      Nat.reduceSub,pow_zero,pow_one,mul_one,one_mul,neg_zero,w.first.2.2,s.v₂,s.u₃'''
    def deps(f):
        used=[nm for nm,v in zip(B.names,f.degrees()) if v>0]
        ds=sorted(set(n.rstrip('L') for n in used if n in names))
        if 'H' in used:ds.append('u4')
        return [n for n in ds if n in done]
    for k,n,i in solves:
        key=n+str(i)
        if i==4 and n=='u':
            q='w.L (w.u.coeff 4) = 0'
            app='  apply solve_four (w.nil 4).2.2\n'
            ds=''
        else:
            q=f'w.{n}.coeff {i} = Values.{key} w c'
            index={'x':'.1','v':'.2.1','u':'.2.2'}[n]
            app=f'  refine solve_{n} (w.nil {i}){index} (three_logs ?_) (by decide : {4 if n=="u" else 3} < ({i}:ℤ)) ?_\n'
            ds='Values.'+key+','
            cl='m.u4 s,' if 'u4' in done else ''
            app+=f'  · simp only [{cl}{ds}{slog}]\n'
        for nm in deps(out[k][i]):
            ds+=done[nm]+','
        scale={'x':'-e','v':'3*e/8','u':'e'}[n]
        s+=f'''set_option maxHeartbeats 3000000 in -- substitute previously determined slots
theorem {key} : {q} := by
{app}  have e := m.{k}{i}
  unfold moment{k}{i} at e
  simp only [{ds}shift,{slog}] at e ⊢
  simp only [defect,{maps},Int.cast_sub,Int.cast_one,Int.cast_ofNat,
    Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] at e ⊢
  linear_combination {scale}

'''
        done[key]='m.'+key+' s'+('' if key=='u4' else ',Values.'+key)
    file('Solve','Moments Resonance',s+'end Moments\n\n')
    s=context()
    for k,i in extra:
        f=out[k][i]
        ds=','.join(done[nm] for nm in deps(f))
        tag=k.lower()+str(i)
        if tag=='m9':
            hyp=' (hh : defect c = 0)'
            hh='  have hq : c.higher 2 2 = (4-9*profile c)/8 := by unfold defect at hh; linarith\n'
            df='defect,hq,'
        else:
            hyp=hh=''
            df='defect,'
        sig=tag+' c '+' '.join('('+var(n)+')' for n,j in zip(a.names[:4],b[tag].degrees()) if j>0)
        s+=f'''set_option maxHeartbeats 6000000 in -- collect the solved residual at this order
theorem {tag}_eq{hyp} : {sig} = 0 := by
{hh}  have e := m.{k}{i}
  unfold moment{k}{i} at e
  simp only [{ds},{slog}] at e
  simp only [{tag},{df}{maps},Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero] at e ⊢
  linear_combination e

'''
    file('Residuals','Solve',s+'end Moments\n\n')
source()
solve()
