"""Gauge V coefficient proofs from the disk recurrence."""
from textwrap import fill
from output import write
from disk import Disk

head = """module

{imp}
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! {about}
The identities are proved here against
the moving-coordinate recurrence. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.Pressure QS.RankOne QS.RankDisk QS.RankRows

noncomputable section

-- The same lists compute all slots, including zero coefficients.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

"""
end = 'end\n\nend QS.RankTransverse.V\n'
def emit(name, prev, about, body):
    imports = '\n'.join('public import ' + (s if s.startswith('QS.') else 'QS.Proofs.TransverseInv'+s)
                        for s in prev.split())
    write('Inv'+name, head.format(imp=imports,about=about) + body + end)

def pairs(n):
    return ((n-j,j) for j in range(n+1))

def below(n):
    return (ij for m in range(n+1) for ij in pairs(m))

def con(s):
    return s.replace('P1','P₁').replace('A1','A₁') if not s.startswith('H') else 'higher '+s[1]+' '+s[2]

def balanced(ts):
    if not ts: return '0'
    if len(ts)<=4: return ' + '.join(ts)
    h=len(ts)//2
    return '('+balanced(ts[:h])+'\n      + '+balanced(ts[h:])+')'

def power(e, typed=True):
    if e<=1: return ''
    return f' ^ ({e} : ℕ)' if typed else f' ^ {e}'

def poly(r,f,var,ring=None):
    # For the long rows, give Lean the ring of the coefficient and the
    # type of the exponent at each leaf, before it elaborates the sum.
    def term(m,c):
        a=[var(n) + power(e, ring is not None) for n,e in zip(r.names,m) if e]
        if c!=1 or not a:
            coeff=str(c) if c>0 and c.q==1 else '('+str(c)+')'
            a.insert(0,f'({c} : {ring})' if ring else coeff)
        return ' * '.join(a)
    return balanced([term(m,c) for m,c in f.terms()])

ds = '''du_add du_sub du_mul du_pow du_scalar du_axial du_u du_v du_neg dv_add dv_sub dv_mul dv_pow
 dv_scalar dv_axial dv_u dv_v dv_neg du_one dv_one du_zero dv_zero du_natCast dv_natCast
 Nat.reduceSub pow_one zero_mul mul_zero zero_add add_zero sub_zero zero_sub mul_one one_mul neg_zero'''
cfr = '''cf_add cf_sub cf_neg cf_mul_00 cf_mul_10 cf_mul_01 cf_mul_20 cf_mul_11 cf_mul_02 cf_mul_30
 cf_mul_21 cf_mul_12 cf_mul_03 cf_mul_40 cf_mul_31 cf_mul_22 cf_mul_13 cf_mul_04 cf_axial cf_scalar
 cf_one cf_zero cf_u cf_v cf_natCast cf_ofNat cf_pow_two cf_pow_three cf_pow_four cf_degreePart
 const_zero_fun const_one_fun mul_zero zero_mul add_zero zero_add sub_zero zero_sub neg_zero neg_neg
 mul_one one_mul ↓reduceIte true_and and_true false_and and_false pow_zero pow_one Nat.reduceAdd'''
pi = '''Pi.add_apply Pi.sub_apply Pi.mul_apply Pi.neg_apply Pi.one_apply Pi.zero_apply Pi.natCast_apply
 Pi.ofNat_apply Pi.inv_apply Pi.div_apply Pi.pow_apply Nat.cast_ofNat Nat.cast_zero Nat.cast_one
 Nat.reduceAdd'''
def simp(rules, indent=2, dec=False, more=''):
    start = ' '*indent + 'simp' + (' (config := { decide := true })' if dec else '') + ' only ['
    return fill(start+', '.join(rules)+']'+more, width=102,
                subsequent_indent=' '*(indent+2),break_long_words=False)+'\n'

cfr=cfr.split()
pi=pi.split()
vdata=['hV.1','hV.2.1','hV.2.2.1','hV.2.2.2.1','hV.2.2.2.2.1']

def sources():
    d=Disk('V',4,bc=1)
    src=[]
    vs='variable {d : Data}\n\n'
    body=vs
    for name,exp,n in [('pot','d.potential',4),('Hu','(du d.potential)',4),
                       ('Hv','(dv d.potential)',4),('q','d.longitudinal',4),
                       ('lam','d.lambda',3)]:
        for i,j in below(n):
            m=i+j
            if name=='pot':
                f=d.H.get(m,d.zero)
            elif name in ('Hu','Hv'):
                f=d.diff(d.H.get(m+1,d.zero),'x' if name=='Hu' else 'z')
            else:
                f=(d.q if name=='q' else d.Lam)[m]
            f=d.sub(d.coeff(f,x=i,z=j),d=0,H31=0)
            st=poly(d,f,lambda s:'(-d.s l)' if s=='X' else 'd.c.'+con(s))
            if st not in ('0','1'): st='fun l => '+st
            lemma=f'src_{name}{i}{j}'
            body+=f'theorem {lemma} (hV : d.c.InV) :\n    coeff {exp} {i} {j} = {st} := by\n'
            if name not in ('q','lam'):
                if m<4 or name=='pot':
                    tag={'pot':'','Hu':'du_','Hv':'dv_'}[name]
                    body+=f'  rw [cf_{tag}potential₄ d {i} {j} (by norm_num)]\n'
                else:
                    body+='  rw [potential_eq d]\n'
                body+=simp('H₂ H₃ H₄ H₅ zero_div Finset.sum_range_succ Finset.sum_range_zero'.split()+vdata+ds.split())
                body+=simp(cfr,dec=True)
                src.append(lemma+' hV')
            else:
                body+=simp([('Data.longitudinal' if name=='q' else 'Data.lambda'),'Data.sources','Data.nextQ'])
                body+=simp(cfr+src+[f'cf_invF_{a}{b}' for a,b in below(4)],dec=True)
            body+='  try funext l\n  try '+simp(pi,indent=0)+'  try ring\n\n'
        if name=='Hv':
            emit('Source','QS.Lib.RankRowsSrc4 QS.Lib.RankDiskRiccati',
                 'The potential and both disk derivatives through degree four.',body)
            body=vs
    emit('Speed','Source','The longitudinal speed and radial multiplier.',body)

if __name__=='__main__':
    sources()

subscript=str.maketrans('12345','₁₂₃₄₅')
def sub(i):
    return str(i).translate(subscript)

def shape():
    body="""/-- The V pivot of the moving-coordinate recurrence. -/
def free (d : Data) (m : ℕ) : ℝ → ℝ := d.selectFree m (d.before m)

variable {d : Data} {J : Set ℝ}

theorem realJet_c (d : Data) (o : IsOpen J) : (realJet d o).c = d.c := rfl

theorem realJet_D (d : Data) (o : IsOpen J) :
    (realJet d o).D = QS.PressureRowModel.δ o := rfl

"""
    for m in (3,4):
        a=sub(m)
        body+=f"""def w{a} (d : Data) : Poly :=
  scalar (1 / (({m} : ℕ) : ℝ)) *
    degreePart (u * d.E₁ (d.shape {m-1}) + v * d.E₂ (d.shape {m-1})) {m}

def V{a} (d : Data) : Triple :=
  {{ d.shape {m-1} with T := (d.shape {m-1}).T - w{a} d }}

def n{a} (d : Data) : Poly := scalar (1 / 2) * degreePart (d.normResidual (V{a} d)) {m}

def Z{a} (d : Data) : Triple :=
  {{ V{a} d with N := (V{a} d).N + n{a} d }}

def l{a} (d : Data) : Poly := integralV (degreePart (d.areaResidual (Z{a} d)) ({m} - 1))

theorem cf_w{a}_of_ne {{i j : ℕ}} (h : i + j ≠ {m}) : coeff (w{a} d) i j = 0 := by
  rw [w{a}, cf_scalar_mul, cf_degreePart, ite_eq_right h, mul_zero]

theorem cf_n{a}_of_ne {{i j : ℕ}} (h : i + j ≠ {m}) : coeff (n{a} d) i j = 0 := by
  rw [n{a}, cf_scalar_mul, cf_degreePart, ite_eq_right h, mul_zero]

theorem cf_l{a}_of_ne {{i j : ℕ}} (h : i + j ≠ {m}) : coeff (l{a} d) i j = 0 := by
  rcases j with _ | j
  · exact cf_integralV_zero _ _
  · rw [l{a}, cf_integralV_succ, cf_degreePart, ite_eq_right (by omega)]
    funext l
    simp

theorem cf_l{a}_{m}0 : coeff (l{a} d) {m} 0 = 0 := cf_integralV_zero _ _

"""
    for m in (2,3,4):
        for tag,expr in [('B',f'd.before {m}'),('S',f'd.shape {m}'),('V',f'V{sub(m)} d'),('Z',f'Z{sub(m)} d')]:
            if m==2 and tag in ('V','Z'):continue
            for i,s in enumerate('NLT'):
                rhs=['u','v','0'][i]
                for n in range(2,m+1):
                    if n<m or tag in ('B','S') or i==2 or tag=='Z' and not i:
                        rhs+=[' + n',' - l',' - w'][i]+sub(n)+' d'
                    if i==1 and (n<m or tag=='S'):
                        rhs+=f' + axial (free d {n}) * u ^ {n}'
                body+=f'theorem {tag}{m}_{s} (d : Data) : ({expr}).{s} =\n    {rhs} := rfl\n\n'
        body+=f"""theorem free{m} (hV : d.c.InV) (l : ℝ) :
    free d {m} l = ({m-1} * coeff (d.E₂ (d.before {m})) {m-1} 1 l -
      2 * coeff (d.E₁ (d.before {m})) {m-2} 2 l) / ({m*(m-1)} * d.K l) := by
  simp only [free, Data.selectFree, hV.2.1, one_ne_zero, ↓reduceIte, Data.residual, Nat.reduceSub]
  rw [cf_degreePart, ite_eq_left (by norm_num), cf_sub, cf_du, cf_dv]
"""+simp(pi)+"""  ring

"""
        for j in range(m):
            if j==1:continue
            body+=f"""theorem row{m}{j} (d : Data) (l : ℝ) :
    d.row {m} {j} l = {m-j} * coeff (d.E₂ (d.shape {m})) {m-j} {j} l -
      {j+1} * coeff (d.E₁ (d.shape {m})) {m-1-j} {j+1} l := by
  simp only [Data.row, Data.residual, Nat.reduceSub]
  rw [cf_degreePart, ite_eq_left (by norm_num), cf_sub, cf_du, cf_dv]
"""+simp(pi)+"""  ring

"""
    emit('Shape','Model Speed','The three solves, the z-column pivots and the six curl coefficients.',body)

if __name__=='__main__':
    shape()

def steps():
    names=[]
    for m in range(2,5):
        names += [s+str(i)+str(j) for s in 'WNL' for i,j in pairs(m) if s!='L' or j]
    d=Disk('V',4,' '.join(names+['D'+s for s in names]+['Df2','Df3','Df4']),bc=1)
    for s in names+['f2','f3','f4']:
        d.der[s]=d.g['D'+s]
    # Keep K and its reciprocal as separate indeterminates through each
    # coefficient proof. This makes the simp output usable without division.
    d.rules=[]
    d.put(1,(d.x,d.z,d.zero))
    models={}
    for m in range(2,5):
        def solve(s,f):
            y=d.zero
            for i,j in pairs(m):
                if s=='L' and not j: continue
                k=s+str(i)+str(j)
                models[k]=d.sub(d.coeff(f,x=i,z=j),d=0,H31=0)
                y+=d.g[k]*d.x**i*d.z**j
            return y
        a,c=d.pair(m-1)
        w=solve('W',(d.x*a+d.z*c)/m)
        d.put(m,(d.zero,d.zero,-w))
        n=solve('N',d.norm(m)/2)
        d.put(m,(n,d.zero,-w))
        l=solve('L',d.jac(m-1).integral(d.idx['z']))
        d.put(m,(n,-l,-w))
        models['f'+str(m)]=d.sub(d.r*d.coeff(d.curl(m),x=m-2,z=1)/(m*(m-1)),d=0,H31=0)
        d.put(m,(n,d.g['f'+str(m)]*d.x**m-l,-w))
        F=d.curl(m)
        for j in range(m):
            if j!=1:
                models['R'+str(m)+str(j)]=d.sub(d.coeff(F,x=m-1-j,z=j),d=0,H31=0)
    return d,models

def degree(s):
    if s[0] in 'Rf': return int(s[1])
    return int(s[1])+int(s[2])

def env(k):
    return dict(K='K',r='r',X='X',p0='p',t0='T').get(k,k)

def jetpoly(d,f):
    def term(m,c):
        a=[]; b=[]
        for n,e in zip(d.names,m):
            if not e: continue
            if n in ('e','j','I','P','P1','A1') or n.startswith('H'):
                b.append('z.c.'+con(n)+power(e))
            else:
                assert n[0] in 'WNLfD' or n in ('K','r','X','p0','t0'),n
                val='z.D z.'+n[1:] if n.startswith('D') else 'z.'+env(n)
                a.append(val+power(e))
        if c!=1 or (not a and not b):
            b.insert(0,f'({c} : ℝ)')
        if b:
            a.insert(0,'algebraMap ℝ R ('+' * '.join(b)+')')
        return ' * '.join(a)
    return balanced([term(m,c) for m,c in f.terms()])

exp='''E₁_eq E₂_eq metric_eq velocity_N velocity_L velocity_T advect_eq Xu_N Xu_L Xu_T Xv_N Xv_L Xv_T
 Data.normResidual Data.areaResidual det U₁_N U₁_L U₁_T V₂_N V₂_L V₂_T Z₂_N Z₂_L Z₂_T'''.split()
cfextra='''cf_D deriv_one_fun deriv_zero_fun deriv_neg_fun Nat.cast_zero Nat.cast_one'''.split()

def rep(k,d,f,deps,parts):
    m=degree(k)
    a=sub(m)
    s=k[0]
    if s in 'WNL':
        name=s.lower()+a
        i,j=k[1:]
        target=f'coeff ({name} d) {i} {j}'
        start=[name,'cf_scalar_mul']
        first='' if s!='L' else f'    rw [l{a}, cf_integralV_succ]\n'
        if s=='L':start=[]
    else:
        if s=='f':
            target=f'free d {m}'
            start=[f'free{m} H.gauge l']
        else:
            target=f'd.row {m} {k[2]}'
            start=[f'row{k[1:]} d l']
        first=''
    proj=[f'{typ}{n}_{slot}' for n in range(2,m+1) for typ in 'SBVZ'
          if n>2 or typ in 'SB' for slot in 'NLT']
    sources=[f'src_{tag}{i}{j} H.gauge' for tag in ('Hu','Hv','q','lam') for i,j in below(m)
             if tag!='lam' or i+j<=3]+[f'cf_invF_{i}{j}' for i,j in below(m)]
    atoms=[]
    for n in range(2,m+1):
        for c in 'wnl':
            b=c+sub(n)
            atoms.extend([f'cf_{b}_of_ne',f'cf_du ({b} d)',f'cf_dv ({b} d)'])
        atoms.append(f'cf_l{sub(n)}_{n}0')
    text=f"""set_option maxHeartbeats {1000000 if m<4 else 4500000} in -- expand the finite products and collect the curl and shape coefficients
theorem On.rep_{k} (H : On d J) : RankDisk.Rep (realJet d H.isOpen).{k}
    ({target}) := fun l => by
  conv_rhs =>
"""+first
    text+=simp(start+exp+proj+ds.split(),4)
    text+=simp(cfr+cfextra+sources+atoms,4,True)
    text+=simp(pi+['div_eq_mul_inv','mul_inv','H.ds l','H.s l','H.tau l','L0 d l'],4)
    reps=[f'H.rep_{n} l' for n in deps]+[f'Rep.deriv H.isOpen H.rep_{n} l' for n in deps]
    text+=simp(['Jet.'+k]+parts+['map_mul','map_pow','map_add','AlgHom.commutes','Algebra.algebraMap_self_apply',
                'realJet_c','realJet_D','H.X l','H.T l','H.K l','H.r l','H.p l']+reps)
    return text+'  ring\n\n'

def build_steps():
    d,models=steps()
    prev='Shape'
    for m in (2,3,4):
        for tags in (['WNLfR'] if m==2 else ['WNL','fR'] if m==3 else ['W','N','L','f','R']):
            body="""variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
variable {d : Data} {J : Set ℝ} {f : R →ₐ[ℝ] S} {z : Jet R} {w : Jet S}

"""
            for k,f in models.items():
                if degree(k)!=m or k[0] not in tags: continue
                deps=sorted({n.removeprefix('D') for n,e in zip(d.names,f.degrees())
                             if e>0 and n.removeprefix('D') in models})
                parts=[]
                rhs=jetpoly(d,f)
                body+=f'def Jet.{k} (z : Jet R) : R :=\n    '+rhs+'\n\n'
                if len(f)>=90: body+='set_option maxHeartbeats 5000000 in -- transport each product of the recurrence\n'
                body+=f'theorem Maps.{k} (h : Maps f z w) : f z.{k} = w.{k} := by\n'
                body+=simp(['Jet.'+k]+parts+['map_mul','map_pow','map_add','AlgHom.commutes',
                            'h.D','h.c','h.K','h.r','h.X','h.T','h.p']+['h.'+n for n in deps])+'\n'
                body+=rep(k,d,f,deps,parts)
            label={2:'Two',3:'Three',4:'Four'}[m]+{'W':'Tangent','N':'Normal','L':'Area',
                 'f':'Pivot','R':'Rows','WNL':'Shape','fR':'Rows','WNLfR':''}[tags]
            emit(label,prev,f'Degree {m} in the transverse disk variables.',body)
            prev=label
if __name__=='__main__':
    build_steps()
