from output import OUT
from face import R,laws,pieces
import sympy as S
g,d,a,w,x,y,H,l=S.symbols('g d a w x y H l')
def polys():
    p={}
    u,v=S.Integer(1),S.Rational(1,2)
    for i in range(1,6):
        u=u*(w+(i-1)*l)
        v=v*((y-x)*H-w+(i-1)*l)
        p['u'+str(i)]=u
        p['v'+str(i)]=v
    def read(f):
        return S.sympify(str(f).replace('^','**'),locals=p|dict(x=x,y=y))
    def line(f):
        A,B,C,_=pieces(f)
        return g*read(A)+d*read(B)+a*read(C)
    return [line(f) for f,q in laws.values()]

scenarios={
    'equal':{y:1,w:x,l:x,H:2},
    'tiny':{y:1,w:x,l:x,g:0},
    'large':{y:1,w:x,l:x,a:0,d:0,g:1},
    'still':{y:1,x:0,l:w,H:2},
    'wild':{y:1,x:0,l:w,a:0,d:0,g:1},
    'faint':{y:1,x:0,l:w,g:0},
    'escape':{y:0,x:1,l:1,H:3-w,d:0},
    'away':{y:0,x:1,l:1,a:0},
}
rows=polys()
def table(case):
    p=scenarios[case]
    return [S.factor(S.together(t.subs(p)).as_numer_denom()[0]) for t in rows]
from face import file,end,dest,save
from gen import balanced
from math import lcm

t=S.symbols('t')
# Here t is the normalized logarithmic derivative of G. This keeps
# the large-norm polynomials quadratic or cubic before elimination.
R0=[S.cancel(f.subs(H,t/(y-x))) for f in rows]
def solve_univariate(eqs,target,var,params):
    fs=[f.expand() for f in eqs]
    def entries(f):
        return S.Poly(f,var,*params).as_dict()
    for degree in range(2,12):
        terms=[(i,var**j) for i,f in enumerate(fs) for j in range(degree+1)]
        cols=[entries(t*fs[i]) for i,t in terms]
        b=entries(target)
        keys=sorted(set(b).union(*cols))
        m=S.Matrix([[c.get(k,0) for c in cols] for k in keys])
        try:sol,free=m.gauss_jordan_solve(S.Matrix([b.get(k,0) for k in keys]))
        except ValueError:continue
        sol=sol.subs({v:0 for v in free})
        q=[S.Integer(0)]*len(fs)
        for (i,t),c in zip(terms,sol):q[i]+=c*t
        assert S.expand(sum(u*v for u,v in zip(q,fs))-target)==0
        return q
    raise ValueError((eqs,target))

def lean(f):
    t0=f.expand()
    terms=[]
    for term in S.Add.make_args(t0):
        c,b=term.as_coeff_Mul()
        m=str(b).replace('**','^').replace('*',' * ')
        if c==1:terms.append(m)
        elif b==1:terms.append(str(c) if c>0 else '('+str(c)+')')
        else:terms.append(('('+str(c)+')' if c<0 or c.q>1 else str(c))+' * '+m)
    return balanced(terms)

def combination(q,tag='QCMN'):
    return ' +\n    '.join(f'({lean(c)}) * eq{i}' for c,i in zip(q,tag) if c!=0)

def solve(eqs,target,var,params):return combination(solve_univariate(eqs,target,var,params))

src=file(['Tower'],'''Evaluate the normalized signed recursions at
curvature infinity. The linear combinations are univariate eliminations
over the rationals, verified here on the four initial forms.''')
src+='''variable {F : Type*} [Field F] [CharZero F]
variable {g a d x w t : F}

def Test (g d a x y w l t : F) :=
  Laws g d a 0 x y (seq (fun _ => 0) l w 1) (seq (fun _ => 0) l (t-w) (1/2))

theorem Test.replace {y l : F} (p : Test 0 d a x y w l t) (c : F) :
    Test 0 d a x y w l c := by
  obtain ⟨q,r,m,n⟩ := p
  constructor
  · simpa only [lawQ,zero_mul] using q
  · simpa only [lawC,zero_mul] using r
  · simpa only [lawM,zero_mul] using m
  · simpa only [lawN,zero_mul] using n

'''
def read(k='QCMN'):
    return ''.join(f'  have eq{i} := p.{i}\n' for i in k)+'  simp only ['+', '.join('law'+i for i in k)+', seq] at '+' '.join('eq'+i for i in k)+'\n'

common=dict(x=x)
f=[e.subs(scenarios['equal']) for e in rows]
q=solve(f,a*x**4,x,[g,d,a])
src+=f'''set_option maxHeartbeats 9000000 in -- all four equations at a nonzero finite x
theorem Test.meet (p : Test g d a x 1 x x (2*(1-x))) (na : a ≠ 0) (nx : x ≠ 0) : False := by
{read()}  apply mul_ne_zero na (pow_ne_zero 4 nx)
  linear_combination {q}

'''
# Two exceptional limits where the normalizing coefficient is G.
def scenario(m,n,r):
    return [S.factor(e.subs({g:1,d:0,a:0,x:m,y:n,w:r,l:r})) for e in R0[:3]]
f=scenario(x,1,x)
e1=[z.subs(t,2) for z in f]
e2=[z.subs(t,-x/2) for z in f]
e3=[z.subs(w,2-t) for z in scenario(0,1,w)]

q1=solve(e1,x+2,x,[])
q2=solve(e2,S.Integer(1),x,[])
q3=solve(e3,S.Integer(1),t,[])
src+=f'''set_option maxHeartbeats 1500000 in -- two linear factors of the Q condition
theorem Test.dominant (p : Test g 0 0 x 1 x x t) (ng : g ≠ 0) :
    t = 2 ∧ x = -2 := by
{read("QCM")}  have r : (t-2)*(2*t+x) = 0 := by
    apply mul_left_cancel₀ ng
    linear_combination 3/2*eqQ
  rcases mul_eq_zero.mp r with h|h
  · have u := sub_eq_zero.mp h
    subst t
    refine ⟨rfl,?_⟩
    apply mul_left_cancel₀ ng
    linear_combination {q1}
  · have u : t = -x/2 := by linear_combination h/2
    subst t
    exfalso
    apply ng
    linear_combination {q2}

set_option maxHeartbeats 1200000 in -- compare C and M after the Q factor
theorem Test.dominant_zero (p : Test g d 0 0 1 w w t) (ng : g ≠ 0) (nt : t ≠ 0) : False := by
{read("QCM")}  have r : w = 2-t := by
    apply mul_left_cancel₀ (mul_ne_zero ng nt)
    linear_combination 3/4*eqQ
  subst w
  apply ng
  linear_combination {q3}

'''
src+='''theorem Test.still (p : Test g d a 0 1 w w 2) (na : a ≠ 0) :
    a+4*g = 0 ∧ w*(w+1)*(w+2) = 0 := by
'''+read('QC')+'''  have r : w*(a+4*g) = 0 := by linear_combination 3/2*eqQ
  have e : a+4*g = 0 := by
    rcases mul_eq_zero.mp r with z|z
    · subst w
      linear_combination -eqC/2
    exact z
  refine ⟨e,?_⟩
  apply mul_left_cancel₀ na
  linear_combination -2*eqC + (w^3+4*w^2-3*w-4)*e

theorem Test.wide (p : Test g d 0 1 0 w 1 (-t)) (ng : g ≠ 0)
    (hd : d = 0 ∨ t = 2) (hw : w*(w+2) ≠ 0) (hp : 1/2 + 2*w ≠ 0) : False := by
'''+read('QCM')+'''  have f : t = 0 ∨ t = 1/2 ∨ t = 2 := by
    rcases hd with h|h
    · have r : t*(t-1/2) = 0 := by
        apply mul_left_cancel₀ ng
        linear_combination 3/4*eqQ - h/4
      exact (mul_eq_zero.mp r).imp_right (fun m => Or.inl (sub_eq_zero.mp m))
    exact Or.inr (Or.inr h)
  rcases f with h|h|h <;> subst t
  · have n : w ≠ 0 := left_ne_zero_of_mul hw
    apply mul_ne_zero ng n
    linear_combination eqC/7
  · apply mul_ne_zero ng hp
    linear_combination 4/9*eqC
  · apply mul_ne_zero ng hw
    linear_combination -eqM/3

theorem Test.faint (p : Test 0 d a 1 0 w 1 t) (na : a ≠ 0)
    (hw : w*(w+2) ≠ 0) : False := by
'''+read('C')+'''  apply mul_ne_zero na hw
  linear_combination 4*eqC

theorem Test.escape (p : Test g 0 a 1 0 w 1 (w-3)) (ng : g ≠ 0)
    (hw : 2*w^2+2*w-1 ≠ 0) : False := by
'''+read('QCM')+'''  have f : (w-3)*(a+2*g*w-5*g) = 0 := by
    linear_combination 3/2*eqQ
  rcases mul_eq_zero.mp f with e|e
  · have z := sub_eq_zero.mp e
    subst w
    apply ng
    linear_combination REPLACE1
  apply mul_ne_zero ng hw
  linear_combination REPLACE2

'''
fa=[S.factor(f.subs(scenarios['escape'])) for f in rows]
q4=solve_univariate([S.expand(f.subs(w,3)) for f in fa[:3]],g,w,[g,a])
b1=S.expand(4*fa[1]-(w*w+2*w)*(a+2*g*w-5*g))
assert S.expand(b1-3*g*(2*w*w+2*w-1))==0,b1
src=src.replace('REPLACE1',combination(q4)).replace('REPLACE2','(4*eqC - (w^2+2*w)*e)/3')
save(dest.with_name('TransverseAlgEdges.lean'),src+end)
