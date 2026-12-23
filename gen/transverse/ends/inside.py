"""Elimination at interior matched exponents via ordinary Q,M,N."""
import sympy as s
b,u,e=s.symbols('b u e')
Q=2*u**2*b + 2*u*b*e - 4*u*b - 6*u - 3*e + 2
M=-12*u**2 + 8*u*b*e -16*u*b - 6*u*e - 16*u - 3*e**2-6*e+8

F=2592*b**9+27396*b**8+56916*b**7-104779*b**6-560128*b**5-1070565*b**4-1573356*b**3-1699137*b**2-942192*b-164592
N=42*u**3*b**2*e - 156*u**3*b**2 + 42*u**3*b*e + 8*u**3*b + 48*u**3 + 42*u**2*b**2*e**2 - 270*u**2*b**2*e + 360*u**2*b**2 + 42*u**2*b*e**2 - 190*u**2*b*e + 600*u**2*b - 126*u**2*e + 168*u**2 - 33*u*b*e**2 + 376*u*b*e - 404*u*b - 63*u*e**2 + 6*u*e - 136*u - 45*e**2 - 96*e + 148

def univariate():
    a=2*u*b-3
    v=s.expand(-Q+a*e)
    def clear(z):
        f=s.Poly(z,e)
        return s.expand(sum(k*v**i*a**(2-i) for (i,),k in f.terms()))
    f,g=map(clear,[M,N])
    m,n=s.degree(f,u),s.degree(g,u)
    mat=s.Matrix([[s.expand(r).coeff(u,i) for i in range(m+n-1,-1,-1)] for r in
      ([u**i*f for i in range(n-1,-1,-1)]+[u**i*g for i in range(m-1,-1,-1)])])
    w=mat.T.inv(method='DM')[:,-1]
    den=s.lcm([s.denom(i) for i in w])
    v=[s.cancel(den*i).expand() for i in w]
    A=sum(v[n-i-1]*u**i for i in range(n))
    B=sum(v[n+m-i-1]*u**i for i in range(m))
    assert not s.expand(A*f+B*g-den)
    return a,f,g,A,B,den




def alg():
    from __main__ import emit,beat
    a,f,g,A,B,den=univariate()
    assert not s.expand(den-72*(b+1)**2*(8*b+9)**3*F)
    m=s.cancel((a*a*M-f)/Q)
    n=s.cancel((a*a*N-g)/Q)
    def expr(p,x='r'):
        return str(p).replace('**','^').replace('b',x)
    G=s.cancel((1+u)**9*F.subs(b,-1+u/(2*(1+u)))*64)
    p=s.Poly(G,u)
    assert all(q>0 for q in p.coeffs())
    terms=[]
    for (i,),c in p.terms():
        terms.append(str(c)+'*a^'+str(i)+'*d^'+str(9-i))
    s0=f"""theorem interiorPositive (x : ℚ) (h : -1 < x) (g : x < -(1/2:ℚ)) :
    0 < {expr(F,'x')} := by
  let a := 2*(x+1)
  let d := -2*x-1
  have ha : 0 < a := by dsimp [a];linarith
  have hd : 0 < d := by dsimp [d];linarith
  have e : 64*({expr(F,'x')}) =
    {(' + '+chr(10)+'    ').join(terms)} := by
    dsimp [a,d]
    ring
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℚ) ≤ 64)
  rw [e]
  positivity

{beat(4,'two univariate Bezout cofactors from the Sylvester matrix')}theorem interiorAlgebra (r u e : E)
    (q : {expr(Q)} = 0)
    (m : {expr(M)} = 0)
    (n : {expr(N)} = 0) :
    72*(r+1)^2*(8*r+9)^3*({expr(F)}) = 0 := by
  have m' : {expr(f)} = 0 := by
    linear_combination ({expr(a)})^2*m - ({expr(m)})*q
  have n' : {expr(g)} = 0 := by
    linear_combination ({expr(a)})^2*n - ({expr(n)})*q
  linear_combination ({expr(A)})*m' + ({expr(B)})*n'

theorem interiorFalse (u e : E) (h : -1 < b) (g : b < -(1/2:ℚ))
    (q : {expr(Q,'(b:E)')} = 0)
    (m : {expr(M,'(b:E)')} = 0)
    (n : {expr(N,'(b:E)')} = 0) : False := by
  have d : 72*(b+1)^2*(8*b+9)^3*({expr(F,'b')}) = 0 := by
    exact_mod_cast interiorAlgebra (b:E) u e q m n
  have p := interiorPositive b h g
  have u0 : 0 < 8*b+9 := by linarith
  have v : 0 < 72*(b+1)^2*(8*b+9)^3*({expr(F,'b')}) := by positivity
  exact v.ne' d

"""
    s0=s0.replace('  have v : 0 < 72','  have v0 : 0 < b+1 := by linarith\n  have v : 0 < 72')
    emit('InteriorAlg','Rows','A positive eliminant on the open matched edge.',s0)

def build():
    from __main__ import emit,case,Row,dropped,ssum,X,Y
    alg()
    for name in 'QMN':
        row=Row(name)
        wt=[2,b,b,b,2+2*b]
        cond=['-1 < b','b < -(1/2:ℚ)']
        top=4+3*b if name=='N' else 2+2*b
        extra=''
        drop={}
        if name in 'MN':
            drop=dropped(row,top,{'H40':0,'H50':0},'h4,h5,map_zero')
            extra='(h4 : z.c.higher 4 0 = 0) (h5 : z.c.higher 5 0 = 0)'
        if name=='N':
            assert row.gs[66][0]==(1,0,0,0,0)
            drop[66]='(s.zero (3*b+4))'
            extra+=' (ne : b ≠ -2/3)'
        body=case(row,'Interior',wt,top,cond,(X,X*Y,X*(1+Y),X**2*(b*Y-1)/2),drop=drop,extra=extra)
        if name=='N':
            i=body.index('  have h := ')
            rest=ssum([row.n+str(x)+' z' if x!=66 else '0' for x in range(len(row.gs))])
            prefix=f"""  have d0 := vanish_layerN hz
  unfold layerN at d0
  let a := -(6*z.c.e*z.c.j-24*z.c.j*z.c.higher 2 2+18*z.c.j-108*z.c.higher 1 3+72*z.c.higher 2 3)
  have eq : {rest} = z.K*algebraMap ℝ F a := by
    unfold layerN66 at d0
    simp only [a,map_neg,map_add,map_mul,map_sub,map_ofNat]
    linear_combination d0
"""
            body=body[:i]+prefix+body[i:].replace("  have h := ","  have r := ",1).replace(".vanishes (vanish_layerN hz)","",1)
            b0=body.index("  simp only [zero_add",i)
            body=body[:b0]+"""  have off {x : F} {A : E} (t : s.Top x (3*b+4) A)
      (ex : x=z.K*algebraMap ℝ F a) : A = 0 := by
    by_cases n : a=0
    · apply t.vanishes
      rw [ex,n,map_zero,mul_zero]
    by_contra v
    have u := (t.exactOrder v).2
    have k := (d.K.exactOrder one_ne_zero).1
    rw [ex,s.over.mul _ _ k ((map_ne_zero _).mpr n),s.over.base a n,
      (d.K.exactOrder one_ne_zero).2] at u
    apply ne
    apply mul_left_cancel₀ s.pos.ne'
    linear_combination u/3
  have h := off r eq
"""+body[b0:]
        emit('Interior'+name,'Layers'+name,'The matched interior weight of '+name+'.',body)
