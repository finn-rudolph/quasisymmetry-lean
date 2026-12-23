"""Specializations at the pole. Three changes of variables.
  (1) x = s A, y = s B for the pair at infinity;
  (2) A = s x, B = s y, E = s² Z at the origin;
  (3) U = 1 + A², V = B - A + 2rAE at the two isotropic points.
Keep integer coefficients, so everything works over the valuation ring.
"""
from fixed import *

def pr(f):return poly(s,f,nm,'R')
def pole0(f):return s.sub(f,E=0)
def scale_ab(f,d,sign):
    # s^d P(E,x/s,y/s) or s^(-d) P(s^2 Z,s x,s y)
    p=s.zero
    for m,c in f.terms():
        j=(d-m[1]-m[2]) if sign==1 else (m[1]+m[2]+2*m[0]-d)
        assert j>=0
        p+=S**j*s.ctx.from_dict({m:c})
    return p
def isotropic(f):
    # Divide at E=0 to first order. Replacing (B-A) by V in the
    # quotient adds the correction -2rAE in the next coefficient.
    q0,rem=divmod(s.coeff(f,E=0),A-B)
    a0,rem2=divmod(s.sub(rem,B=A),A**2+1)
    assert not rem2
    # Flint orders A before B, so A-B division gives a B polynomial.
    # Use the difference quotient about B=A instead.
    b0=(s.coeff(f,E=0)-s.sub(s.coeff(f,E=0),B=A))//(B-A)
    v=s.coeff(f,E=1)-2*R*A*b0
    b1=(v-s.sub(v,B=A))//(B-A)
    a1,rem=divmod(s.sub(v,B=A),A**2+1)
    assert not rem,rem
    a,b=a0+E*a1,b0+E*b1
    c=(f-a*(1+A**2)-b*(B-A+2*R*A*E))//E**2
    assert a*(1+A**2)+b*(B-A+2*R*A*E)+c*E**2==f
    assert all(x.q==1 for p in [a,b,c] for m,x in p.terms())
    return a,b,c

cap='set_option maxRecDepth 8192 in\nset_option maxHeartbeats 8000000 in -- compare the monomials after substitution\n'
def proof(names):
    return simp(sum((exp(n) for n in names),[]))+'  ring\n\n'
def ev(tag,p,t):
    return f'''set_option maxHeartbeats 3500000 in -- retain only the surviving terms on this face
theorem {tag}_zero (d : Params R) (A B : R) :
    {t} = {pr(p)} := by
'''+simp(exp(tag)+['zero_mul','mul_zero','zero_add','add_zero','zero_pow','Nat.ofNat_pos','ne_eq','OfNat.ofNat_ne_zero','not_false_eq_true'])+'  try ring\n\n'
def proj(k):
    t=generic
    f=ff[k]
    base='pole'+k
    new='proj'+k
    u=scale_ab(f,4,1)
    t+=pdef(new,u,"E A B L")
    t+=cap+f'''theorem {new}_eq (d : Params R) (E A B x : R) :
    {new} d E (x*A) (x*B) x = x ^ 4 * {base} d E A B := by
'''+proof([new,base])
    t+=ev(new,s.sub(u,E=0,S=0),new+' d 0 A B 0')
    return t

def finite(k):
    return ev('pole'+k,pole0(ff[k]),'pole'+k+' d 0 A B')

def origin(k):
    f=ff[k]
    base='pole'+k
    new='origin'+k
    w=3 if k=='Cd' else 2
    u=scale_ab(f,w,-1)
    t=pdef(new,u,'E A B L')
    t+=cap+f'''theorem {new}_eq (d : Params R) (E A B x : R) :
    {base} d (x ^ 2 * E) (x*A) (x*B) = x ^ {w} * {new} d E A B x := by
'''+proof([new,base])
    t+=ev(new,s.sub(u,S=0),new+' d E A B 0').replace('(A B : R)','(E A B : R)')
    if k=='C':
        g=pole0(f)
        h=(f-g)//E
        t+=pdef('cSlope',h)
        t+=pdef('cStart',s.sub(u,E=0),'E A B L',False)
        t+=cap+'''theorem cSlope_eq (d : Params R) (E A B x : R) :
    poleC d E (x*A) (x*B) =
      E * cSlope d E (x*A) (x*B) + x ^ 2 * cStart d E A B x := by
'''+proof(['poleC','cSlope','cStart'])
        t+=ev('cSlope',h.compose(s.zero,s.zero,s.zero,*s.ctx.gens()[3:]),'cSlope d 0 0 0').replace(' (A B : R)','')
    return t

def iso(k):
    f=ff[k]
    parts=isotropic(f)
    a,b,c=tags=[q+k for q in ('alpha','beta','gamma')]
    t=generic+''.join(pdef(n,g) for n,g in zip(tags,parts))
    t+=cap+f'''theorem iso{k} (d : Params R) (E A B : R) :
    pole{k} d E A B = {a} d E A B * (A ^ 2 + 1) +
      {b} d E A B * (B - A + 2 * d.r * A * E) + E ^ 2 * {c} d E A B := by
'''+proof(['pole'+k]+tags)
    for n,g in zip(tags,parts):
        cof,target=divmod(s.sub(g,E=0,B=A),A*A+1)
        t+=f'''set_option maxHeartbeats 4500000 in -- reduce at A squared equal to minus one
theorem {n}_at (d : Params R) (A : R) (he : A ^ 2 + 1 = 0) :
    {n} d 0 A A = {pr(target)} := by
'''
        t+=simp(exp(n)+['zero_mul','mul_zero','zero_add','add_zero','zero_pow','ne_eq','OfNat.ofNat_ne_zero','not_false_eq_true'])
        t+=('  linear_combination ('+pr(cof)+') * he\n\n' if cof else '  try ring\n\n')
    return t

def all_faces():
    prev='PoleN'
    for k in ('C','M'):
        tag='Project'+k
        emit(tag,prev,'Leading homogeneous forms at infinity.',proj(k))
        prev=tag
    emit('Finite',prev,'Finite residues of the scaled equations.',
        generic+''.join(finite(k) for k in ['C','M','Cd','N']))
    prev='Finite'
    for k in ('C','M','Cd'):
        tag='Origin'+k
        emit(tag,prev,'Weighted initial terms at the origin.',generic+origin(k))
        prev=tag
    for k in ('C','M','Cd','Md','N'):
        tag='Isotropic'+k
        emit(tag,prev,'First two coefficients near the isotropic points.',iso(k))
        prev=tag
if __name__=='__main__':
    for k in ('C','M','Cd','Md','N'):
        print(k,[str(divmod(s.sub(p,E=0,B=A),A*A+1)[1]) for p in isotropic(ff[k])])
    all_faces()
