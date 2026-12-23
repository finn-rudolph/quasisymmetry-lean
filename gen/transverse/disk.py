"""Disk immersion recurrence in a moving area basis (N/k,k L,T).
"""
from flint import fmpq_mpoly_ctx, fmpq
from math import factorial

class Ring:
    def __init__(self,names):
        self.names=names.split() if isinstance(names,str) else names
        self.ctx=fmpq_mpoly_ctx.get(self.names)
        self.g=dict(zip(self.names,self.ctx.gens()))
        self.idx={v:i for i,v in enumerate(self.names)}
        self.zero=self.ctx.constant(0)
        self.one=self.ctx.constant(1)
        self.rules=[]
        self.der={}
        self.last=[]
    def get(self,names):
        return tuple(self.g[n] for n in names.split())
    def const(self,v):
        return self.ctx.constant(v) if isinstance(v,(int,fmpq)) else v
    def red(self,A):
        for rule in self.rules:A=divmod(A,rule)[1]
        return A
    def diff(self,A,n):
        return A.derivative(self.idx[n])
    def D(self,A):
        deg=A.degrees()
        assert all(deg[self.idx[n]]<=0 for n in self.last)
        return self.red(sum((self.diff(A,n)*f for n,f in self.der.items() if deg[self.idx[n]]>0),self.zero))
    def sub(self,A,**vals):
        return self.red(A.compose(*[self.const(vals.get(n,x)) for n,x in self.g.items()]))
    def coeff(self,A,**powers):
        tests=[(self.idx[n],p) for n,p in powers.items()]
        data={}
        for m,c in A.to_dict().items():
            if all(m[j]==p for j,p in tests):
                a=list(m)
                for j,p in tests:a[j]=0
                data[tuple(a)]=c
        return self.ctx.from_dict(data)
    def jets(self,s,m):
        for j in range(m):self.der[f'{s}{j}']=self.g[f'{s}{j+1}']
        self.last.append(f'{s}{m}')

class Disk(Ring):
    def __init__(self,kind='L',top=3,extra='',N=9,bc=None):
        self.kind=kind
        self.top=top
        assert kind in ('L','V','D')
        self.L=kind=='L'
        names=['K','r','x','z','X','s','b','ib','h','I','P','P1','A1','P2','A2',
               'a','d','e','j']
        names+=[f'H{i-j}{j}' for i in range(4,top+2) for j in range(i+1)]
        names+=[f'{q}{j}' for q in ('p','t') for j in range(N+1)]
        names+=[f'f{i}' for i in range(2,top+1)]
        super().__init__(names+extra.split())
        K,r,x,z,X,s,b,ib,h,I,P=self.get("K r x z X s b ib h I P")
        self.K,self.r,self.x,self.z=K,r,x,z
        self.rules=[K*r-1]
        self.jets('p',N)
        self.jets('t',N)
        p,t=self.get("p0 t0")
        if self.L:
            X=b=ib=self.zero
            self.der['s']=-h-2*r*t
        else:
            if kind=='V':h=self.zero
            if bc is not None:b,ib=self.const(bc),self.const(fmpq(1,bc))
            else:self.rules.append(b*ib-1)
            s=-ib*X
            self.der['X']=self.red(X**2+h*b+2*b*r*t-b*b*r**2)
        self.X,self.s,self.b,self.ib,self.h=X,s,b,ib,h
        self.u=p-X
        self.tau=t+I-b*r
        self.der.update(K=2*K*self.u,r=-2*r*self.u)
        assert not self.red(self.D(s)+h+b*s*s+2*r*t-b*r*r)
        self.make_H()
        self.sources()
        self.vec={}
        self.W={}
        self.col={}
        self.e3=(self.zero,self.zero,self.one)
        self.W[0]=self.e3
        self.put(1,(x,z,self.zero))
        assert not self.jac(0) and not self.norm(1) and not self.curl(1)
        assert not self.red(self.W[1][0]+p*x+K*(I+t)*z)
        assert not self.red(self.W[1][1]-p*z-r*(I-t)*x)
        self.rows={}
    def make_H(self):
        x,z,s=self.x,self.z,self.s
        y=z-s*x
        H={2:self.red((self.h*x**2+self.b*y**2)/2)}
        a,d,e,j=self.get("a d e j")
        if self.kind=='V':a=self.zero
        if self.kind=='L':j=self.zero
        H[3]=self.red((a*x**3+3*d*x*x*y+3*e*x*y*y+j*y**3)/6)
        for i in range(4,self.top+2):
            H[i]=self.red(sum(self.g[f'H{i-j}{j}']*x**(i-j)*y**j for j in range(i+1)))
        self.H=H
    def mul(self,A,B,n):
        return self.red(sum((v*B[n-i] for i,v in A.items() if n-i in B),self.zero))
    def sources(self):
        I,P,P1,A1,P2,A2=self.get('I P P1 A1 P2 A2')
        self.Fi={m:(-1)**m*(m+1)*self.x**m for m in range(self.top+1)}
        H=self.H
        H2={m:self.mul(H,H,m) for m in range(4,self.top+1)}
        Hd={m:m*v for m,v in H.items()}
        ah={0:-2*I-P}
        ph={0:P}
        a={0:self.one}
        self.q,self.Lam,self.rad,self.den={},{},{},{}
        assert self.top<=5
        for m in range(self.top+1):
            if m>=2:
                a[m]=self.red((-2*I-P)*H[m]+A1*H2.get(m,self.zero)/2)
                ah[m]=self.red(A1*H[m]+A2*H2.get(m,self.zero))
                ph[m]=self.red(P1*H[m]+P2*H2.get(m,self.zero))
            self.q[m]=(self.one if m==0 else self.zero)-self.mul(a,self.q,m)-self.mul(self.Lam,Hd,m)
            self.Lam[m]=self.red(-self.mul(self.Fi,ph,m)-self.mul(ah,self.q,m))/(m+2)
            self.rad[m]=self.mul(self.Fi,self.Lam,m)
            self.den[m]=self.mul(self.Fi,self.q,m)
        assert self.Lam[0]==I and self.q[2]==self.red(P*H[2])
    def action(self,U,j):
        # contribution to Y from degree j coefficients in q, j+2 in H
        n,v,w=U
        q=self.q[j]
        u,tau,K,r=self.u,self.tau,self.K,self.r
        a=-self.diff(self.H[j+2],'z')
        c=q*self.D(self.s)*self.x+self.diff(self.H[j+2],'x')
        def adv(f):
            return q*self.D(f)+a*self.diff(f,'x')+c*self.diff(f,'z')
        return tuple(map(self.red,(adv(n)+q*(-u*n-K*tau*v+K*w),adv(v)+q*(u*v+r*tau*n),adv(w)-q*n)))
    def put(self,m,U):
        self.vec[m]=U
        self.col[m-1]=[tuple(self.diff(f,n) for f in U) for n in ('x','z')]
        W=[self.zero,self.zero,self.q[m]]
        for j in range(m):
            part=self.action(self.vec[m-j],j)
            for i in range(3):W[i]+=part[i]
        self.W[m]=tuple(map(self.red,W))
    def dot(self,A,B):
        return self.r*A[0]*B[0]+self.K*A[1]*B[1]+A[2]*B[2]
    def norm(self,m):
        return self.red(sum(self.dot(v,self.W[m-i]) for i,v in self.W.items() if m-i in self.W)-self.Fi[m])
    def pair(self,m):
        v=self.rad[m-1]
        return tuple(self.red(sum((self.dot(w,self.col[m-i][j]) for i,w in self.W.items() if m-i in self.col),self.zero)
                              +f*v) for j,f in enumerate((self.z,-self.x)))
    def curl(self,m):
        a,c=self.pair(m)
        return self.red(self.diff(c,'x')-self.diff(a,'z'))
    def jac(self,m):
        v=-self.den[m]
        for i,cols in self.col.items():
            a,b,c=cols[0]
            for j,cols2 in self.col.items():
                if m-i-j not in self.W:continue
                d,e,f=cols2[1]
                l,w,t=self.W[m-i-j]
                v+=l*(b*f-c*e)+w*(c*d-a*f)+t*(a*e-b*d)
        return self.red(v)
    def step(self,m):
        x,z=self.x,self.z
        a,c=self.pair(m-1)
        w=-self.red(x*a+z*c)/m
        self.put(m,(self.zero,self.zero,w))
        n=self.norm(m)/2
        self.put(m,(n,self.zero,w))
        v=-self.jac(m-1).integral(self.idx['z'])
        self.put(m,(n,v,w))
        F=self.curl(m)
        c1=self.coeff(F,x=m-2,z=1)
        if self.L:
            f=self.g[f'f{m}']
            self.der[f'f{m}']=self.red(-self.r*self.coeff(F,x=m-1,z=0)/m)
        else:
            f=self.red(self.r*self.ib*c1/(m*(m-1)))
        self.put(m,(n,v+f*x**m,w))
        assert not self.norm(m) and not self.jac(m-1)
        pair=self.pair(m-1)
        assert not self.red(x*pair[0]+z*pair[1])
        R=self.curl(m)
        for j in range(m):
            a=self.coeff(R,x=m-j-1,z=j)
            if j==(0 if self.L else 1):
                assert not a
            else:
                self.rows[m,j]=a
    def run(self):
        for m in range(2,self.top+1):self.step(m)
        return self.rows
