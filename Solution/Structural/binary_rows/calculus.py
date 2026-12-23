"""An isolated strict local maximum in the binary row problem.
See README for the proof and relation to finite laws.
Requires python-flint 0.9.0. All comparisons for certification use Arb balls.
"""
from flint import arb as R, arb_series as S, arb_mat as Matrix, ctx

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec=192
ctx.cap=13
N=10
M=6
P=R(2)/3
def zeros():
    return [R(0)]*N

class Jet:
    """Function value, gradient and full Hessian, over real balls or truncated series."""
    __slots__=('v','d','h')
    def __init__(self,v,d=None,h=None):
        self.v=v
        self.d=zeros() if d is None else d
        self.h=[zeros() for _ in range(N)] if h is None else h
    def map(self,f):
        return Jet(f(self.v),[f(x) for x in self.d],[[f(x) for x in l] for l in self.h])
    def __add__(self,b):
        if not isinstance(b,Jet):return Jet(self.v+b,self.d,self.h)
        return Jet(self.v+b.v,[x+y for x,y in zip(self.d,b.d)],
                   [[x+y for x,y in zip(l,r)] for l,r in zip(self.h,b.h)])
    __radd__=__add__
    def __neg__(self):return self.map(lambda x:-x)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        if not isinstance(b,Jet):return self.map(lambda x:x*b)
        return Jet(self.v*b.v,[x*b.v+self.v*y for x,y in zip(self.d,b.d)],
                   [[x*b.v+self.v*y+u*bb+v*aa for x,y,aa,bb in zip(l,r,self.d,b.d)]
                       for l,r,u,v in zip(self.h,b.h,self.d,b.d)])
    __rmul__=__mul__
    def lift(self,v,d,h):
        a=[u*h for u in self.d]
        return Jet(v,[x*d for x in self.d],[[x*d+u*y for x,y in zip(l,self.d)]
                                               for u,l in zip(a,self.h)])
    def inv(self):
        w=1/self.v
        return self.lift(w,-w*w,2*w*w*w)
    def __truediv__(self,b):
        if isinstance(b,Jet):return self*b.inv()
        return self.map(lambda x:x/b)
    def __rtruediv__(self,b):return self.inv()*b
    def exp(self):
        w=self.v.exp()
        return self.lift(w,w,w)
    def log(self):return self.lift(self.v.log(),1/self.v,-1/(self.v*self.v))
    def sqrt(self):
        w=self.v.sqrt()
        return self.lift(w,1/(2*w),-1/(4*w*self.v))
    def __pow__(self,b):
        if b==2:return self*self
        if b==3:return self*self*self
        return (self.log()*b).exp()

def basis(i,x):
    e=zeros();e[i]=R(1)
    return Jet(x,e)
def h(r):
    return -r*r.log()-(1-r)*(1-r).log()
def dh(r):
    return (1-r).log()-r.log()
def ell(r):
    return 2*h(r)/r
def dell(r):
    return 2*(1-r).log()/r**2
def phi(m,p):
    return h(p)-2*m*h(p/m)
def dphi(m,p):
    return p.log()+(1-p).log()-2*(m-p).log()
def G(m,p,q):
    return h(p+q)-2*m*h(p/m)-2*(1-m)*h(q/(1-m))
def density(m,r):
    x=ell(r).exp()
    p=(1+2*m*x-(1+4*m*(1-m)*x).sqrt())/(2*(1+x))
    return -dell(r)/r/(1/p-1/(1-p)+2/(m-p))

def coeffs(pi,b,c):
    u,v,d,e=(1-b)**P,b**P,c**P,(1-c)**P
    return [(1-pi)*u**3+pi*d**3, 3*((1-pi)*u**2*v+pi*d**2*e),
            3*((1-pi)*u*v**2+pi*d*e**2), (1-pi)*v**3+pi*e**3]

def poly(a,t):return ((a[3]*t+a[2])*t+a[1])*t+a[0]
def dp(a,t):return (3*a[3]*t+2*a[2])*t+a[1]
def base(x):return x[0] if isinstance(x,S) else x
def root(r,m):
    """Unique maximizer t, possibly as a Taylor series about an interval."""
    c=[(i-3*r)*m[i] for i in range(4)]
    b=list(map(base,c))
    assert b[0]<0 and b[3]>0
    # Root of the lower (resp. upper) coefficient polynomial is an
    # upper (resp. lower) bound since all powers are positive.
    def opp(l):
        q=R(1)
        while not poly(l,q)>0:q*=2
        v=q
        for _ in range(24):
            z=(v-poly(l,v)/dp(l,v)).mid()
            if not z.is_finite() or z<=0:break
            if abs(v-z)<R("1e-44"):
                v=z
                break
            v=z
        eps=R("1e-40")
        if v>eps and poly(l,v-eps)<0 and poly(l,v+eps)>0:return v-eps,v+eps
        a=R(0)
        for _ in range(145):
            v=(a+q)/2
            j=poly(l,v)
            if j<0:a=v
            elif j>0:q=v
            else:break
        return a,q
    lo=opp([x.upper() for x in b])[0]
    hi=opp([x.lower() for x in b])[1]
    t=lo.union(hi)
    assert t>0
    if not isinstance(r,S):return t
    d=dp(b,t)
    assert d>0
    coeff=[t]
    for k in range(1,ctx.cap):
        rem=poly(c,S(coeff))[k]
        coeff.append(-rem/d)
    return S(coeff)

def J(r,A):
    """Schur complement at the stationary scalar."""
    t=root(r.v,[x.v for x in A])
    v,u=poly(A,t),dp(A,t)
    y=2*h(r)+3*r*t.log()-v.log()
    dy=3*r/t-u/v
    d2=-3*r.v/t**2-(6*A[3].v*t+2*A[2].v)/v.v+(u.v/v.v)**2
    assert base(d2)<0
    a=[x/d2 for x in dy.d]
    hess=[[x-u*v for x,v in zip(row,dy.d)] for row,u in zip(y.h,a)]
    return Jet(y.v,y.d,hess)

def quad(f,n=8):
    """Symmetric Taylor quadrature with last coefficient enclosed on each panel."""
    h=R(1)/(2*n)
    assert ctx.cap%2==1
    weights=[2*h**(i+1)/(i+1) for i in range(0,ctx.cap,2)]
    def center(v):
        if not isinstance(v,S):return v*weights[0]
        assert v.prec>=ctx.cap
        return sum(v[2*j]*w for j,w in enumerate(weights[:-1]))
    def error(v):
        if not isinstance(v,S):return R(0)
        assert v.prec>=ctx.cap
        return v[ctx.cap-1]*weights[-1]
    v=[0,0]
    for j in range(n):
        z=h*(2*j+1)
        for x,g in [(z,center),(z+R(0,h),error)]:
            y=f(S([x,R(1)]))
            for i,w in enumerate(y):v[i]+=w.map(g)
    return v

def obj(x,n=8):
    m,r0,r1,w0,w1,a,b,pi,u,v=[basis(i,q) for i,q in enumerate(x[:N])]
    A=coeffs(pi,u,v)
    def field(z):
        r=a+(b-a)*z
        w=density(m,r)*(b-a)
        return w,w*J(r,A)
    W,U=quad(field,n)
    C=(w0*J(r0,A)+w1*J(r1,A)+U)/h(m)
    p=w1*r1;q=m-r0*w0
    constraints=[2*w1*h(r1)-phi(m,p),2*w0*h(r0)-h(m)+phi(m,q),G(m,p,w1-p),
                 ell(b)-dphi(m,p),ell(a)-dphi(m,q),w0+w1+W-1]
    return C,constraints

def kkt(x,n=8):
    T,g=obj(x,n)
    F=T+sum(q*l for l,q in zip(x[N:],g))
    D=Matrix([q.d for q in g])
    b=Matrix([[q] for q in F.d+[c.v for c in g]])
    A=Matrix([l+r for l,r in zip(F.h,D.transpose().tolist())]+
             [q.d+[R(0)]*M for q in g])
    return b,A,T.v

