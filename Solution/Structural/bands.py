"""Validated scalar comparisons for Gaussian ordered bands, python-flint 0.9.0."""
from flint import ctx, arb as R, acb as C
from functools import lru_cache
if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 152
u = R("2.28294")
rt = R(2).sqrt()
nr = (2*R.pi()).sqrt()

def phi(x):
    return (-x*x/2).exp()/nr

def F(x):
    return (-x/rt).erfc()/2

def M(x):
    return phi(x)+x*F(x)

def H(x):
    return x*(u-x.log())/2

def binary(z,analytic):
    p,q = F(z),F(-z)
    return -p*p.log(analytic=analytic)-q*q.log(analytic=analytic)

def integrate(fun,x,y):
    val = C.integral(fun,x,y,rel_tol=R("1e-13"),abs_tol=R("1e-14")).real
    assert val.is_finite()
    return val

D0 = 2*integrate(binary,0,12)  # lower bound
@lru_cache(None)
def tail(i):
    t = R(i)/128
    if t<=0:
        return D0+R('1e-20')
    return integrate(binary,t,12)+R("1e-25")

def Ramp(t):
    if t>=3:
        return phi(t)*(R(1)/2+((t+1).log()+2)/(t*t))
    return tail(int((128*t.lower()).floor().unique_fmpz()))

@lru_cache(None)
def cost(i):
    x=R(i)/256
    def f(z,analytic):
        w=F(z+x/2)-F(z-x/2)
        return -w*w.log(analytic=analytic)
    return 2*integrate(f,0,12)

def A(t):
    return cost(int((256*t.lower()).floor().unique_fmpz()))

@lru_cache(None)
def slope(i):
    # A'(s) = E b_s(N)
    x=R(i)/128
    assert x>R('0.4')
    def f(z,analytic):
        v,w=F(z),F(z)-F(z-x)
        return phi(z)*(v.log(analytic=analytic)-w.log(analytic=analytic))
    return integrate(f,-12,12)+R('1e-24')

def Ap(t):
    return slope(int((128*t.lower()).floor().unique_fmpz()))

def L(p,q):
    x,y,z=1-p,1-q,1-p-q
    assert z>0
    return z*z.log()-x*x.log()-y*y.log()

def left(l,b):
    # Sum over x=z+l. On x<-4 majorize the integrand by binary entropy of F(z).
    ans=Ramp(4+l)
    h=R(1)/16
    for i in range(-64,int((16*b.upper()).ceil().unique_fmpz())):
        ans+=h*L(F(h*(i+1)-l),F(-h*i))
    return ans

def test(i,j,d,e,mode,level=0):
    m,n,b,c = [R(x)/2048 for x in (i,j,d,e)]
    mid=(m+n)/2
    h=H(mid)+abs(u-mid.log()-1)*(n-m)/4
    if mode==0:
        # At c=8 only the global bound on a is needed, including b>8.
        t=m-M(R("0.4")-m)
        if c<8 and m-c>t:
            t=m-c
        # r-m=M(b)-M(a), a<=b-m.
        delta=M(b)-M(b-m)
        q=Ramp(t)
        # D(m)-D(r) >= integral G(s/sqrt(2)) ds.
        gain=rt*(M(-n/rt)-M(-(n+delta)/rt))
        if q<gain or q<gain+A(m)-h:
            return 1
    else:
        # mode 2 handles all b<=0 via the ramp estimate alone.
        t=m-M(c)
        if c<8 and Ramp(t)<D0-h:
            return 1
        l=m-M(-b)
        if mode==1 and l>0.5:
            if A(l)>h or Ap(l)<F(M(b)-n):
                return 1
            if c<l/2 and (D0+A(l))/2>h:
                return 1
            if c<3 and left(l,c)<D0-h:
                return 1
    if level>=23 or (j<=i+1 and e<=d+1):
        print("FAIL",mode,m,n,b,c,"h",h,flush=True)
        if mode==0:print("q",q,"gain",gain,"A",A(m),flush=True)
        else:print('l',l,'R',Ramp(t),'left',left(l,c) if l>0.5 and c<3 else None,flush=True)
        raise RuntimeError()
    if (j-i)*2>=e-d and j>i+1:
        k=(i+j)//2
        return test(i,k,d,e,mode,level+1)+test(k,j,d,e,mode,level+1)
    else:
        k=(d+e)//2
        return test(i,j,d,k,mode,level+1)+test(i,j,k,e,mode,level+1)

if __name__=="__main__":
    assert (R("2.002202665723")*3*(2/R(3).sqrt()).log()+((2*R.pi()).log()+1)/2)<u
    assert 4-R('5.4').log()>u and R('4.5').log()+1>u
    assert 80*(-R(6)-R(15)/32).exp() < phi(R("1.1")/rt)/(1+R("1.1")/rt)
    print("binary integral",D0,flush=True)
    for mode in [2,0,1]:
        a=test(2048,9216,-16384 if mode==0 else 0,0 if mode==2 else 16384,mode)
        print("PASS",mode,a,flush=True)
    print(tail.cache_info(),cost.cache_info(),slope.cache_info())
