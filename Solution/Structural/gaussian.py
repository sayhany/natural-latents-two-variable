"""Check the Gaussian row width, limiting ratio and finite-period term.
Requires python-flint 0.9.0. See Intervals.md for analytic bounds.
"""
from flint import ctx, arb as R, arb_series as S

ctx.prec = 244
ctx.cap = 36
pi = R.pi()
rt = R(2).sqrt()
nr = (2*pi).sqrt()
half = R(1)/32

def phi(x):
    return (-x*x/2).exp()/nr

def values(s):
    assert R(3)<s<R(4)
    acc = [0,0,0]
    for j in range(240):
        z = S([(2*j+1)*half,1])
        x, y = z-s/2,z+s/2
        w = ((x/rt).erfc()-(y/rt).erfc())/2
        t = w.log()
        a, b = phi(x),phi(y)
        for k,p in enumerate([w*t,(a+b)*(t+1),a*b/w]):
            acc[k] += sum(p[i]*half**(i+1)*2/(i+1) for i in range(0,36,2))
    rem = 15*210*R(8)**(-36)*8/7 + R("1e-31")
    E = R(0,rem)
    f = s*s.log()-4*(acc[0]+E)
    df = s.log()+1-2*(acc[1]+E)
    ddf = 1/s-4*(acc[2]+E)
    assert all(t.is_finite() for t in (f,df,ddf))
    return f,df,ddf

def certify():
    lo = R("3.55907334052780775300475728")
    hi = R("3.55907334052780775300475730")
    f,df,_ = values(lo)
    assert lo*df-f < 0
    f,df,_ = values(hi)
    assert hi*df-f > 0
    s = lo.union(hi)
    f,df,ddf = values(s)
    rho = (f/s-((2*pi).log()+1)/2)/(3*(2/R(3).sqrt()).log())
    corr = s**3*ddf/2
    assert R("2.00220266572299949233628")<rho<R("2.00220266572299949233629")
    assert R("5.6936939320739774047441")<corr<R("5.6936939320739774047442")
    print("width",s.str(28))
    print("limiting ratio for row codes",rho.str(26))
    print("coefficient in nats",corr.str(26))
    print("PASS")

if __name__ == "__main__":
    certify()

