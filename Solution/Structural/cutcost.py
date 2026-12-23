"""Enclose the scalar lower-bound functional in GaussianCut.md.
Uses python-flint 0.9.0. No finite block search in this program.
"""
from flint import ctx, arb as R, acb as C
from functools import lru_cache
if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 140
tau0 = 3*(2/R(3).sqrt()).log()
HN = ((R.pi()*2).log()+1)/2
rt = R(2).sqrt()
lo = R("1.91224947065")
hi = R("1.91224947066")

def integral(s):
    def f(z,analytic):
        a,b = (z-s/2)/rt,(z+s/2)/rt
        w = (a.erfc()-b.erfc())/2
        v = ((-a).erfc()+b.erfc())/2
        return -w*w.log(analytic=analytic)-v*v.log(analytic=analytic)
    B = 2*C.integral(f,0,12,rel_tol=R("1e-19"),abs_tol=R("1e-19")).real
    assert B.is_finite()
    return B

# beta grid nodes are exact dyadic rationals.
scale = 2**26
@lru_cache(None)
def endpoint(i):
    s = R(i)/scale
    return s,integral(s)

def certify(i,j):
    a,A = endpoint(i)
    b,B = endpoint(j)
    m = (a+b)/2
    slope = HN+lo*tau0-m.log()-1
    if A>m+slope*a and B>m+slope*b:
        return 1
    assert j>i+1
    k = (i+j)//2
    return certify(i,k)+certify(k,j)

if __name__ == "__main__":
    assert HN+lo*tau0 < R(10).log()
    assert 1-1/(2*(2*R.pi()).sqrt())/2>lo*tau0
    x = R("2.6042955")
    rho = (x.log()+(integral(x)+R(0,"1e-18"))/x-HN)/tau0
    print("trial ratio",rho.str(14),flush=True)
    assert rho<hi
    n = certify(scale//4,10*scale)
    print("PASS", n, "intervals")

