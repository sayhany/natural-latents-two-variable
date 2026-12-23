"""Rational version of the cyclic witness. No infinite sums or floating inputs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"binary"))
from intervals import Interval, Q, ceil_div, exact

if not __debug__:
    raise RuntimeError("assertions required")

root = Path(__file__).resolve().parent
S = 2**52

def frac(a,b):
    assert b>0
    return Interval(a*Q//b,ceil_div(a*Q,b))

def h(q):
    if q.u==0:
        return exact(0)
    return -q*q.log()

def show(q):
    return f"[{q.l*10**16//Q}, {ceil_div(q.u*10**16,Q)}] times 10^-16"

def bounds(folder=root, size=30, band=12):
    header,p,g,rho = [[int(x) for x in line.split()]
                        for line in (folder/'grid.txt').read_text().splitlines()]
    n,r,a,b=header
    assert n==size and r==band and 0<a<S//4 and 0<b<S//4
    assert len(p)==len(g)==r and len(rho)==n//2+1 and min(p+g+rho)>0
    def radius(d):
        return min(d%n,-d%n)
    core=[d for d in range(n) if radius(d)<r]
    p=[p[radius(d)] if d in core else 0 for d in range(n)]
    total=n*sum(p)
    assert total==S-16
    fee=3*b*(S-total)
    price=n*sum(g[radius(d)] for d in core)
    z=frac(total,S)
    hn=exact(n).log()
    hxy=n*sum(h(frac(p[d],total)) for d in core)
    hard=frac(price*S-fee,total*S)+3*z.log()-hxy-2*hn
    # Component law conditioned on label 0, parametrized by cyclic displacement.
    row=[exact(0)]*n
    hq=exact(0)
    for d in core:
        weights=[(rho[radius(x)]*rho[radius(x+d)])**2 for x in range(n)]
        den=total*sum(weights)
        for x,k in enumerate(weights):
            mass=frac(n*p[d]*k,den)
            row[x]=row[x]+mass
            hq=hq+h(mass)
    assert sum(row).subset(Interval(Q-10**5,Q+10**5))
    soft=2*hxy-2*hn-3*hq+4*sum(h(t) for t in row)
    assert soft.l>0
    return hard,soft,hard/soft

if __name__=='__main__':
    lo,hi,ratio=bounds()
    print(f"T >= {show(lo)}, tau <= {show(hi)}, quotient >= {show(ratio)}")
    assert lo.l*10**16>=8682713473544451*Q
    assert hi.u*10**16<=4319724674204367*Q
    assert ratio.l*10**16>20100154820963647*Q
