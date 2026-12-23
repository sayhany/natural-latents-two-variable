"""Rational version of the cyclic witness. No infinite sums or floating inputs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"binary"))
from intervals import Interval, Q, ceil_div, exact

if not __debug__:
    raise RuntimeError("assertions required")

root = Path(__file__).resolve().parent
S = 2**52
rho = [10000000000189072,9721889118159719,8933109426329503,7758110690704224,
       6368110911533027,4940451106969950,3622630086464540,2510632127372679,
       1644544285439966,1018170815564488,595879116316821,329859359114378,
       173299260736922,87970431363349,47045300136914,35069475606886]

def radius(d):
    return min(d%30,-d%30)

def frac(a,b):
    assert b>0
    return Interval(a*Q//b,ceil_div(a*Q,b))

def read_data():
    header,p,g,*windows = [[int(x) for x in line.split()]
                           for line in (root/'grid.txt').read_text().splitlines()]
    assert header==[30,481,960] and len(windows)==481
    assert len(p)==30 and p[1:]==p[:0:-1] and min(p)==0 and sum(p)*30==S-46
    assert len(g)==16 and g[-1]<0
    last=0
    for a,b,c in windows:
        assert last==a<b and c<=0
        last=b
    assert last==960 and windows[0][2]==0
    return p,g,windows

def packing(windows,amount):
    # Every occupied window consumes strictly more than its integral left endpoint.
    budget=ceil_div(960*amount,S)-1
    dp=[0]
    for i in range(1,budget+1):
        dp.append(min([0]+[c+dp[i-a] for a,b,c in windows if 0<a<=i]))
    return dp[-1]

def h(q):
    if q.u==0:
        return exact(0)
    return -q*q.log()

def show(q):
    return f"[{q.l*10**16//Q}, {ceil_div(q.u*10**16,Q)}] times 10^-16"

def bounds(cutoff):
    p,g,windows=read_data()
    core=[d for d in range(30) if radius(d)<=cutoff]
    total=30*sum(p[d] for d in core)
    assert 0<total<S
    cap=packing(windows,total)
    price=30*sum(g[radius(d)] for d in core)
    z=frac(total,S)
    hn=exact(30).log()
    hxy=30*sum(h(frac(p[d],total)) for d in core)
    hard=frac(price+cap,total)+3*z.log()-hxy-2*hn
    # Component law conditioned on label 0, parametrized by cyclic displacement.
    row=[exact(0)]*30
    hq=exact(0)
    for d in core:
        weights=[(rho[radius(x)]*rho[radius(x+d)])**2 for x in range(30)]
        den=total*sum(weights)
        for x,k in enumerate(weights):
            mass=frac(30*p[d]*k,den)
            row[x]=row[x]+mass
            hq=hq+h(mass)
    assert sum(row).subset(Interval(Q-10**5,Q+10**5))
    soft=2*hxy-2*hn-3*hq+4*sum(h(t) for t in row)
    assert soft.l>0
    return hard,soft,hard/soft

if __name__=='__main__':
    for i in range(7,16):
        lo,hi,ratio=bounds(i)
        if i==11:
            assert lo.l*10**16>=8640533896239206*Q
            assert hi.u*10**16<=4315248166884456*Q
            assert ratio.l*10**14>200232606841648*Q
        print(f"d <= {i}, T >= {show(lo)}, tau <= {show(hi)}, quotient >= {show(ratio)}")

