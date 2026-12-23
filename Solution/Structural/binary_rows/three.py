"""Independent rational 3-by-2 obstruction, using only Python integer arithmetic."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"binary"))
from intervals import Interval, Q, ceil_div, exact

if not __debug__:
    raise RuntimeError("assertions required")

p=[46840143140706,5791024111440,298300922718,113965158952,
   5094882825317,41861683840866]
q=[2085436414641,2700032686342,28227466400,75454428686,2383537477552,39466813882803]
u=[i-j for i,j in zip(p,q)]
assert min(q+u)>0
N=sum(p)
def h(i):
    if not i:return exact(0)
    x=Interval(i*Q//N,ceil_div(i*Q,N))
    return -x*x.log()
def marg(q):
    return sum(h(q[j]+q[j+1]) for j in (0,2,4))+h(sum(q[::2]))+h(sum(q[1::2]))
def B(q):return 2*marg(q)-h(sum(q))
joint=sum(map(h,p))
L=joint+marg(p)
posterior=sum(map(h,q+u))-joint
soft=B(q)+B(u)-L-3*posterior
cost=[B([x if i>>j&1 else 0 for j,x in enumerate(p)]) for i in range(64)]
def partitions(n):
    if not n:
        yield exact(0)
        return
    i=n
    while i:
        if i&(n&-n):
            for v in partitions(n^i):yield cost[i]+v
        i=(i-1)&n
allparts=[v-L for v in partitions(63)]
assert len(allparts)==203 and soft.l>0
lower=min(v.l for v in allparts)
assert lower*10**11 > soft.u*181878215613
print("All 203 partitions checked. Ratio greater than 1.81878215613.")

