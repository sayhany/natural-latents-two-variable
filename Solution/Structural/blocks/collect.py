"""Check the family indices, coverage accounting and slacks of a run log.
The full arithmetic check is verify.cpp. This script checks its receipts.
"""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions required")

expected=[(d,run,gap) for d in range(15,-1,-1)
          for run,gap in [(30,0)]+[(1,g) for g in range(1,30) if g!=28]
                       +[(h,0) for h in range(2,30)]]
paths=list(map(Path,sys.argv[1:])) or [Path(__file__).with_name('receipt.txt')]
lines=[line.split() for path in paths for line in path.read_text().splitlines()]
assert len(lines)==len(expected)==912
nodes=leaves=trivial=depth=0
margin=2**63-1
for j,line in enumerate(sorted(lines,key=lambda t:int(t[0]))):
    assert 12<=len(line)<=13
    i,d,h,g,passed,n,k,l,s,t,m,x=line[:12]
    assert int(i)==j and (int(d),int(h),int(g))==expected[j] and passed=='PASS'
    assert int(n)==2*(int(k)+int(l))-1 and min(int(k),int(l))>=0
    assert int(x)>0 and 0<=int(m)<=900 and int(s)>=int(t)>=int(k)
    nodes+=int(n)
    leaves+=int(k)
    trivial+=int(l)
    margin=min(margin,int(x))
    depth=max(depth,int(m))
print("912 families accounted for")
print(nodes,"nodes,",leaves,"arithmetic leaves,",trivial,"infeasible leaves")
print("max depth",depth,"minimum extra margin",margin,"grid units")
