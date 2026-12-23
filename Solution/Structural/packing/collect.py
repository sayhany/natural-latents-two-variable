"""Check the family indices, coverage accounting and slacks of a run log.
The full arithmetic check is verify.cpp. This script checks its receipts.
"""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions required")

def collect(folder, n0, r):
    expected=[(d,run,gap) for d in range(r-1,-1,-1)
              for run,gap in [(n0,0)]+[(1,g) for g in range(1,n0) if g!=n0-2]
                           +[(h,0) for h in range(2,n0)]]
    paths=list(map(Path,sys.argv[1:])) or [folder/'receipt.txt']
    lines=[line.split() for path in paths for line in path.read_text().splitlines()]
    assert len(lines)==len(expected)==(2*n0-3)*r
    nodes=leaves=trivial=depth=0
    margin=2**63-1
    for j,line in enumerate(sorted(lines,key=lambda t:int(t[0]))):
        assert 12<=len(line)<=13
        i,d,h,g,passed,n,k,l,s,t,m,x=line[:12]
        assert int(i)==j and (int(d),int(h),int(g))==expected[j] and passed=='PASS'
        assert int(n)==2*(int(k)+int(l))-1 and min(int(k),int(l))>=0
        assert int(x)>0 and 0<=int(m)<=n0*n0 and int(s)>=int(t)>=int(k)
        nodes+=int(n)
        leaves+=int(k)
        trivial+=int(l)
        margin=min(margin,int(x))
        depth=max(depth,int(m))
    print(len(expected),"families accounted for")
    print(nodes,"nodes,",leaves,"arithmetic leaves,",trivial,"infeasible leaves")
    print("max depth",depth,"minimum extra margin",margin,"grid units")

if __name__=="__main__":
    collect(Path(__file__).resolve().parent,30,12)
