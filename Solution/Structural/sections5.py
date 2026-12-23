"""Sharp section dual for the five-symbol source. Integer interval logs."""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/"binary"))
from intervals import Q,log_point

if not __debug__:
    raise RuntimeError("assertions required")

def code(A):
    return tuple(sorted(filter(int, ((4*((A[0]>>i)&1) + 2*((A[1]>>i)&1)
                                    + ((A[2]>>i)&1)) for i in range(5)))))

def pairs():
    items = Counter()
    for i,j,k in product(range(1,32),repeat=3):
        row = code((i,j,k))
        col = code(((i>>1) | ((i&1)<<4), j, ((k<<1)&31) | (k>>4)))
        items[tuple(sorted((row,col)))] += 1
    assert sum(items.values()) == 31**3
    return items

@lru_cache(None)
def logbounds(n):
    return log_point(n*Q)

def upper(n,d):
    return logbounds(n)[1]-logbounds(d)[0]

@lru_cache(None)
def nlog(n,d):
    return n*upper(n,d) if n else 0

@lru_cache(None)
def masslog(K,labels,v,N):
    weights = [x*(60//k) for x,k in zip(v,K)]
    cells = [sum(w for w,bit in zip(weights,[4,2,1]) if mask&bit)
             for mask in labels]
    assert sum(cells) == 120*N  # both marginals
    return sum(nlog(y,60*N) for y in cells)

def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))

def test(row,col):
    K = tuple(sum(1 for z in row if z&i) for i in [4,2,1])
    assert min(K)>0 and K == tuple(sum(1 for z in col if z&i) for i in [4,2,1])
    labels = tuple(sorted(row+col))
    target = 3*logbounds(3)[0]-logbounds(2)[1]
    coeff = [k*w for k,w in zip(K,(1,2,1))]
    nodes = 0
    depth = 0
    def visit(a,b,c,N):
        nonlocal nodes,depth
        nodes += 1
        depth = max(depth,N.bit_length()-1)
        assert N<=2**15
        t = plus(plus(a,b),c)
        slopes = [upper(3*N*u,v) if v else 0 for u,v in zip(coeff,t)]
        for v in (a,b,c):
            S = 180*sum(x*s for x,s in zip(v,slopes))
            S += 2*masslog(K,labels,v,N)
            if S >= 60*N*target:
                break
        else:
            return
        ab,bc,ca = plus(a,b),plus(b,c),plus(c,a)
        visit(plus(a,a),ab,ca,2*N)
        visit(plus(b,b),ab,bc,2*N)
        visit(plus(c,c),ca,bc,2*N)
        visit(ab,bc,ca,2*N)
    visit((1,0,0),(0,1,0),(0,0,1),1)
    return nodes,depth

if __name__ == "__main__":
    table = pairs()
    assert table.pop(((3,6),(3,6))) == 5  # treated analytically
    count,depth = 0,0
    for row,col in sorted(table):
        n,d = test(row,col)
        depth = max(depth,d)
        count += n
    print("PASS",len(table),"cases,",count,"triangles, maximum depth",depth)

