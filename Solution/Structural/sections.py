"""Exact block comparison in Sections.md. Standard library only."""
from fractions import Fraction
from math import prod

if not __debug__:
    raise RuntimeError("assertions required")

cells = [(x,(x+d)%5,1 if d else 4) for x in range(5) for d in (0,1,-1)]

def cost(mask):
    r,c = [0]*5,[0]*5
    k = 0
    for z,(i,j,v) in enumerate(cells):
        if mask >> z & 1:
            r[i] += v
            c[j] += v
            k += int(i==j)
    m = sum(r)
    return k,m-4*k,Fraction(m**m,prod(a**(2*a) for a in r+c))

P = Fraction(12**12,6**24*5**20)
Q = Fraction(1,7)
assert cost(63) == (2,4,P)  # rows 0 and 1
active = 0
for mask in range(1,1<<15):
    k,l,C = cost(mask)
    bound = P**k * Q**(2*l-4*k)
    assert C**2 >= bound
    if C**2 == bound:
        assert (k,l) == (2,4)
        active += 1
assert active == 30
assert 18**3 > 5**5
print("PASS",1<<15,"masks including empty,",active,"positive tight masks")


# Integer dynamic program for the exact deterministic optimum. Scale
# each cost by D^m, where D is a multiple of all row and column
# counts to the fourth power. Every partition has total count 30.
D = 60**4
def scaled(mask):
    k,l,x = cost(mask)
    v = x*D**(4*k+l)
    assert v.denominator == 1
    return v.numerator

C = [scaled(m) for m in range(1<<15)]
best = {}
def hard(m):
    if not m:
        return 1
    if m in best:
        return best[m]
    first = m&-m
    left = m^first
    part = left
    ans = C[m]
    while part:
        part = (part-1)&left
        ans = min(ans,C[first|part]*hard(left^part))
    best[m] = ans
    return ans

parts = [28677,314,3776]
assert sum(parts)==(1<<15)-1==parts[0]|parts[1]|parts[2]
v = hard((1<<15)-1)
assert v == prod(C[i] for i in parts)
U = Fraction(v,D**30)
assert U**2>P**5
print("optimal product",U)
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/"binary"))
from intervals import exact,Q as units,ceil_div,dec
def report(name,r):
    print(name,"in units of 10^-24",r.l*10**24//units,ceil_div(r.u*10**24,units))
two,three,five = [exact(i).log() for i in [2,3,5]]
section = 7*two/3-three
fractional = three+10*two/3-5*five/3
gap = U**2/P**5
answer = fractional+(exact(gap.numerator).log()-exact(gap.denominator).log())/60
report("section",section)
report("fractional",fractional)
report("hard",answer)
assert section.u<fractional.l<fractional.u<answer.l

