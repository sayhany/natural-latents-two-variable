"""Import only the price, grid and enclosure endpoints from Olson PR 1.
Usage: python3 input.py path/to/lower-bound/data > input.txt
"""
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

folder = Path(sys.argv[1])
def load(name):
    file = folder / (name + ".json")
    print(name, hashlib.sha256(file.read_bytes()).hexdigest(), file=sys.stderr)
    return json.loads(file.read_bytes())

law = load("law")
price = load("price_v4")
transfer = load("transfer")
S = 2**52
def unit(v):
    t = F(v)*S
    assert int(t) == t
    return int(t)

n = law['n']
p = law['p_int']
assert n == 30 and len(p) == n and law["denom_log2"] == 52
assert p[1:] == p[:0:-1] and min(p) == 0 and sum(p)*n == S-46
assert S*F(transfer["delta"]) < 240 and S*F(transfer["error"]) < 39000
lo, hi, scale = price['lo'], price['hi'], price['U2']
g = list(map(unit, price['gamma']))
f = list(map(unit, price['phi']))
assert lo[0] == f[0] == 0 and hi[-1] == scale and hi[:-1] == lo[1:]
assert all(a < b for a,b in zip(lo,hi)) and len(f) == len(lo) == len(hi)
assert g[-1] < 0 and len(g) == n//2+1

# Real-valued packing, with the unassigned mass split into free small pieces.
cost = [0]
for s in range(1, scale):
    cost.append(min([0]+[c+cost[s-a] for c,a in zip(f,lo) if 0 < a <= s]))
total = n * (2*sum(g) - g[0] - g[-1])
numerator = F(total+cost[-1], S) - sum(F(law[key+'_up']) for key in ('HXY','HX','HY'))
ratio = numerator/F(law["tau_up"])
assert ratio == F(price["conditional_ratio_lower"]) and ratio > F("2.0012323023")
print(f"conditional lower ratio = {ratio}", file=sys.stderr)
print(n, len(f), scale)
print(*p)
print(*g)
for a,b,c in zip(lo,hi,f):
    print(a,b,c)
