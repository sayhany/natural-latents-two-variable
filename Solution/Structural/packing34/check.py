"""Check the exact scalar bounds for this grid, then the family receipt."""
from hashlib import sha256
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent))
from packing.rational import bounds, show, Q
from packing.collect import collect
from merge import rows, total

if not __debug__:
    raise RuntimeError("assertions required")
assert sha256((root/'grid.txt').read_bytes()).hexdigest() == \
    'cb292e4ef525416bf9c1b700b8bf346e5a39be85382d8bd20656bd456946d783'
lo,hi,ratio = bounds(root,34,13)
print(f"Hard price {show(lo)}, soft cost {show(hi)}, quotient {show(ratio)}")
assert lo.l*10**16 >= 8695459066887825*Q
assert hi.u*10**16 <= 4319663947321008*Q
assert ratio.l*10**16 > 20129943377379210*Q
if sys.argv[1:] != ['--scalar-only']:
    collect(root,34,13)
    if not sys.argv[1:]:
        main = rows([root / "receipt.txt"])
        for i, stem in [(812, "single"), (813, "split")]:
            assert total(i, rows([root / (stem + ".txt")])) == main[i]
        print("Both sets of 1,024 subtrees accounted for")
