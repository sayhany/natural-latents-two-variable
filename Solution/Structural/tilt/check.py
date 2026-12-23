"""Replay the certificate and combine inequalities with rational arithmetic."""
import sys
from pathlib import Path
import subprocess
from fractions import Fraction as F

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent))
from weighted.combine import check_cubic, race_price, compute, ceil_div

if not __debug__:
    raise RuntimeError("Assertions required")

def parse(path):
    rows = []
    with path.open() as src:
        for row in src:
            nums = list(map(int, row.split()))
            assert len(nums) == 7
            t, alpha, lam, xi, a, g, n = nums
            assert (10**6 <= t <= 30*10**6 and 0 < alpha < 10**6
                    and 0 < lam <= 10**6 and 0 <= xi <= 10**6)
            assert 3*10**6 <= a <= 24*10**6 and 3*a > 10**6+2*t
            assert 0 < g <= 10**9 and F(g,10**9) == race_price(F(a,10**6))
            assert 0 <= n <= 40
            planes = []
            for _ in range(n):
                plane = list(map(int, next(src).split()))
                assert len(plane) == 11 and max(map(abs,plane)) <= 50*10**6
                assert plane[0] >= 0 and min(plane[5:]) >= 0
                planes.append(plane)
            rows.append((nums,planes))
    return rows

def run(exe, rows):
    data = ''.join(' '.join(map(str,r))+'\n'
                   for row,planes in rows for r in [row]+planes)
    proc = subprocess.Popen([str(Path(exe).resolve()), '10'], text=True,
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    output,_ = proc.communicate(input=data)
    assert proc.returncode == 0
    received = output.splitlines()
    assert len(received) == len(rows)
    receipt = []
    total = [0]*3
    for (row,planes),line in zip(rows,received):
        items = line.split()
        assert len(items) == 13
        assert list(map(int,items[:7])) == row and items[7] == "PASS"
        counts = list(map(int,items[8:12]))
        assert min(counts) >= 0
        receipt.append(' '.join(items[:12])+'\n')
        for i in range(3):
            total[i] += counts[i]
    assert ''.join(receipt) == (root / 'receipt.txt').read_text()
    print("Verified",len(rows),"weights and",sum(len(r[1]) for r in rows),"planes")
    print("Nodes for planes, nodes for pairs, arithmetic leaves for pairs",total)

if __name__ == "__main__":
    check_cubic()
    rows = parse(root/'certificate.txt')
    c = compute([row[:5] for row,_ in rows])
    assert c < F(59221045396,10**10)
    if len(sys.argv) == 2:
        run(sys.argv[1],rows)
    elif len(sys.argv) == 1:
        print("Algebra only. The inequalities in the certificate are assumed.")
    else:
        raise SystemExit("usage: python3 -B check.py [verifier]")
    print("Combined upper bound below",F(ceil_div(10**10*c.numerator,c.denominator),10**10))

