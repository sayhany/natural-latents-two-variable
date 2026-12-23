"""Second part of the balanced-bit proof. All decisions use integers."""

from bisect import bisect_right
from itertools import product
from pathlib import Path
import subprocess
import sys

S = 1 << 40
GRID = 512
ROOT = Path(__file__).resolve().parent


class Trial:
    def __init__(self, name):
        t = iter(map(int, name.read_text().split()))
        n, count = next(t), next(t)
        self.theta, self.lo, self.hi, self.left, self.right, self.lam, self.v = [
            next(t) for _ in range(7)
        ]
        assert self.lam >= 0
        self.x, self.h, self.w = [], [], []
        for _ in range(n):
            x, _, _, h, k, r = (next(t) for i in range(6))
            self.x.append(x)
            self.h.append(h)
            self.w.append(k - 3 * r)
        extra = (
            (n // 2) * (n // 2 + 1) // 2
            if name.parent.parent.name == "symmetric"
            else 0
        )
        tail = list(t)
        self.delta = tail.pop() if name.parent.parent.name == "skew" else 0
        assert len(tail) == count * (2 + 2 * n) + extra

    def value(self, m):
        """Constant term at fourth moment m, in units 1/S^3."""
        return (
            self.v * S * S
            + self.left * S * (self.lo - m)
            + self.right * S * (m - self.hi)
            + self.lam * (m - self.lo) * (m - self.hi)
        )

    def interpolate(self, x, field=None):
        if field is None:
            field = self.h
        j = min(len(self.x) - 2, bisect_right(self.x, x) - 1)
        a, b = self.x[j : j + 2]
        assert a <= x <= b and a < b
        return (field[j] * (b - x) + field[j + 1] * (x - a)) // (b - a)


def check(names, stream):
    trials = [Trial(name) for name in names]
    grid = set(range(0, S + 1, S // GRID))
    for t in trials:
        grid.update(x for x in t.x if x > 0)
    nodes = []
    for x in sorted(grid):
        den = S * S + 3 * x * x
        nodes.append(
            (S**3 // den, x**4 // (S * den), [t.interpolate(x) for t in trials])
        )

    splits = leaves = empty = 0
    minimum = None

    def visit(a, b, l, h):
        nonlocal splits, leaves, empty, minimum
        line = next(stream)
        if line == "a":
            q = (a + b) // 2
            assert a < q < b
            splits += 1
            visit(a, q, l, h)
            visit(q, b, l, h)
            return
        if line == "m":
            q = (l + h) // 2
            assert l < q < h
            splits += 1
            visit(a, b, l, q)
            visit(a, b, q, h)
            return
        if line == "empty":
            assert 3 * l > S - a or 9 * b * h < (S - b) ** 2
            empty += 1
            return
        L, K, *w = map(int, line.split())
        assert len(w) == len(trials) and min(w) >= 0 and sum(w) == S
        leaves += 1
        # Scale S^4. The endpoints suffice for a convex quadratic in m.
        c = max(
            sum(v * t.value(y) for v, t in zip(w, trials)) - K * y * S * S
            for y in (l, h)
        )
        # -second derivative of L U + K F, multiplied by 6S.
        curve = max(0, 36 * L, -9 * L - 5 * K)
        step = 48 * GRID * GRID
        error = (S**3 * curve + step - 1) // step
        for theta in (a, b):
            coeff = [
                (i, 2 * S * v * (t.theta - theta))
                for i, (v, t) in enumerate(zip(w, trials))
                if v
            ]
            bias = (
                c
                + error
                + sum(max(0, r) for i, r in coeff)
                + (max(0, L) + max(0, K)) * S * S
            )
            for u, f, hh in nodes:
                total = (
                    bias
                    + (L * (u - theta) + K * f) * S * S
                    + sum(r * hh[i] for i, r in coeff)
                )
                assert total < 0, (a, b, l, h, total)
                if minimum is None or -total < minimum:
                    minimum = -total

    visit(19 * S // 64, 59 * S // 64, 0, S // 4)
    assert next(stream, None) is None and leaves + empty == splits + 1
    print(
        "PASS",
        len(names),
        "certificates,",
        len(nodes),
        "knots,",
        leaves,
        "leaves,",
        empty,
        "empty boxes. Margin in units 1/S^4:",
        minimum,
    )


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(
            "Run with Python assertions enabled and the verifier executable as argument."
        )
    for subdir, flags in [(ROOT, []), (ROOT / "symmetric", ["--symmetric"])]:
        stream = iter((subdir / "cover.txt").read_text().splitlines())
        names = [subdir / "data" / ("%02d.txt" % i) for i in range(int(next(stream)))]
        subprocess.run([sys.argv[1], *flags, *names], check=True)
        check(names, stream)
