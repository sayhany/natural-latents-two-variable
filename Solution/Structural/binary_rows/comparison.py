"""A separate real-ball replay of the full binary-column upper certificate.
This proof uses common tilts and convexity, with no curvature bound.
"""

from flint import arb as R, ctx
from pathlib import Path
import lzma

if not __debug__:
    raise RuntimeError("assertions required")
ctx.prec = 128
S = 2**55
c = R("1.8187821830137466")
zero = R(0)
cases = [0] * 8
nodes = 0
dictionaries = 0
intervals = 0
deepest = 0


def h(r):
    if r == 0 or r == 1:
        return zero
    return -r * r.log() - (1 - r) * (1 - r).log()


def check_exclusion(box):
    (p0, p1), (f0, f1), (g0, g1) = box
    if f0 + g0 >= S:
        return 1
    if all(
        (j - 9999) * S <= a * 10**9 < b * 10**9 <= (j + 9999) * S
        for j, (a, b) in zip((467394845, 103723998, 96218031), box)
    ):
        return 2

    # Use monotone endpoints for the roots, including boxes touching zero.
    def root(m):
        return (R(m) / S).root(3)

    def powers(lo, hi):
        return root(lo), root(hi), root(S - hi), root(S - lo)

    x, u, X, U = powers(f0, f1)
    y, v, Y, V = powers(g0, g1)
    a = U * V + u * v
    if U * v * a < x * x * Y * Y or u * V * a < X * X * y * y:
        return 3
    if any(z**3 * (1 + c) > 2 for z in (X * X * y + x * x * Y, y * y * X + Y * Y * x)):
        return 4
    if 25 * ((R(S - f0) * g1).sqrt() + (R(S - g0) * f1).sqrt()) <= S:
        return 5
    if any(
        h(R(p1) / S) * a * a < 2 * (c - 1) * X * y * x * Y * R(lo) * (S - hi) / S**2
        for lo, hi in box[1:]
    ):
        return 6
    raise ValueError(box)


def check_mixture(box, rows):
    global intervals
    p, f, g = mid = [R((a + b) // 2) / S for a, b in box]
    assert 0 < p < 1 and 0 < f < 1 and 0 < g < 1
    gap = []
    for a, b in zip(box, mid):

        def kl(q):
            return -h(q) - q * b.log() - (1 - q) * (1 - b).log()

        gap.append(max(kl(R(q) / S).upper() for q in a))
    penalty = c * max(
        (
            -h(z)
            - z * p.log()
            - (1 - z) * (1 - p).log()
            + 2 * ((1 - z) * gap[1] + z * gap[2])
        ).upper()
        for z in [R(u) / S for u in box[0]]
    )
    # Mixture rows are (prior, low error, high error, mean tangent, weight)
    assert all(
        len(t) == 5 and all(0 < i < S for i in t[:4]) and 0 < t[4] <= S for t in rows
    )
    assert sum(t[4] for t in rows) == S
    costs = []
    for t in rows:
        a, b, d, u, w = [R(i) / S for i in t]

        def L(x, y, z):
            return -x.log() - 2 * y.log() - (c - 1) * z.log()

        low = (L(1 - a, 1 - b, 1 - u), L(1 - a, b, u), -w)
        high = (L(a, d, 1 - u), L(a, 1 - d, u), -w)
        split = (low[0], high[1], w)
        cross = (high[0], low[1], w)
        costs.append([(w * x, w * y, z) for x, y, z in (low, high, split, cross)])

    def power(x):
        return x ** (R(2) / 3)

    a, b, d, e = map(power, [1 - f, f, g, 1 - g])
    coef = [
        (1 - p) * a**3 + p * d**3,
        3 * ((1 - p) * a * a * b + p * d * d * e),
        3 * ((1 - p) * a * b * b + p * d * e * e),
        (1 - p) * b**3 + p * e**3,
    ]
    M = list(map(float, coef))

    def trial(r):
        # Search code can only suggest the positive scalar t.
        A, B, F, G = [(i - 3 * r) * v for i, v in enumerate(M)]
        l, u = 0.0, 1.0
        for _ in range(50):
            t = (l + u) * 0.5
            v = 1 - t
            if ((G * t + F * v) * t + B * v * v) * t + A * v * v * v > 0:
                u = t
            else:
                l = t
        return R(t) / R(1 - t)

    def segment(l, hl, r, hr, depth):
        global intervals
        intervals += 1
        x = (l + r) / 2
        hh = h(x)
        t = trial(float(x))
        assert t > 0
        val = (1 - p) * (a + b * t) ** 3 + p * (d + e * t) ** 3
        a0 = penalty + c * val.log()
        b0 = a0 - 3 * c * t.log()
        z0 = -2 * c
        # Pick any one feasible row action per hard model, then keep
        # that action and the soft trial fixed on the whole segment.
        for options in costs:
            u, v, k = min(
                options, key=lambda q: float((1 - x) * q[0] + x * q[1] + hh * q[2])
            )
            a0 += u
            b0 += v
            z0 += k
        assert z0 < 0
        if (1 - l) * a0 + l * b0 + z0 * hl < 0 and (1 - r) * a0 + r * b0 + z0 * hr < 0:
            return
        assert depth < 68, (box, l, t, (1 - l) * a0 + l * b0 + z0 * hl)
        segment(l, hl, x, hh, depth + 1)
        segment(x, hh, r, hr, depth + 1)

    segment(zero, zero, R(1), zero, 0)


def replay(lines, box, depth=0):
    global nodes, dictionaries, deepest
    assert depth <= 100
    deepest = max(deepest, depth)
    nodes += 1
    t = next(lines).split()
    if t == ["X"]:
        cases[check_exclusion(box)] += 1
    elif len(t) == 2 and t[0] == "C":
        n = int(t[1])
        assert 0 < n <= 10000
        cases[7] += 1
        dictionaries += n
        check_mixture(box, [list(map(int, next(lines).split())) for _ in range(n)])
    else:
        assert len(t) == 1 and t[0] in ("0", "1", "2")
        i = int(t[0])
        l, r = box[i]
        assert r - l > 1
        x = (l + r) // 2
        cases[0] += 1
        for v in ((l, x), (x, r)):
            replay(lines, box[:i] + [v] + box[i + 1 :], depth + 1)


if __name__ == "__main__":
    path = Path(__file__).with_name("certificate.txt.xz")
    with lzma.open(path, "rt", encoding="ascii") as inp:
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    replay(
                        inp,
                        [
                            (S * t // d, S * (t + 1) // d)
                            for t, d in ((i, 8), (j, 4), (k, 4))
                        ],
                    )
            print(i + 1, "quarters complete", nodes, intervals, flush=True)
        assert not inp.read().strip()
    print("boxes", nodes, "max depth", deepest, "counts", *cases)
    print("dictionaries", dictionaries, "row intervals", intervals)
    print("PASS")
