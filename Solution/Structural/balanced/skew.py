"""Three-dimensional moment comparison. Run with assertions enabled."""

from cover import Trial, S, ROOT
import subprocess
import sys

GRID = 1024


def empty_box(a, b, p, q, l, h):
    # t in [(1-b)/3,(1-a)/3], here all endpoints are in units 1/S.
    # h < (1-b)^2/(9b)+27p^2/(1-a)
    # l > (1-a)/3 - 48 p^2/(4b-1)
    assert 4 * b > S and a < S
    return (9 * b * h - (S - b) ** 2) * (S - a) < 243 * b * p * p or (3 * l - S + a) * (
        4 * b - S
    ) > -144 * p * p


def check(names, stream):
    trials = [Trial(name) for name in names]
    grid = set(range(-S, S + 1, S // GRID))
    for t in trials:
        grid.update(t.x)
    nodes = []
    for x in sorted(grid):
        den = S * S + 3 * x * x
        nodes.append(
            (
                x,
                S**3 // den,
                x**4 // (S * den),
                S * S * x // den,
                [(t.interpolate(x), t.interpolate(x, t.w)) for t in trials],
            )
        )
    splits = leaves = empty = 0
    minimum = None

    def visit(box):
        nonlocal splits, leaves, empty, minimum
        line = next(stream)
        if line in ("a", "d", "m"):
            k = 2 * "adm".index(line)
            z = (box[k] + box[k + 1]) // 2
            assert box[k] < z < box[k + 1]
            splits += 1
            left, right = box.copy(), box.copy()
            left[k + 1] = right[k] = z
            visit(left)
            visit(right)
            return
        a, b, p, q, l, h = box
        if line == "empty":
            assert empty_box(*box), box
            empty += 1
            return
        L, K, R, Z, *w = map(int, line.split())
        assert len(w) == len(trials) and min(w) >= 0 and sum(w) == S
        leaves += 1
        terms = [(i, v, t) for i, (v, t) in enumerate(zip(w, trials)) if v]
        c = max(
            sum(v * t.value(m) for i, v, t in terms) - K * m * S * S for m in (l, h)
        )
        # All numbers compared at scale S^4. Uniform rounding allowance
        # for all four corners in the first two coordinates.
        curve = max(0, 36 * L, -9 * L - 5 * K) + 24 * abs(R)
        step = 48 * GRID * GRID
        bias = (
            c
            + (S**3 * curve + step - 1) // step
            + (max(0, L) + max(0, K) + max(0, R)) * S * S
            + sum(
                2 * S * v * (max(0, t.theta - a) + max(0, q - t.delta))
                for i, v, t in terms
            )
        )
        factors = [(i, 2 * v, t.theta, t.delta) for i, v, t in terms]
        best = None
        for x, u, f, xu, prices in nodes:
            # Group the affine terms in theta and delta before maximizing.
            base = S * (L * u + K * f + R * xu + Z * x)
            dt = -L * S
            dd = (8 * Z - R) * S
            for i, v, s, d in factors:
                h1, w1 = prices[i]
                h1 *= v
                w1 *= v
                base += s * h1 - d * w1
                dt -= h1
                dd += w1
            bound = base + dt * (a if dt < 0 else b) + dd * (p if dd < 0 else q)
            if best is None or best < bound:
                best = bound
        total = bias + S * best
        assert total < 0, (box, total)
        if minimum is None or -total < minimum:
            minimum = -total

    visit([19 * S // 64, 59 * S // 64, 0, S // 32, 0, S // 4])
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
            "Run with assertions enabled and the verifier executable as argument."
        )
    subdir = ROOT / "skew"
    stream = iter((subdir / "cover.txt").read_text().splitlines())
    counts = list(map(int, next(stream).split()))
    assert len(counts) == 2 and min(counts) > 0
    names = []
    for n, path, flags in zip(counts, [subdir, ROOT], [["--skew"], []]):
        data = [path / "data" / ("%02d.txt" % i) for i in range(n)]
        subprocess.run([sys.argv[1], *flags, *data], check=True)
        names.extend(data)
    check(names, stream)
