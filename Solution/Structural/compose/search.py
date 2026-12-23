# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "numba"]
# ///
"""Floating-point side of the composition study.  See README.md here.  Nothing in this file is a proof.

For a latent with prior pi[i] and component marginals a[i, x], b[i, y], and a FIXED assignment of
the cells to rows g, the composition value is a concave program in

    q[g, i]   (each row sums to 1)          rho[g, i]   (each column sums to pi[i]):

    m = q^(1/4) rho^(3/4),  alpha_g = sum_i m[g, i] a[i, .],  beta_g = sum_i m[g, i] b[i, .],
    F = sum_z p_z [ln alpha_{g(z)}(x) + ln beta_{g(z)}(y)],
    value = -H(p) - H(pX) - H(pY) - 2 max F.

Usage (from this directory):
  uv run search.py points            rewrite points.json, the proposals verified by check.py
  uv run search.py binary            scan binary chord laws for the largest composition ratio
  uv run search.py cyclic            band assignments on the 34-symbol example
"""
import json, sys
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'lab'))
from fast import Source, H, mi, em, score_channel, fitted             # noqa: E402

Arr = np.ndarray


def value_and_gradient(p: Arr, a: Arr, b: Arr, asg: Arr, q: Arr, rho: Arr) -> tuple[float, Arr, Arr]:
    """F and its partial derivatives in q and rho."""
    k = q.shape[0]
    m = q ** 0.25 * rho ** 0.75
    al, be = m @ a, m @ b
    oh = (asg[None] == np.arange(k)[:, None, None]) * p[None]
    rx, cy = oh.sum(2), oh.sum(1)                                     # row and column masses of every block
    with np.errstate(divide='ignore', invalid='ignore'):
        F = np.where(rx > 0, rx * np.log(al), 0).sum() + np.where(cy > 0, cy * np.log(be), 0).sum()
        c = (rx / al) @ a.T + (cy / be) @ b.T
        return float(F), 0.25 * (rho / q) ** 0.75 * c, 0.75 * (q / rho) ** 0.25 * c


def certificate(F: float, Gq: Arr, Gr: Arr, pi: Arr) -> float:
    """First-order upper bound for max F from any positive point (F is concave and F(t x) = F(x) + 2 ln t)."""
    return F - 2 + Gq.max(1).sum() + (pi * Gr.max(0)).sum()


def repair(p: Arr, pi: Arr, a: Arr, b: Arr, asg: Arr, q: Arr, rho: Arr, eps: float = 1e-13, thr: float = 1e-7) -> tuple[Arr, Arr]:
    """Reset negligible entries of (q, rho) to tiny values whose ratio satisfies the stationarity
    inequalities, so that the first-order certificate is tight at an optimum on the boundary."""
    k = q.shape[0]
    m = q ** 0.25 * rho ** 0.75
    al, be = m @ a, m @ b
    oh = (asg[None] == np.arange(k)[:, None, None]) * p[None]
    with np.errstate(divide='ignore', invalid='ignore'):
        c = np.nan_to_num(oh.sum(2) / al) @ a.T + np.nan_to_num(oh.sum(1) / be) @ b.T
    big = (q > thr) & (rho > thr * pi[None])
    Gq = np.where(big, 0.25 * (rho / np.maximum(q, 1e-300)) ** 0.75 * c, 0)
    Gr = np.where(big, 0.75 * (q / np.maximum(rho, 1e-300)) ** 0.25 * c, 0)
    lam, mu = Gq.max(1), Gr.max(0)
    q, rho = q.copy(), rho.copy()
    for g in range(k):
        for i in range(len(pi)):
            if not big[g, i]:
                lo = (3 * c[g, i] / (4 * max(mu[i], 1e-300))) ** 4
                hi = (4 * max(lam[g], 1e-300) / max(c[g, i], 1e-300)) ** (4 / 3)
                t = np.sqrt(lo * hi) if lo <= hi else lo
                q[g, i] = eps
                rho[g, i] = max(t, 1e-30) * eps
    return q / q.sum(1, keepdims=True), rho * pi[None] / rho.sum(0, keepdims=True)


def solve(p: Arr, pi: Arr, a: Arr, b: Arr, asg: Arr, starts: int = 6, seed: int = 0, first: Arr | None = None) -> tuple[float, float, Arr, Arr]:
    """Maximize F for one assignment.  Returns (F, certified upper bound for max F, q, rho)."""
    k, n = int(asg.max()) + 1, len(pi)
    rng = np.random.default_rng(seed)

    def unpack(th: Arr) -> tuple[Arr, Arr]:
        tq, tr = th[:k * n].reshape(k, n), th[k * n:].reshape(k, n)
        q = np.exp(tq - tq.max(1, keepdims=True))
        u = np.exp(tr - tr.max(0, keepdims=True))
        return q / q.sum(1, keepdims=True), u / u.sum(0, keepdims=True) * pi[None]

    def neg(th: Arr) -> tuple[float, Arr]:
        q, rho = unpack(th)
        F, Gq, Gr = value_and_gradient(p, a, b, asg, q, rho)
        dq = q * (Gq - (q * Gq).sum(1, keepdims=True))
        dr = rho * (Gr - (rho * Gr).sum(0, keepdims=True) / pi[None])
        return -F, -np.concatenate([dq.ravel(), dr.ravel()])

    best = None
    for s in range(starts):
        th = rng.normal(size=2 * k * n) * (0.3 if s else 0.0)
        if s == 0 and first is not None:
            th = np.concatenate([first.ravel(), first.ravel()])
        res = minimize(neg, th, jac=True, method='L-BFGS-B', options={'maxiter': 20000, 'maxfun': 40000, 'ftol': 1e-16, 'gtol': 1e-11})
        q, rho = repair(p, pi, a, b, asg, *unpack(res.x))
        F, Gq, Gr = value_and_gradient(p, a, b, asg, q, rho)
        ub = certificate(F, Gq, Gr, pi)
        if best is None or F > best[0]:
            best = (F, ub, q, rho)
        if ub - F < 1e-7:
            break
    return best


def to_value(p: Arr, F: float) -> float:
    return -H(p) - H(p.sum(1)) - H(p.sum(0)) - 2 * F


def set_partitions(n: int):
    def rec(i: int, cur: list[int]):
        if i == n:
            yield tuple(cur)
            return
        for lab in range(max(cur, default=-1) + 2):
            yield from rec(i + 1, cur + [lab])
    yield from rec(0, [])


def chord_law(k: float, lam: float, t: float = 1.0) -> tuple[Arr, Arr, Arr, Arr, Arr]:
    """Olson's chord: components (A, b, c, 1) and (1, b, c, A) with A = k^2, c = t b and weights lam, 1 - lam.
    b is the positive root of the contact equation k^3 - (b + c) k^2 - b c (k + A + 1) = 0."""
    A = k * k
    w = k * k + k + 1
    y = (-(1 + t) * A + np.sqrt((1 + t) ** 2 * A * A + 4 * t * w * k ** 3)) / (2 * t * w)
    q1, q2 = np.array([[A, y], [t * y, 1.0]]), np.array([[1.0, y], [t * y, A]])
    q1, q2 = q1 / q1.sum(), q2 / q2.sum()
    p = lam * q1 + (1 - lam) * q2
    r = np.stack([lam * q1 / p, (1 - lam) * q2 / p])
    return p, np.array([lam, 1 - lam]), np.stack([q1.sum(1), q2.sum(1)]), np.stack([q1.sum(0), q2.sum(0)]), r


def binary_all(p: Arr, pi: Arr, a: Arr, b: Arr) -> list[tuple[float, float, tuple[int, ...], Arr, Arr]]:
    out = []
    for sp in set_partitions(4):
        F, ub, q, rho = solve(p, pi, a, b, np.array(sp).reshape(2, 2), starts=8)
        out.append((to_value(p, F), to_value(p, ub), sp, q, rho))
    return out


def main() -> None:
    mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'points':
        p, pi, a, b, r = chord_law(144 / 25, 0.5)
        rows = []
        for val, low, sp, q, rho in binary_all(p, pi, a, b):
            frac = lambda M: [[str(Fr(float(v)).limit_denominator(10 ** 30)) for v in row] for row in M]
            rows.append(dict(partition=list(sp), q=frac(q), rho=frac(rho), float_comp=val, float_cert=low))
            print(sp, 'value %.9f  first-order bound %.9f' % (val, low))
        (here / 'points.json').write_text(json.dumps(rows, indent=0))
        tau = score_channel(p, r)[0]
        print('tau %.9f  least bound / tau %.6f  I / tau %.6f' % (tau, min(d['float_cert'] for d in rows) / tau, mi(p) / tau))
    elif mode == 'binary':
        best = (0.0, None)
        for t in (1.0, 0.95, 0.9, 0.85, 0.8, 0.7):
            for lam in (0.5, 0.52, 0.56):
                for k in np.arange(4.5, 7.51, 0.05):
                    p, pi, a, b, r = chord_law(float(k), lam, t)
                    tau = score_channel(p, r)[0]
                    tau_em = score_channel(p, em(p, r, 0, 2000))[0]        # the chord should be a fixed point
                    out = binary_all(p, pi, a, b)
                    comp, low = min(o[0] for o in out), min(o[1] for o in out)
                    S = Source(p)
                    T = min(S.score(S.cells(np.array(sp).reshape(2, 2))) for sp in set_partitions(4))
                    if low / tau > best[0]:
                        best = (float(low / tau), (round(float(k), 2), lam, t))
                        print('k %.2f lam %.2f c/b %.2f  tau %.6f (iteration %.6f)  T/tau %.5f  I/tau %.5f  composition/tau %.5f  first-order bound %.5f' %
                              (k, lam, t, tau, tau_em, T / tau, mi(p) / tau, comp / tau, low / tau), flush=True)
        print('largest ratio found', best)
    elif mode == 'cyclic':
        L = (here.parent / 'packing34' / 'grid.txt').read_text().split('\n')
        N, rad, _, _ = map(int, L[0].split())
        P, wit = list(map(int, L[1].split())), list(map(int, L[3].split()))
        cd = lambda x, y: min(abs(x - y) % N, N - abs(x - y) % N)
        p = np.array([[P[cd(x, y)] if cd(x, y) < rad else 0 for y in range(N)] for x in range(N)], float)
        p /= p.sum()
        r = np.array([[[(float(wit[cd(x, i)]) * float(wit[cd(y, i)])) ** 2 for y in range(N)] for x in range(N)] for i in range(N)])
        r = em(p, np.where((p > 0)[None], r / r.sum(0, keepdims=True), 0), 0, 8000)
        tau = score_channel(p, r)[0]
        pi, a, b = fitted(p, r)
        S = Source(p)
        mask = p > 0
        print('tau %.9f   constant row: I/tau %.5f' % (tau, S.mi / tau), flush=True)

        def band(k: int, off: int) -> Arr:
            g = np.zeros((N, N), int)
            for x in range(N):
                for y in range(N):
                    d = (y - x) % N
                    d = d - N if d > N // 2 else d
                    g[x, y] = int(((2 * x + d + off) % (2 * N)) * k / (2 * N))
            return g

        for k in (2, 3, 4, 5, 6):
            score, off = min((S.score(S.cells(band(k, o))), o) for o in range(2 * N))
            asg = band(k, off)
            # start: every row uses the labels whose most likely cells it owns
            top = r.argmax(0)
            own = np.array([np.bincount(asg[mask & (top == i)], minlength=k).argmax() if (mask & (top == i)).any() else 0 for i in range(len(pi))])
            first = np.where(own[None] == np.arange(k)[:, None], 0.0, -6.0)
            F, ub, q, rho = solve(p, pi, a, b, asg, starts=3, first=first)
            print('%d arcs: code score/tau %.4f   composition value/tau %.5f   first-order bound %.5f' %
                  (k, score / tau, to_value(p, F) / tau, to_value(p, ub) / tau), flush=True)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
