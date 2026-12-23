# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "numba"]
# ///
"""Small non-symmetric ripples of the best symmetric law on n symbols at momentum m: uv run circle_ripple.py n m, after
circle_finite.py n.

All codes found at any amplitude are scored at every amplitude, so the printed T/tau is an upper estimate. Floating point only."""
import sys
import numpy as np
from scipy.linalg import eigh
from numba import njit
import circle_second as S2
from fast import Source
n, m = int(sys.argv[1]), int(sys.argv[2]); i = np.arange(n); D = (i[None] - i[:, None]) / n
xl = lambda v: v * np.log(np.maximum(v, 1e-300))


def tau(p, r, tol=1e-12):
    last = 9
    for it in range(20000):
        q = r * p; pi = q.sum((1, 2)); a = q.sum(2) ** (2 / 3); b = q.sum(1) ** (2 / 3)
        t = np.einsum('v,vx,vy->vxy', pi ** (-1 / 3), a, b); R = t.sum(0); r = t / R
        if it % 25 == 0:
            q = r * p; v = 2 * -xl(p).sum() + xl(p.sum(1)).sum() + xl(p.sum(0)).sum() + 3 * xl(q).sum() - 2 * xl(q.sum(2)).sum() - 2 * xl(q.sum(1)).sum() + xl(q.sum((1, 2))).sum()
            if abs(last - v) < tol: break
            last = v
    return v, r


@njit(cache=True)
def cyc(W, n, kmax):
    """least cost of a cyclic partition into 2..kmax arcs; W[s, l] = cost of the arc starting at s with l symbols"""
    best = np.full(kmax + 1, 1e9)
    for s0 in range(n // 2):
        f = np.full((kmax + 1, n + 1), 1e9); f[0, 0] = 0
        for k in range(1, kmax + 1):
            for e in range(k, n + 1):
                m = 1e9
                for l in range(1, e + 1):
                    v = f[k - 1, e - l] + W[(s0 + e - l) % n, l]
                    if v < m: m = v
                f[k, e] = m
            if f[k, n] < best[k]: best[k] = f[k, n]
    return best


def hard(p):
    out = []
    for P in (p, p.T):
        cum = np.concatenate([np.zeros((1, n)), np.cumsum(np.concatenate([P, P]), 0)]); W = np.zeros((n, n + 1))
        for l in range(1, n + 1): J = cum[i + l] - cum[i]; W[:, l] = xl(J.sum(1)) - 2 * xl(J).sum(1)
        base = xl(p).sum() - xl(P.sum(1)).sum() - xl(P.sum(0)).sum() + 2 * xl(P.sum(0)).sum()
        out.append(base + cyc(W, n, 6)[2:])
    return np.min(out, 0)


p0 = np.load('sym_%d.npy' % n); p0 /= p0.sum(); sv = np.interp(i / n, np.r_[S2.d, 1], np.r_[S2.s, S2.s[0]])
r0 = np.stack([np.outer(np.roll(sv, v), np.roll(sv, v)) for v in range(n)]); r0 /= r0.sum(0)
A = sum(S2.Q_code(m, k, sw)[0] for k in (3, 4) for sw in (False, True)) / 4 - S2.c * S2.Q_tau(m)
v = eigh(A, S2.common(0)[0])[1][:, -1]; prof = sum(v[j] * np.exp(2j * np.pi * l * D) for j, l in enumerate(S2.ls)); u = (np.exp(2j * np.pi * m * i / n)[:, None] * prof).real; u /= np.abs(u).max()
X = np.repeat(i[:, None], n, 1); mid = (2 * X + ((i[None] - X + n // 2) % n - n // 2)) % (2 * n)


def score(p, G):
    k = G.max() + 1; a = np.zeros((k, n)); b = np.zeros((k, n)); np.add.at(a, (G, X), p); np.add.at(b, (G, X.T), p)
    return xl(p).sum() + xl(p.sum(1)).sum() + xl(p.sum(0)).sum() + xl(a.sum(1)).sum() - 2 * xl(a).sum() - 2 * xl(b).sum()


ams = (0., .005, .01, .015, .02, .03, .05); laws = {}; pool = {}
for am in ams: p = p0 * (1 + am * u); p /= p.sum(); laws[am] = (p, tau(p, r0)[0], hard(p).min())
for am in ams[::-1]:
    p, t, h = laws[am]; S = Source(p); c = []
    for k in (3, 4, 5):
        for sh in range(0, n // k + 1, max(1, n // 32)):
            for G in (((X + sh) % n) * k // n, ((X.T + sh) % n) * k // n, ((mid + 2 * sh) % (2 * n)) * k // (2 * n)): c.append(S.polish(S.cells(G).astype(np.int64), 7))
    for k in (3, 4, 5):
        for j in range(6): c += [S.sa(k, 200 * n * n, 10 * k + j), S.det_anneal(k, 10 * k + j)]
    for val, g in c: G = S.matrix(np.unique(g, return_inverse=True)[1]).astype(int); G = np.maximum(G, 0); pool[G.tobytes()] = G
G = list(pool.values()); one = [bool((g == g[:, :1]).all() or (g == g[:1]).all()) for g in G]; T0 = np.array([score(laws[0.][0], g) for g in G]) / laws[0.][1]
print('n %d momentum %d codes %d, base arcs %.7f' % (n, m, len(G), laws[0.][2] / laws[0.][1]), flush=True)
for am in ams:
    p, t, h = laws[am]; T = np.array([score(p, g) for g in G]) / t; j = T.argmin(); q = min(T[j], h / t)
    print('n %d m %d amplitude %.3f  arcs %.7f  all codes %.7f  change from base %+.7f | best code one-coordinate %s, its value at the base %.6f' % (n, m, am, h / t, q, q - laws[0.][2] / laws[0.][1], one[j] if T[j] < h / t else 'arc', T0[j]), flush=True)
