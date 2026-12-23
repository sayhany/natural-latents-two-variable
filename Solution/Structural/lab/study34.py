"""Floating-point study of rounding bounds on the 34-symbol cyclic example.

Nothing here is a proof.  It reproduces the numbers in ../CutMerge.md.
Usage:  python3 -B study34.py            (NumPy only)
        python3 -B study34.py --contraction   (adds the SciPy local searches)
"""
import sys, warnings
from pathlib import Path
import numpy as np
warnings.filterwarnings('ignore')
sys.path.insert(0, str(Path(__file__).resolve().parent))
from lab import H, mi, score_channel, em, hard_score, hard_search

root = Path(__file__).resolve().parent.parent / 'packing34' / 'grid.txt'
L = root.read_text().split('\n')
N, rad, _, _ = map(int, L[0].split())
P = list(map(int, L[1].split()))
rho = list(map(int, L[3].split()))
cd = lambda x, y: min(abs(x - y) % N, N - abs(x - y) % N)
p = np.array([[P[cd(x, y)] if cd(x, y) < rad else 0 for y in range(N)] for x in range(N)], float)
p /= p.sum()
rr = np.array([[[(float(rho[cd(x, i)]) * float(rho[cd(y, i)])) ** 2 for y in range(N)]
                for x in range(N)] for i in range(N)])
rr /= rr.sum(0, keepdims=True)
rr = np.where((p > 0)[None], rr, 0)
mask = p > 0

e0, h0 = score_channel(p, rr)
r0 = em(p, rr, 0, 8000)                      # polish the witness to a fitted stationary point
tau, HVZ = score_channel(p, r0)
print(f"witness score {e0:.10f}; after EM {tau:.10f}; H(V|Z) {HVZ:.5f}; I(X;Y) {mi(p):.5f}")

def band(k, off):
    g = np.zeros((N, N), int)
    for x in range(N):
        for y in range(N):
            d = (y - x) % N
            if d > N // 2:
                d -= N
            g[x, y] = int(((2 * x + d + off) % (2 * N)) * k / (2 * N))
    return g

def best_band(k):
    return min(((hard_score(p, band(k, o)), o) for o in range(2 * N)))

def ent(J, axes):
    drop = tuple(i for i in range(J.ndim) if i not in axes)
    return H(J.sum(drop)) if drop else H(J)

def cut_merge(g):
    """E(G)-E(V) = Cut + Merge for the joint law of (G,V,X,Y)."""
    k = g.max() + 1
    J = np.stack([r0 * p[None] * (g == j)[None] for j in range(k)])     # axes G,V,X,Y
    h = lambda *ax: ent(J, ax)
    G, V, X, Y = 0, 1, 2, 3
    cmi = lambda A, B, C: h(*(A + C)) + h(*(B + C)) - h(*(A + B + C)) - h(*C)
    HG_V = h(G, V) - h(V)
    cut = 3 * HG_V - 2 * cmi((G,), (X,), (V,)) - 2 * cmi((G,), (Y,), (V,))
    IVZ_G = cmi((V,), (X, Y), (G,))
    merge = 2 * cmi((V,), (X,), (G,)) + 2 * cmi((V,), (Y,), (G,)) - 3 * IVZ_G
    return cut, merge, IVZ_G, HG_V

q = r0 * p[None]
pi = q.sum((1, 2)); a = q.sum(2) / pi[:, None]; b = q.sum(1) / pi[:, None]
Rsoft = np.einsum('i,ix,iy->xy', pi, a ** (2 / 3), b ** (2 / 3))

def arcs(k):
    cuts = [int(round(j * N / k)) for j in range(k + 1)]
    return [list(range(cuts[j], cuts[j + 1])) for j in range(k)]

def merged_centres(groups):
    best = np.zeros_like(p)
    for C in groups:
        pc = pi[C].sum()
        ab = (pi[C, None] * a[C]).sum(0) / pc; bb = (pi[C, None] * b[C]).sum(0) / pc
        best = np.maximum(best, pc * np.outer(ab, bb) ** (2 / 3))
    return tau + 3 * (p[mask] * np.log(Rsoft[mask] / best[mask])).sum()

def group_J(groups, iters=40):
    """tau + E min_C [-3 ln r(C) + D_{3/4}(r(.|C) || q_C)], q_C by fixed-point iteration."""
    qs = [pi[C] / pi[C].sum() for C in groups]
    for _ in range(iters):
        pens = np.array([-4 * np.log(np.einsum('ixy,i->xy', r0[C] ** 0.75, qc ** 0.25) + 1e-300)
                         for C, qc in zip(groups, qs)])
        g = pens.argmin(0)
        for c, C in enumerate(groups):
            sel = (g == c) & mask
            qc = qs[c]
            for _ in range(50):
                s = np.einsum('ixy,i->xy', r0[C] ** 0.75, qc ** 0.25)
                w = np.where(sel, p / s, 0)
                qc = np.einsum('ixy,xy->i', r0[C] ** 0.75, w) * qc ** 0.25
                qc /= qc.sum()
            qs[c] = qc
    return tau + (p[mask] * pens.min(0)[mask]).sum()

print("\n k  band score  /tau    Cut      Merge    I(V;Z|G)+3H(G|V)  merged-centres  group-J")
for k in (2, 3, 4, 5):
    v, off = best_band(k)
    cut, merge, ivz, hgv = cut_merge(band(k, off))
    assert abs(v - tau - cut - merge) < 1e-9
    print(f"{k:2d}  {v:.5f}   {v/tau:.4f}  {cut:.5f}  {merge:+.5f}  {ivz + 3*hgv:.5f}"
          f"           {merged_centres(arcs(k))/tau:.4f}         {group_J(arcs(k))/tau:.4f}")

v, g = hard_search(p, ks=(3, 4), restarts=6, moves=False)
print(f"\nbest code found by restarts: {v:.7f} = {v/tau:.5f} tau (certified T >= 0.8695459)")
mu = np.einsum('ixy,jxy,xy->ij', r0, r0, p)
IVV = (mu[mu > 0] * np.log(mu[mu > 0] / np.outer(pi, pi)[mu > 0])).sum()
print(f"alpha = I(V';Z|V) = {H(pi) - HVZ - IVV:.5f};  d_V = {1 - np.trace(mu):.5f}")

if '--contraction' in sys.argv:
    from scipy.optimize import minimize
    from scipy.special import logsumexp, log_softmax
    pX = p.sum(1); pY = p.sum(0)
    A = a ** 0.25 * ((pi[:, None] * a) / pX[None]) ** 0.75
    B = b ** 0.25 * ((pi[:, None] * b) / pY[None]) ** 0.75
    Pn = p / np.sqrt(np.outer(pX, pY)); pz = p[mask]; Wz = (r0[:, mask] ** 0.75).T
    for K in (3, 4):
        def unpack(th):
            return np.exp(0.25 * log_softmax(th[:K * N].reshape(K, N), axis=1)
                          + 0.75 * log_softmax(th[K * N:].reshape(N, K), axis=1).T)
        def J(th, beta=None):
            lr = np.log(Wz @ unpack(th).T)
            m = lr.max(1) if beta is None else logsumexp(beta * lr, axis=1) / beta
            return float(-4 * (pz * m).sum())
        def comp(th, beta=None):
            Lm = unpack(th)
            lr = 2 * (np.log(Lm @ A)[:, :, None] + np.log(Lm @ B)[:, None, :])[:, mask]
            m = lr.max(0) if beta is None else logsumexp(beta * lr, axis=0) / beta
            return float((pz * (np.log(Pn[mask]) - m)).sum())
        rng = np.random.default_rng(1)
        res = {}
        for name, fn in (('tau+J_3', J), ('composed centres', comp)):
            best = np.inf
            for trial in range(4):
                lu0 = np.full((N, K), -3.0)
                for j, C in enumerate(arcs(K)):
                    lu0[C, j] = 3.0
                th = np.concatenate([rng.normal(0, 0.3, K * N), (lu0 + rng.normal(0, 0.6 * trial, (N, K))).ravel()])
                for beta in (5, 20, 80, 300):
                    th = minimize(lambda t: fn(t, beta), th, method='L-BFGS-B', options={'maxiter': 400}).x
                best = min(best, fn(th))
            res[name] = best + (tau if name == 'tau+J_3' else 0)
        print(f"K={K} rows, local search: " + ", ".join(f"{k} {v/tau:.4f} tau" for k, v in res.items()))
