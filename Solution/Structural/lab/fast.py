"""Fast numerical core for the screens in ../Screens.md.  Floating point only: nothing here is a proof.

Soft side: the fitted alternating iteration and a dual-norm test for tau.
Hard side: simulated annealing, hard fitted iteration and single-cell descent over partitions (Numba).
Natural logarithms.  Needs NumPy and Numba; the scripts that import this file carry PEP 723 headers,
so `uv run SCRIPT.py` installs them."""
import itertools
import numpy as np
from numba import njit

# ---------------------------------------------------------------- graphs
def dist_matrix(adj):
    n = len(adj); D = np.full((n, n), 99, np.int64)
    for s in range(n):
        D[s, s] = 0; fr = [s]; d = 0
        while fr:
            d += 1; nf = []
            for u in fr:
                for v in adj[u]:
                    if D[s, v] == 99:
                        D[s, v] = d; nf.append(v)
            fr = nf
    return D

def cycle(n): return [[(i - 1) % n, (i + 1) % n] for i in range(n)]
def complete(n): return [[j for j in range(n) if j != i] for i in range(n)]
def hypercube(d): return [[i ^ (1 << b) for b in range(d)] for i in range(1 << d)]
def petersen():
    adj = [[] for _ in range(10)]
    for i in range(5):
        for u, v in ((i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)):
            adj[u].append(v); adj[v].append(u)
    return adj
def lcf(n, code):
    adj = [[(i - 1) % n, (i + 1) % n] for i in range(n)]
    for i in range(n):
        j = (i + code[i % len(code)]) % n
        if j not in adj[i]: adj[i].append(j)
        if i not in adj[j]: adj[j].append(i)
    return adj

def coxeter():
    fano = [{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}]
    V = [frozenset(c) for c in itertools.combinations(range(7), 3) if set(c) not in fano]
    return [[j for j, u in enumerate(V) if not (u & v)] for v in V]

BIGGS_SMITH = [16, 24, -38, 17, 34, 48, -19, 41, -35, 47, -20, 34, -36, 21, 14, 48, -16, -36, -43, 28, -17, 21, 29, -43,
               46, -24, 28, -38, -14, -50, -45, 21, 8, 27, -21, 20, -37, 39, -34, -44, -8, 38, -21, 25, 15, -34, 18, -28,
               -41, 36, 8, -29, -21, -48, -28, -20, -47, 14, -8, -15, -27, 38, 24, -48, -18, 25, 38, 31, -25, 24, -46,
               -14, 28, 11, 21, 35, -39, 43, 36, -38, 14, 50, 43, 36, -11, -36, -24, 45, 8, 19, -25, 38, 20, -24, -14,
               -21, -8, 44, -31, -38, -28, 37]

# the cubic distance-regular graphs used in the expansion test (all but K4, K33 and the cube)
GRAPHS = {
    'Petersen': petersen, 'Heawood': lambda: lcf(14, [5, -5]),
    'Pappus': lambda: lcf(18, [5, 7, -7, 7, -7, -5]),
    'Desargues': lambda: lcf(20, [5, -5, 9, -9]),
    'Dodecahedron': lambda: lcf(20, [10, 7, 4, -4, -7, 10, -4, 7, -7, 4]),
    'Coxeter': coxeter,
    'TutteCoxeter': lambda: lcf(30, [-13, -9, 7, -7, 9, 13]),
    'Foster': lambda: lcf(90, [17, -9, 37, -37, 9, -17]),
    'BiggsSmith': lambda: lcf(102, BIGGS_SMITH),
    'Tutte12': lambda: lcf(126, [17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17]),
    'Q3': lambda: hypercube(3), 'Q4': lambda: hypercube(4),
}

def graph(name):
    if name in GRAPHS:
        return GRAPHS[name]()
    if name[0] == 'C': return cycle(int(name[1:]))
    if name[0] == 'K': return complete(int(name[1:]))
    raise KeyError(name)

def girth(adj):
    n = len(adj); best = 10 ** 9
    for s in range(n):
        dist = {s: 0}; par = {s: -1}; fr = [s]
        while fr:
            nf = []
            for u in fr:
                for v in adj[u]:
                    if v not in dist:
                        dist[v] = dist[u] + 1; par[v] = u; nf.append(v)
                    elif par[u] != v:
                        best = min(best, dist[u] + dist[v] + 1)
            fr = nf
    return best

def intersection_array(adj, D):
    """Return (b, c) if distance-regular else None."""
    n = len(adj); m = D.max(); b = {}; c = {}
    for x in range(n):
        for y in range(n):
            d = D[x, y]
            bb = sum(1 for z in adj[y] if D[x, z] == d + 1)
            cc = sum(1 for z in adj[y] if D[x, z] == d - 1)
            if b.setdefault(d, bb) != bb or c.setdefault(d, cc) != cc:
                return None
    return [b[d] for d in range(m)], [c[d] for d in range(1, m + 1)]

# ---------------------------------------------------------------- entropies
def H(v):
    v = np.asarray(v, float).ravel(); v = v[v > 0]
    return float(-(v * np.log(v)).sum())

def mi(p): return H(p.sum(1)) + H(p.sum(0)) - H(p)

def score_channel(p, r):
    q = r * p[None]; pi = q.sum((1, 2))
    return (2 * H(p) - H(p.sum(1)) - H(p.sum(0)) - 3 * H(q) + 2 * H(q.sum(2)) + 2 * H(q.sum(1)) - H(pi),
            H(q) - H(p))

def em(p, r, s=0.0, iters=2000, tol=1e-14, check=25):
    """Fitted alternating iteration for min E(V) + s H(V|Z); r[k,nx,ny]."""
    t = 3.0 - s; mask = p > 0; last = None
    for it in range(iters):
        q = r * p[None]; pi = q.sum((1, 2))
        keep = pi > 1e-300; pis = np.where(keep, pi, 1)
        a = np.where(keep[:, None], q.sum(2) / pis[:, None], 0)
        b = np.where(keep[:, None], q.sum(1) / pis[:, None], 0)
        with np.errstate(divide='ignore'):
            lg = 3 * np.log(pi)[:, None, None] + 2 * np.log(a)[:, :, None] + 2 * np.log(b)[:, None, :]
        if t > 1e-9:
            lg = lg / t; lg = lg - lg.max(0, keepdims=True)
            rn = np.exp(lg); rn /= rn.sum(0, keepdims=True)
        else:
            rn = (lg == lg.max(0, keepdims=True)).astype(float); rn /= rn.sum(0, keepdims=True)
        rn = np.where(mask[None], rn, 0)
        if it % check == check - 1:
            e, h = score_channel(p, rn); val = e + s * h
            if last is not None and abs(last - val) < tol:
                r = rn; break
            last = val
        r = rn
    return r

def fitted(p, r):
    q = r * p[None]; pi = q.sum((1, 2)); keep = pi > 1e-300
    pis = np.where(keep, pi, 1)
    return pi, q.sum(2) / pis[:, None], q.sum(1) / pis[:, None]

def kernel_norm(p, r, starts=30, iters=4000, seed=0, ret=False):
    """w = p / sum_i pi_i (a_i b_i)^(2/3).  Returns the largest value found of
    sum w f g with ||f||_{3/2}=||g||_{3/2}=1 (a lower bound for the norm; 1 at an optimum)."""
    pi, a, b = fitted(p, r)
    R = np.einsum('i,ix,iy->xy', pi, a ** (2 / 3), b ** (2 / 3))
    w = np.where(p > 0, p / np.where(R > 0, R, 1), 0)
    rng = np.random.default_rng(seed); best = 0.0; bfg = None
    cands = [(a[i] ** (2 / 3), b[i] ** (2 / 3)) for i in range(len(pi)) if pi[i] > 1e-12][:starts]
    cands += [(rng.random(p.shape[0]) ** 3, rng.random(p.shape[1]) ** 3) for _ in range(starts)]
    for f, g in cands:
        f = f / (f ** 1.5).sum() ** (2 / 3); g = g / (g ** 1.5).sum() ** (2 / 3)
        val = 0
        for _ in range(iters):
            u = w @ g; f = u ** 2; f /= (f ** 1.5).sum() ** (2 / 3)      # maximize <u,f>: f ~ u^2
            v = w.T @ f; g = v ** 2; g /= (g ** 1.5).sum() ** (2 / 3)
            nv = f @ w @ g
            if abs(nv - val) < 1e-15: break
            val = nv
        if val > best: best = val; bfg = (f.copy(), g.copy())
    if ret: return best, w, bfg
    return best, w

# ---------------------------------------------------------------- hard codes
@njit(cache=True)
def _h(v):
    return -v * np.log(v) if v > 1e-300 else 0.0

@njit(cache=True)
def block_total(xs, ys, ps, g, k, nx, ny):
    R = np.zeros((k, nx)); C = np.zeros((k, ny)); m = np.zeros(k)
    for z in range(len(ps)):
        i = g[z]; R[i, xs[z]] += ps[z]; C[i, ys[z]] += ps[z]; m[i] += ps[z]
    tot = 0.0
    for i in range(k):
        for x in range(nx): tot += 2 * _h(R[i, x])
        for y in range(ny): tot += 2 * _h(C[i, y])
        tot -= _h(m[i])
    return tot, R, C, m

@njit(cache=True)
def _delta(R, C, m, i, j, x, y, pz):
    d = 2 * (_h(R[i, x] - pz) - _h(R[i, x])) + 2 * (_h(C[i, y] - pz) - _h(C[i, y])) - (_h(m[i] - pz) - _h(m[i]))
    d += 2 * (_h(R[j, x] + pz) - _h(R[j, x])) + 2 * (_h(C[j, y] + pz) - _h(C[j, y])) - (_h(m[j] + pz) - _h(m[j]))
    return d

@njit(cache=True)
def descend(xs, ys, ps, g, k, nx, ny, maxrounds=200):
    """Best single-cell moves among k labels (some may be empty) until no improvement."""
    tot, R, C, m = block_total(xs, ys, ps, g, k, nx, ny)
    for _ in range(maxrounds):
        improved = False
        for z in range(len(ps)):
            i = g[z]; x = xs[z]; y = ys[z]; pz = ps[z]
            bj = -1; bd = -1e-15; seen_empty = False
            for j in range(k):
                if j == i: continue
                if m[j] <= 0.0:
                    if seen_empty: continue
                    seen_empty = True
                d = _delta(R, C, m, i, j, x, y, pz)
                if d < bd: bd = d; bj = j
            if bj >= 0:
                R[i, x] -= pz; C[i, y] -= pz; m[i] -= pz
                R[bj, x] += pz; C[bj, y] += pz; m[bj] += pz
                if R[i, x] < 1e-18: R[i, x] = 0.0
                if C[i, y] < 1e-18: C[i, y] = 0.0
                if m[i] < 1e-18: m[i] = 0.0
                g[z] = bj; improved = True
        if not improved: break
    tot, R, C, m = block_total(xs, ys, ps, g, k, nx, ny)
    return tot

@njit(cache=True)
def anneal(xs, ys, ps, g, k, nx, ny, steps, t0, t1, seed):
    np.random.seed(seed)
    tot, R, C, m = block_total(xs, ys, ps, g, k, nx, ny)
    n = len(ps); best = tot; bestg = g.copy(); cur = tot
    lam = (t1 / t0) ** (1.0 / steps); temp = t0
    for s in range(steps):
        z = np.random.randint(n); i = g[z]
        j = np.random.randint(k - 1)
        if j >= i: j += 1
        x = xs[z]; y = ys[z]; pz = ps[z]
        d = _delta(R, C, m, i, j, x, y, pz)
        if d <= 0 or np.random.random() < np.exp(-d / temp):
            R[i, x] -= pz; C[i, y] -= pz; m[i] -= pz
            R[j, x] += pz; C[j, y] += pz; m[j] += pz
            if R[i, x] < 1e-18: R[i, x] = 0.0
            if C[i, y] < 1e-18: C[i, y] = 0.0
            if m[i] < 1e-18: m[i] = 0.0
            g[z] = j; cur += d
            if cur < best - 1e-12:
                best = cur; bestg[:] = g
        temp *= lam
        if s % 200000 == 199999:
            cur, R, C, m = block_total(xs, ys, ps, g, k, nx, ny)
    g[:] = bestg
    return best

@njit(cache=True)
def lloyd(xs, ys, ps, g, k, nx, ny, iters=100):
    """Hard fitted iteration: assign each cell to argmax m_i^... of the variational bound."""
    n = len(ps)
    for _ in range(iters):
        tot, R, C, m = block_total(xs, ys, ps, g, k, nx, ny)
        changed = False
        for z in range(n):
            bi = g[z]; bv = -1e300
            for i in range(k):
                if m[i] <= 0 or R[i, xs[z]] <= 0 or C[i, ys[z]] <= 0: continue
                v = 2 * np.log(R[i, xs[z]]) + 2 * np.log(C[i, ys[z]]) - np.log(m[i])
                if v > bv + 1e-13: bv = v; bi = i
            if bi != g[z]: g[z] = bi; changed = True
        if not changed: break
    return block_total(xs, ys, ps, g, k, nx, ny)[0]

class Source:
    def __init__(self, p):
        self.p = np.asarray(p, float); self.p = self.p / self.p.sum()
        self.nx, self.ny = self.p.shape
        xs, ys = np.nonzero(self.p > 0)
        self.xs = xs.astype(np.int64); self.ys = ys.astype(np.int64)
        self.ps = self.p[xs, ys].copy()
        self.base = H(self.p) + H(self.p.sum(1)) + H(self.p.sum(0))
        self.mi = mi(self.p)

    def cells(self, G):                 # matrix code -> cell vector
        return np.ascontiguousarray(G[self.xs, self.ys]).astype(np.int64)

    def matrix(self, g):
        G = np.zeros(self.p.shape, np.int64); G[self.xs, self.ys] = g; return G

    def score(self, g, k=None):
        k = int(g.max()) + 1 if k is None else k
        return block_total(self.xs, self.ys, self.ps, g, k, self.nx, self.ny)[0] - self.base

    def polish(self, g, k):
        g = g.copy()
        for _ in range(20):
            v0 = lloyd(self.xs, self.ys, self.ps, g, k, self.nx, self.ny)
            v1 = descend(self.xs, self.ys, self.ps, g, k, self.nx, self.ny)
            if v1 > v0 - 1e-13: break
        return v1 - self.base, g

    def sa(self, k, steps=400000, seed=0, init=None, t0=None, t1=None):
        rng = np.random.default_rng(seed)
        g = rng.integers(0, k, len(self.ps)) if init is None else init.copy()
        scale = float((self.ps ** 2).sum())          # mass-weighted mean cell mass
        t0 = 0.7 * scale if t0 is None else t0; t1 = 0.0005 * scale if t1 is None else t1
        anneal(self.xs, self.ys, self.ps, g, k, self.nx, self.ny, steps, t0, t1, seed)
        return self.polish(g, k)

    def det_anneal(self, k, seed=0, svals=(1.0, 2.0, 2.6, 2.9), iters=300, init=None):
        rng = np.random.default_rng(seed)
        if init is None:
            r = rng.dirichlet(np.ones(k) * 0.3, size=self.p.shape).transpose(2, 0, 1)
        else:
            r = init.copy()
        r = np.where((self.p > 0)[None], r, 0)
        for s in svals:
            r = em(self.p, r, s, iters)
        g = self.cells(r.argmax(0))
        return self.polish(g, k + 1)

    def hard(self, ks=(2, 3, 4, 5, 6), restarts=4, steps=400000, seed=0, inits=(), verbose=False):
        best = (self.mi, np.zeros(len(self.ps), np.int64))
        for g0 in inits:
            k = int(g0.max()) + 2
            v, g = self.polish(g0, k)
            if v < best[0] - 1e-13: best = (v, g)
        for k in ks:
            for j in range(restarts):
                for v, g in (self.sa(k, steps, seed * 1000 + 17 * k + j), self.det_anneal(k, seed * 1000 + 17 * k + j)):
                    if verbose: print('   k', k, 'restart', j, '%.7f' % v)
                    if v < best[0] - 1e-13: best = (v, g)
        return best
