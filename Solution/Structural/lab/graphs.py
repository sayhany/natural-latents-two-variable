"""Distance-kernel sources on vertex-transitive graphs: heuristic ratio search.

p(x,y) is proportional to w[d(x,y)] for graph distance d.  The soft score is an
upper bound for tau (EM from symmetric and random starts) and the hard score is
an upper bound for T (restarts along the entropy path).  The printed quotient
is therefore NOT a bound on the constant in either direction.  It is a screen
for families worth certifying with block prices.

Usage: python3 -B graphs.py Petersen      or      python3 -B graphs.py C14
"""
import sys, time, warnings
from pathlib import Path
import numpy as np
warnings.filterwarnings('ignore')
sys.path.insert(0, str(Path(__file__).resolve().parent))
from lab import mi, score_channel, em, hard_score, hard_search, greedy_moves, lloyd

def dist_matrix(adj):
    n = len(adj); D = np.full((n, n), 99, int)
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

GRAPHS = {
    'Petersen': petersen(), 'Heawood': lcf(14, [5, -5]), 'MobiusKantor': lcf(16, [5, -5]),
    'Pappus': lcf(18, [5, 7, -7, 7, -7, -5]), 'Desargues': lcf(20, [5, -5, 9, -9]),
    'Dodecahedron': lcf(20, [10, 7, 4, -4, -7, 10, -4, 7, -7, 4]),
    'TutteCoxeter': lcf(30, [-13, -9, 7, -7, 9, 13]),
    'Q3': hypercube(3), 'Q4': hypercube(4), 'K4': complete(4), 'K6': complete(6),
}

def source(D, w):
    p = np.asarray(w, float)[D]
    return p / p.sum()

def tau_up(p, D, restarts=1, seed=0, iters=3000):
    n = p.shape[0]; best = mi(p)
    for c in (0.5, 1.0, 2.0, 4.0):                      # one label per vertex
        r = np.exp(-c * (D[:, :, None] + D[:, None, :])).astype(float)
        r /= r.sum(0, keepdims=True); r = np.where((p > 0)[None], r, 0)
        best = min(best, score_channel(p, em(p, r, 0, iters))[0])
    rng = np.random.default_rng(seed)
    for _ in range(restarts):
        r = rng.dirichlet(np.ones(n) * 0.3, size=p.shape).transpose(2, 0, 1)
        r = np.where((p > 0)[None], r, 0)
        best = min(best, score_channel(p, em(p, r, 0, iters))[0])
    return best

def ratio(D, logw, ks, restarts=2, full=False, seed=0):
    w = np.exp(np.concatenate([[0], np.minimum(logw, 50)]))
    p = source(D, w)
    t = tau_up(p, D, seed=seed)
    if t < 1e-4:                                     # degenerate, nearly product source
        return 0.0, 0.0, t, w
    T, g = hard_search(p, ks=ks, restarts=restarts, seed=seed, moves=False)
    if full:
        _, g2 = greedy_moves(p, g.copy()); T = min(T, hard_score(p, lloyd(p, g2)))
    return T / t, T, t, w

if __name__ == '__main__':
    from scipy.optimize import minimize
    name = sys.argv[1]
    adj = GRAPHS[name] if name in GRAPHS else cycle(int(name[1:]))
    D = dist_matrix(adj); m = D.max(); n = len(adj)
    ks = tuple(range(2, min(n, 8) + 1)); t0 = time.time()
    for sig in (0.5, 0.6, 0.7, 0.8):
        x0 = -np.arange(1, m + 1) ** 2 / (2 * sig ** 2)
        res = minimize(lambda x: -ratio(D, x, ks)[0], x0, method='Nelder-Mead',
                       options={'maxfev': 60 * m, 'xatol': 1e-3, 'fatol': 1e-6})
        r, T, t, w = ratio(D, res.x, ks, restarts=6, full=(n <= 20), seed=1)
        print(name, n, 'diameter', m, 'start', sig, 'quotient %.5f hard %.5f soft %.5f' % (r, T, t),
              'weights', np.array2string(w / w.sum(), precision=5), '%.0fs' % (time.time() - t0), flush=True)
