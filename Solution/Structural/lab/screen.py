# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "numba"]
# ///
"""Screens for high-ratio sources: distance kernels on graphs and circular families.

The printed quotient is (heuristic hard score) / (fitted soft score).  The soft score is checked by
the dual norm test (norm-1 near zero means the fitted latent is optimal), so it is tau up to
floating point.  The hard score is only an upper bound for T.  The quotient is therefore an UPPER
estimate of T/tau and proves nothing.  See ../Screens.md.

Usage (from this directory):
  uv run screen.py graph NAME [samples] [seed] [refine_top]   e.g. graph TutteCoxeter 200 0 5
  uv run screen.py big NAME [rounds]                           e.g. big Foster 8
  uv run screen.py circle KIND N [seed] [rounds]               KIND in sym, gen, half
  uv run screen.py certified                                   the 30- and 34-symbol certified sources
  uv run screen.py list
"""
import sys, json, time
import numpy as np
from fast import (Source, em, score_channel, mi, kernel_norm, dist_matrix, graph, cycle, girth,
                  intersection_array, GRAPHS)


def source(D, x):
    w = np.exp(np.concatenate([[0.0], x]))
    p = w[D]
    return p / p.sum()


def soft_opt(p, D, warm=None, seed=0, rand=2, iters=6000):
    """Fitted soft score with label generation from the dual norm test."""
    n = p.shape[0]; cands = []
    if warm is not None: cands.append(warm)
    for c in (0.5, 1.0, 2.0):                                  # one label per vertex
        r = np.exp(-c * (D[:, :, None] + D[:, None, :])).astype(float)
        cands.append(r / r.sum(0, keepdims=True))
    rng = np.random.default_rng(seed)
    for _ in range(rand):
        cands.append(rng.dirichlet(np.ones(n) * 0.3, size=p.shape).transpose(2, 0, 1))
    best = (mi(p), np.ones((1,) + p.shape))
    for r in cands:
        r = em(p, np.where((p > 0)[None], r, 0), 0, iters)
        v = score_channel(p, r)[0]
        if v < best[0] - 1e-13: best = (v, r)
    v, r = best; nrm = 1.0
    for _ in range(4):
        nrm, w, fg = kernel_norm(p, r, starts=12, seed=seed, ret=True)
        if nrm < 1 + 1e-9: break
        f, g = fg
        new = np.outer(f ** 1.5, g ** 1.5); new = new / new.sum()
        q = r * p[None]
        q = np.concatenate([q * 0.98, 0.02 * new[None] * (p > 0)], 0)
        r2 = em(p, q / np.where(q.sum(0) > 0, q.sum(0), 1), 0, iters); v2 = score_channel(p, r2)[0]
        if v2 < v - 1e-13: v, r = v2, r2
        else: break
    return v, r, nrm


class Oracle:
    """Evaluates the quotient at a parameter vector, keeping a pool of codes found so far.
    Every pooled code is re-polished at every new source, so comparisons between nearby
    parameters use the same competitors."""
    def __init__(self, D, seed=0, ks=None, steps=None, fam=None):
        self.D, self.seed, self.calls, self.fam = D, seed, 0, fam
        self.pool, self.warm = [], None
        n = len(D)
        self.ks = ks or sorted(set([2, 3, 4, 6, max(2, n // 3), max(2, n // 2), n]))
        self.steps = steps or 40 * n * n

    def __call__(self, x, restarts=1, heavy=False):
        self.calls += 1; D = self.D; n = len(D)
        p = source(D, x) if self.fam is None else self.fam(x); S = Source(p)
        t, r, nrm = soft_opt(p, D, self.warm, self.seed + self.calls, rand=2 if heavy else 0, iters=6000 if heavy else 2500)
        if t < 1e-7: return dict(ratio=0.0, T=S.mi, tau=t, norm=nrm, p=p, G=np.zeros_like(D), k=1)
        self.warm = r
        best = (S.mi, np.zeros(len(S.ps), np.int64))
        X = np.repeat(np.arange(n)[:, None], n, 1)
        cands = [S.cells(G) for G in self.pool] + [S.cells(X), S.cells(X.T)]
        rr = r.copy()
        for s_ in (1.0, 2.0, 2.6, 2.9): rr = em(p, rr, s_, 200)       # anneal the soft optimum to a code
        cands.append(S.cells(rr.argmax(0)))
        for g0 in cands:
            g0 = np.unique(g0, return_inverse=True)[1].astype(np.int64)
            v, g = S.polish(g0, int(g0.max()) + 2)
            if v < best[0] - 1e-13: best = (v, g)
        ks = self.ks if not heavy else sorted(set(self.ks + [5, 8, 10, 12, 15, 20, 24]))
        for k in ks:
            for j in range(restarts):
                v, g = S.sa(k, self.steps * (4 if heavy else 1), self.seed + 1000 * self.calls + 17 * k + j)
                if v < best[0] - 1e-13: best = (v, g)
        G = S.matrix(np.unique(best[1], return_inverse=True)[1])
        if best[0] < S.mi - 1e-12 and not any(np.array_equal(G, H_) for H_ in self.pool):
            self.pool.append(G); self.pool = self.pool[-30:]
        return dict(ratio=best[0] / t, T=best[0], tau=t, norm=nrm, p=p, G=G, k=len(np.unique(best[1])))


def sample(rng, m, s):
    kind = s % 4
    if kind == 0:                                   # Gaussian-like
        sig = rng.uniform(0.35, 1.6); return -np.arange(1, m + 1) ** 2 / (2 * sig ** 2)
    if kind == 1:                                   # geometric
        return -rng.uniform(0.6, 3.5) * np.arange(1, m + 1)
    x = -np.cumsum(rng.exponential(rng.uniform(0.8, 3.0), m))     # random decreasing
    if kind == 3:                                   # ... with a cut-off
        x[rng.integers(1, m + 1):] -= 12
    return x


def pattern(orc, x0, cur, rounds=30, step=0.25, rng=None, log=print):
    """Coordinate and random-direction pattern search on the pooled quotient."""
    x = np.array(x0, float); m = len(x)
    for it in range(rounds):
        moved = False
        dirs = [e for e in np.eye(m)] + [-e for e in np.eye(m)]
        for _ in range(m):
            d = rng.normal(size=m); dirs.append(d / np.linalg.norm(d))
        for d in dirs:
            xn = x + step * d; evn = orc(xn)
            if evn['ratio'] > cur + 1e-8: x, cur, moved = xn, evn['ratio'], True
        evc = orc(x, restarts=2)                    # recheck the incumbent against the enlarged pool
        cur = evc['ratio']
        if not moved: step *= 0.5
        log('    round %2d quotient %.6f hard %.6f soft %.6f blocks %d step %.4g pool %d' % (it, cur, evc['T'], evc['tau'], evc['k'], step, len(orc.pool)))
        if step < 4e-3: break
    return cur, x


def circle_family(kind, n):
    """sym: w[d] by cyclic distance.  gen: any circulant.  half: symmetric about a half step."""
    idx = (np.arange(n)[None, :] - np.arange(n)[:, None]) % n
    norm = lambda w, d: w[d] / w[d].sum()
    if kind == 'sym':
        d = np.minimum(idx, n - idx); return n // 2, lambda x: norm(np.exp(np.concatenate([[0.0], x])), d)
    if kind == 'gen':
        return n - 1, lambda x: norm(np.exp(np.concatenate([[0.0], x])), idx)
    if kind == 'half':
        d = np.minimum(idx, n - 1 - idx); return (n + 1) // 2 - 1, lambda x: norm(np.exp(np.concatenate([[0.0], x])), d)
    raise KeyError(kind)


def main():
    log = lambda s: print(s, flush=True); t0 = time.time(); mode = sys.argv[1]
    if mode == 'list':
        for name in GRAPHS:
            adj = graph(name); D = dist_matrix(adj)
            log('%s vertices %d diameter %d girth %d intersection array %s' % (name, len(adj), D.max(), girth(adj), intersection_array(adj, D)))
    elif mode == 'graph':
        name = sys.argv[2]; samples = int(sys.argv[3]) if len(sys.argv) > 3 else 200
        seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0; top = int(sys.argv[5]) if len(sys.argv) > 5 else 5
        D = dist_matrix(graph(name)); m = int(D.max()); rng = np.random.default_rng(seed)
        orc = Oracle(D, seed=seed); res = []; out = []
        for s in range(samples):
            x = sample(rng, m, s); ev = orc(x); res.append((ev['ratio'], x.tolist(), ev['k']))
        res.sort(reverse=True)
        for q, x, k in res[:top]:
            cur, xr = pattern(orc, x, q, rng=rng, log=lambda s: None)
            fin = orc(xr, restarts=3, heavy=True)
            log('%s REFINED quotient %.6f hard %.6f soft %.6f norm-1 %.1e blocks %d logw %s %.0fs' %
                (name, fin['ratio'], fin['T'], fin['tau'], fin['norm'] - 1, fin['k'], json.dumps([round(v, 5) for v in xr]), time.time() - t0))
            out.append((fin['ratio'], [round(v, 6) for v in xr]))
        log('%s BEST %s' % (name, json.dumps(max(out))))
    elif mode == 'big':
        name = sys.argv[2]; rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 8
        D = dist_matrix(graph(name)); m = int(D.max()); n = len(D); rng = np.random.default_rng(0)
        orc = Oracle(D, ks=[2, 3, 6, n // 6, n // 4, n // 3, n // 2], steps=150 * n * n); res = []
        base = np.array([-1.10, -3.10, -5.40, -6.60, -8.0, -9.5, -11.0, -12.5])[:m]
        for x in (base, base * 0.85, base * 1.15, base + np.linspace(0, -3, m), np.array([-1.19, -3.43, -5.27, -5.70, -6.5, -7.5, -8.5, -9.5])[:m]):
            ev = orc(x); res.append((ev['ratio'], x.tolist()))
            log('%s start quotient %.5f hard %.5f soft %.5f norm-1 %.1e blocks %d logw %s %.0fs' % (name, ev['ratio'], ev['T'], ev['tau'], ev['norm'] - 1, ev['k'], np.round(x, 3).tolist(), time.time() - t0))
        q, x = max(res)
        cur, xr = pattern(orc, x, q, rounds=rounds, step=0.2, rng=rng, log=log)
        fin = orc(xr, restarts=2, heavy=True)
        log('%s REFINED quotient %.6f hard %.6f soft %.6f norm-1 %.1e blocks %d logw %s %.0fs' % (name, fin['ratio'], fin['T'], fin['tau'], fin['norm'] - 1, fin['k'], json.dumps([round(v, 5) for v in xr]), time.time() - t0))
    elif mode == 'circle':
        kind, n = sys.argv[2], int(sys.argv[3]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        rounds = int(sys.argv[5]) if len(sys.argv) > 5 else 60
        m, fam = circle_family(kind, n); D = dist_matrix(cycle(n)); rng = np.random.default_rng(seed)
        orc = Oracle(D, seed=seed, fam=fam, ks=[2, 3, 4, 5, 6]); out = []
        for sig in (1.2, 1.6, 2.0, 2.6):
            sg = sig * n / 14
            if kind == 'sym': x0 = -np.arange(1, m + 1) ** 2 / (2 * sg ** 2)
            elif kind == 'gen':
                j = np.arange(1, n); x0 = -np.minimum(j, n - j) ** 2 / (2 * sg ** 2) + rng.normal(size=m) * 0.05
            else:
                dd = np.arange(m + 1) + 0.5; x0 = -(dd ** 2) / (2 * sg ** 2); x0 = (x0 - x0[0])[1:]
            ev = orc(x0, restarts=2)
            cur, x = pattern(orc, x0, ev['ratio'], rounds=rounds, step=0.2, rng=rng, log=lambda s: None)
            fin = orc(x, restarts=3, heavy=True)
            log('%s %d width %.2f quotient %.6f hard %.6f soft %.6f norm-1 %.1e blocks %d x %s %.0fs' %
                (kind, n, sg, fin['ratio'], fin['T'], fin['tau'], fin['norm'] - 1, fin['k'], json.dumps([round(v, 4) for v in x]), time.time() - t0))
            out.append((fin['ratio'], [round(v, 6) for v in x]))
        log('%s %d BEST %s' % (kind, n, json.dumps(max(out))))
    elif mode == 'certified':
        # the two certified cyclic sources: compare the heuristic hard score with the certified floor for T
        from pathlib import Path
        for folder, floor in (('packing', 0.8682713473544451), ('packing34', 0.8695459066887825)):
            L = (Path(__file__).resolve().parent.parent / folder / 'grid.txt').read_text().split('\n')
            N, rad, _, _ = map(int, L[0].split())
            P, wit = list(map(int, L[1].split())), list(map(int, L[3].split()))
            cd = lambda x, y: min(abs(x - y) % N, N - abs(x - y) % N)
            p = np.array([[P[cd(x, y)] if cd(x, y) < rad else 0 for y in range(N)] for x in range(N)], float)
            p /= p.sum()
            r = np.array([[[(float(wit[cd(x, i)]) * float(wit[cd(y, i)])) ** 2 for y in range(N)] for x in range(N)] for i in range(N)])
            r = em(p, np.where((p > 0)[None], r / r.sum(0, keepdims=True), 0), 0, 8000)
            tau = score_channel(p, r)[0]
            nrm = kernel_norm(p, r, starts=10)[0]
            v, g = Source(p).hard(ks=(2, 3, 4, 5), restarts=3)
            log('%s: soft %.10f norm-1 %.1e  hard %.10f (certified floor %.10f)  quotient %.5f  blocks %s  %.0fs' %
                (folder, tau, nrm - 1, v, floor, v / tau, np.bincount(g).tolist(), time.time() - t0))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
