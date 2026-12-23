"""Numerical lab: soft optimum tau, entropy path f(s), heuristic hard optimum T.
All logs natural.  Floating point only; nothing here is a proof."""
import numpy as np

def H(v):
    v = np.asarray(v, float).ravel()
    v = v[v > 0]
    return float(-(v * np.log(v)).sum())

def mi(p):
    return H(p.sum(1)) + H(p.sum(0)) - H(p)

def score_channel(p, r):
    """r[i,x,y] posterior of label i (sums to 1 over i where p>0). Returns E(V), H(V|Z)."""
    q = r * p[None]                        # joint mass (i,x,y)
    pi = q.sum((1, 2))
    HVZ = H(q) - H(p)
    # E = I(X;Y|V)+I(V;X|Y)+I(V;Y|X) = Psi(p) - sum_i pi_i F(q_i), F=3H(XY)-2H(X)-2H(Y)
    Psi = 2 * H(p) - H(p.sum(1)) - H(p.sum(0))
    # sum_i pi_i F(q_i) = 3[H(V,Z)-H(V)] -2[H(V,X)-H(V)] -2[H(V,Y)-H(V)]
    cav = 3 * (H(q) - H(pi)) - 2 * (H(q.sum(2)) - H(pi)) - 2 * (H(q.sum(1)) - H(pi))
    return Psi - cav, HVZ

def em(p, r, s=0.0, iters=2000, tol=1e-13, damp=0.0):
    """Alternating maximization for min E + s H(V|Z).  r: initial posterior [k,nx,ny]."""
    t = 3.0 - s
    mask = p > 0
    last = None
    for it in range(iters):
        q = r * p[None]
        pi = q.sum((1, 2))
        keep = pi > 1e-300
        a = np.where(keep[:, None], q.sum(2) / np.where(keep, pi, 1)[:, None], 0)
        b = np.where(keep[:, None], q.sum(1) / np.where(keep, pi, 1)[:, None], 0)
        with np.errstate(divide='ignore'):
            lg = (3 * np.log(pi)[:, None, None] + 2 * np.log(a)[:, :, None] + 2 * np.log(b)[:, None, :])
        if t > 1e-9:
            lg = lg / t
            lg = lg - lg.max(0, keepdims=True)
            rn = np.exp(lg)
            rn = rn / rn.sum(0, keepdims=True)
        else:
            rn = (lg == lg.max(0, keepdims=True)).astype(float)
            rn = rn / rn.sum(0, keepdims=True)
        rn = np.where(mask[None], rn, 0)
        if damp:
            rn = (1 - damp) * rn + damp * r
        if it % 20 == 19:
            e, h = score_channel(p, rn)
            val = e + s * h
            if last is not None and abs(last - val) < tol:
                r = rn
                break
            last = val
        r = rn
    return r

def soft(p, k, s=0.0, restarts=5, seed=0, iters=3000, init=None):
    rng = np.random.default_rng(seed)
    best = None
    for j in range(restarts):
        if init is not None and j == 0:
            r = init.copy()
        else:
            r = rng.dirichlet(np.ones(k) * 0.3, size=p.shape).transpose(2, 0, 1)
        r = np.where((p > 0)[None], r, 0)
        r = em(p, r, s, iters)
        e, h = score_channel(p, r)
        if best is None or e + s * h < best[0] - 1e-12:
            best = (e + s * h, e, h, r)
    return best

def hard_score(p, g):
    """g integer labels per cell (ignored where p==0)."""
    k = int(g.max()) + 1
    r = np.zeros((k,) + p.shape)
    xs, ys = np.nonzero(p > 0)
    r[g[xs, ys], xs, ys] = 1
    return score_channel(p, r)[0]

def to_code(p, r):
    g = r.argmax(0)
    # relabel compactly
    used = np.unique(g[p > 0])
    m = {u: j for j, u in enumerate(used)}
    return np.vectorize(lambda u: m.get(u, 0))(g)

def lloyd(p, g, iters=200):
    """hard EM: assign to argmax pi^3 a^2 b^2, refit; then single-cell greedy moves."""
    for _ in range(iters):
        k = int(g.max()) + 1
        r = np.zeros((k,) + p.shape)
        xs, ys = np.nonzero(p > 0)
        r[g[xs, ys], xs, ys] = 1
        r2 = em(p, r, s=3.0, iters=1)
        g2 = to_code(p, r2)
        if hard_score(p, g2) >= hard_score(p, g) - 1e-14:
            break
        g = g2
    return g

def anneal(p, k, seed=0, sgrid=None, init=None, iters=400):
    """Follow the entropy path s: 0 -> 3, return hard code and its score."""
    if sgrid is None:
        sgrid = np.concatenate([np.linspace(0, 2.5, 26), np.linspace(2.55, 2.99, 23)])
    rng = np.random.default_rng(seed)
    if init is None:
        r = rng.dirichlet(np.ones(k) * 0.3, size=p.shape).transpose(2, 0, 1)
    else:
        r = init.copy()
    r = np.where((p > 0)[None], r, 0)
    path = []
    for s in sgrid:
        r = em(p, r, s, iters)
        e, h = score_channel(p, r)
        path.append((s, e + s * h, e, h))
    g = lloyd(p, to_code(p, r))
    return hard_score(p, g), g, path

def greedy_moves(p, g, rounds=3, rng=None):
    """Single-cell reassignments (to existing labels or a fresh one) while improving."""
    cur = hard_score(p, g)
    xs, ys = np.nonzero(p > 0)
    idx = np.arange(len(xs))
    for _ in range(rounds):
        improved = False
        if rng is not None:
            rng.shuffle(idx)
        for j in idx:
            x, y = xs[j], ys[j]
            old = g[x, y]
            k = int(g.max()) + 1
            bestl, bestv = old, cur
            for l in range(k + 1):
                if l == old:
                    continue
                g[x, y] = l
                v = hard_score(p, g)
                if v < bestv - 1e-13:
                    bestl, bestv = l, v
            g[x, y] = bestl
            if bestl != old:
                cur = bestv
                improved = True
        if not improved:
            break
    return cur, g

def hard_search(p, ks=(2,3,4,5), restarts=6, seed=0, moves=True, svals=(1.0,2.0,2.6,2.9), iters=300):
    rng = np.random.default_rng(seed)
    best = (mi(p), np.zeros(p.shape, int))
    for k in ks:
        for j in range(restarts):
            r = rng.dirichlet(np.ones(k) * 0.3, size=p.shape).transpose(2, 0, 1)
            r = np.where((p > 0)[None], r, 0)
            for s in svals:
                r = em(p, r, s, iters)
            g = lloyd(p, to_code(p, r))
            v = hard_score(p, g)
            if v < best[0] - 1e-12:
                best = (v, g.copy())
    if moves:
        v, g = greedy_moves(p, best[1].copy(), rng=rng)
        g = lloyd(p, g)
        v = hard_score(p, g)
        if v < best[0]:
            best = (v, g)
    return best
