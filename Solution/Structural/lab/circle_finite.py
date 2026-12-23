# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "numba"]
# ///
"""Best translation-invariant law on n symbols (n a multiple of 12) with the 3- and 4-arc codes tied, then a heavy
search over all codes: uv run circle_finite.py n.  Writes sym_n.npy.  Floating point only."""
import sys
import numpy as np
from scipy.optimize import minimize
n = int(sys.argv[1]); assert n % 12 == 0
i = np.arange(n); D = (i[None] - i[:, None]) % n; e = np.minimum(i, n - i)
xlogx = lambda v: v * np.log(np.maximum(v, 1e-300))


def soft(p, r, tol=1e-13, iters=60000):
    """fitted optimum with n labels; returns channel and log R up to the normalisation p = w R"""
    for it in range(iters):
        q = r * p; pi = q.sum((1, 2)); a = q.sum(2) / pi[:, None]; b = q.sum(1) / pi[:, None]
        t = pi[:, None, None] * a[:, :, None] ** (2 / 3) * b[:, None, :] ** (2 / 3); R = t.sum(0); rn = t / R
        if it % 20 == 0 and np.abs(rn - r).max() < tol: r = rn; break
        r = rn
    return r, np.log(R)


def grad_tau(p, r):                              # d/dp of -L - 3 E ln R, up to a constant
    r, lR = soft(p, r)
    return np.log(p) + np.log(p.sum(1))[:, None] + np.log(p.sum(0))[None] - 3 * lR, r


def codes(k):
    out = []
    for s in range(n // k): out.append(((i - s) % n) * k // n)
    return out


def grad_Tbar(p, lam):
    g = np.log(p) - np.log(p.sum(1))[:, None] - np.log(p.sum(0))[None]
    for k, l in lam.items():
        cs = codes(k)
        for c in cs:
            E = np.eye(k)[c]
            for tr in (0, 1):
                P = p.T if tr else p; J = E.T @ P; m = J.sum(1); y = P.sum(0)
                v = (np.log(m)[:, None] - 2 * np.log(J) + 2 * np.log(y)[None])[c]
                g = g + l / (2 * len(cs)) * (v.T if tr else v)
    return g


def score(p, k):
    E = np.eye(k)[i * k // n]; J = E.T @ p
    return xlogx(p).sum() - xlogx(p.sum(1)).sum() - xlogx(p.sum(0)).sum() + xlogx(J.sum(1)).sum() - 2 * xlogx(J).sum() + 2 * xlogx(p.sum(0)).sum()


def law(x): w = np.exp(np.r_[0, x])[e]; return w[D] / (n * w.sum())


def stoch(p, r):
    r, lR = soft(p, r)
    return float((p * (np.log(p) - 3 * lR)).sum() + 2 * np.log(n) * -1), r


r = np.stack([np.outer(np.exp(-(((i - v + n // 2) % n - n // 2) / n) ** 2 / .02), np.exp(-(((i - v + n // 2) % n - n // 2) / n) ** 2 / .02)) for v in range(n)]); r /= r.sum(0)
state = {'r': r, 'k': None}


def ev(x):
    if state['k'] is not None and np.array_equal(state['k'], x): return state['v']
    p = law(x); lam0 = {3: 0., 4: 0.}; t, state['r'] = stoch(p, state['r']); T = np.array([score(p, 3), score(p, 4)])
    gt, _ = grad_tau(p, state['r']); J = []
    for k in (3, 4):
        g = grad_Tbar(p, {k: 1.0}); dq = []
        for j in range(1, n // 2 + 1):
            u = (e == j)[D].astype(float); dp = p * (u - (p * u).sum()); dq.append((((g * dp).sum()) * t - T[k - 3] * (gt * dp).sum()) / t ** 2)
        J.append(dq)
    state['k'], state['v'] = x.copy(), (T / t, np.array(J), t); return state['v']


x0 = -(np.arange(1, n // 2 + 1) / n) ** 2 / (2 * .08 ** 2); K = len(x0)
res = minimize(lambda z: -z[-1], np.r_[x0, ev(x0)[0].min()], jac=lambda z: np.r_[np.zeros(K), -1.], method='SLSQP',
               constraints={'type': 'ineq', 'fun': lambda z: ev(z[:K])[0] - z[-1], 'jac': lambda z: np.c_[ev(z[:K])[1], -np.ones(2)]}, options={'maxiter': 300, 'ftol': 1e-14})

q, J, t = ev(res.x[:K]); p = law(res.x[:K]); np.save('sym_%d.npy' % n, p)
from fast import Source, em, kernel_norm
S = Source(p); rr = em(p, state['r'], 0, 4000); X = np.repeat(i[:, None], n, 1); best = (9, '')
def see(v, g, nm):
    global best
    G = S.matrix(np.unique(g, return_inverse=True)[1]); bent = not ((G == G[:, :1]).all() or (G == G[:1]).all()); best = min(best, (v / t, nm + (' bent' if bent else ' one-coordinate')))
for k in (3, 4, 5):
    for sh in range(n):
        for G in (((X + sh) % n) * k // n, ((X.T + sh) % n) * k // n, ((2 * X + (D + n // 2) % n - n // 2 + 2 * sh) % (2 * n)) * k // (2 * n)): see(*S.polish(S.cells(G).astype(np.int64), 7), 'polish%d' % k)
    for j in range(8): see(*S.sa(k, 300 * n * n, 10 * k + j), 'sa%d' % k); see(*S.det_anneal(k, 10 * k + j), 'da%d' % k)
print('n %d symmetric optimum: arcs 3, 4: %s  tau %.7f norm %.8f | after heavy search %.7f (%s)' % (n, np.round(q, 7), t, kernel_norm(p, rr, starts=10)[0], *best), flush=True)
