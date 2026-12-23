# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "numba"]
# ///
"""Entropy paths and exponential races on the standard examples.  Floating point only.

path: f(s) = min_V [E(V) + s H(V|Z)] is estimated from above by the lower envelope of the lines
      s -> E_j + s H_j of many channels (continuation in s from the soft optimum and from the best
      code, random starts).  Every line is a true upper bound for f, so the envelope is an upper
      bound.  kappa(s) = H/E is read from the active line.  With several sources the script also
      integrates the pointwise largest kappa:  exp(int_0^3 kappa/(1 + s kappa) ds).
race: for the best channel found at each s, draw one exponential seed E_i per label, give every cell
      the label minimizing E_i / r_i(z), and score the resulting code.  Prints the average and the
      best seed.  At s = 0 the result depends on which optimal channel the iteration found.

temper: sharpen the optimal posterior without merging, r_beta ~ r^beta, and print its score, the race
      formula M + 4B + 3 j(3) d of the upper-bound branch, E + 3H and the race mean.

Usage (from this directory):
  uv run paths.py path binary six C14 C34
  uv run paths.py race binary six C14 C34
  uv run paths.py temper binary six C14 C34
  uv run paths.py labels binary six C14 C34     best soft score with at most k labels
  uv run paths.py merge binary six C14          the pair merge condition of CutMerge, Section 6
"""
import sys, time
from math import lgamma
from pathlib import Path
import numpy as np
from fast import Source, H, mi, em, score_channel, dist_matrix, graph

Arr = np.ndarray
root = Path(__file__).resolve().parent.parent
SIX = [2427082044, 290934056, 118011624, 83252778, 80446832, 17226954, 290934056, 86255472, 47654776, 40908492, 49345186, 13222738,
       118011624, 47654776, 25121602, 21369508, 26799912, 8964604, 83252778, 40908492, 21369508, 18365108, 22822988, 9289734,
       80446832, 49345186, 26799912, 22822988, 27062794, 15003512, 17226954, 13222738, 8964604, 9289734, 15003512, 20572888]
KERNELS = {      # log weights by distance found by screen.py
    'C14': [-0.252049, -1.013507, -2.19022, -3.771323, -5.438019, -7.418414, -9.400097],
    'TutteCoxeter': [-1.106813, -3.098984, -5.490295, -6.265928],
}


def source(name: str) -> Arr:
    if name == 'binary':                        # the sharp binary law of ../binary
        p = np.array([[0.46981339397169457, 0.05490390489675563], [0.05490390489675563, 0.42037879623479417]])
    elif name == 'six':                         # the symmetrized six-symbol law of ../six
        q = np.array(SIX, float)
        p = ((q + q[::-1]) / 2).reshape(6, 6)
    elif name in ('C30', 'C34'):                # the certified cyclic examples
        L = (root / {'C30': 'packing', 'C34': 'packing34'}[name] / 'grid.txt').read_text().split('\n')
        N, rad, _, _ = map(int, L[0].split())
        P = list(map(int, L[1].split()))
        cd = lambda x, y: min(abs(x - y) % N, N - abs(x - y) % N)
        p = np.array([[P[cd(x, y)] if cd(x, y) < rad else 0 for y in range(N)] for x in range(N)], float)
    else:
        p = np.exp(np.concatenate([[0.0], KERNELS[name]]))[dist_matrix(graph(name))]
    return p / p.sum()


def soft(p: Arr, rng: np.random.Generator, labels: int, starts: int = 4, iters: int = 20000) -> tuple[float, Arr]:
    best = None
    for _ in range(starts):
        r = rng.dirichlet(np.ones(labels) * 0.3, size=p.shape).transpose(2, 0, 1)
        r = em(p, np.where((p > 0)[None], r, 0), 0, iters)
        e = score_channel(p, r)[0]
        if best is None or e < best[0] - 1e-12:
            best = (e, r)
    return best


def path(p: Arr, sgrid: Arr, seed: int = 0) -> dict:
    S = Source(p)
    n = max(p.shape)
    rng = np.random.default_rng(seed)
    mask = p > 0
    lines = [(S.mi, 0.0)]
    best: list = [None] * len(sgrid)             # the channel of the active line at every grid point

    def add(r: Arr) -> None:
        e, h = score_channel(p, r)
        lines.append((e, h))
        for j, s in enumerate(sgrid):
            if best[j] is None or e + s * h < best[j][0] - 1e-12:
                best[j] = (e + s * h, r.copy())
    T, g = S.hard(ks=(2, 3, 4, 5, 6), restarts=3, steps=60 * p.size + 200000)
    for k in (n // 2, n):
        v, g2 = S.sa(max(k, 2), 100 * p.size + 200000, k)
        if v < T:
            T, g = v, g2
    lines.append((T, 0.0))
    G = S.matrix(g)
    kk = int(g.max()) + 1
    hard_r = np.where(mask[None], (G[None] == np.arange(kk)[:, None, None]).astype(float), 0)
    tau, r0 = soft(p, rng, min(p.size, 2 * n), starts=5)
    add(r0)
    up = r0.copy()                              # continuation upward from the soft optimum
    for s in sgrid:
        up = em(p, up, s, 3000)
        add(up)
    down = hard_r.copy()                        # and downward from the best code
    for s in sgrid[::-1]:
        d = np.maximum(down, 1e-12) * mask[None]
        down = em(p, d / np.where(mask, d.sum(0), 1.0)[None], s, 3000)
        add(down)
    for s in sgrid[1::3]:                       # random starts at fixed s, then cooled along the path
        for k in sorted(set([2, 3, 4, 6, 8, n])):
            if k > p.size:
                continue
            r = rng.dirichlet(np.ones(k) * 0.3, size=p.shape).transpose(2, 0, 1)
            r = em(p, np.where(mask[None], r, 0), s, 3000)
            add(r)
            for s2 in sgrid[sgrid > s][::2]:
                r = em(p, r, s2, 800)
                add(r)
    E = np.array([l[0] for l in lines])
    Hh = np.array([l[1] for l in lines])
    vals = E[None] + sgrid[:, None] * Hh[None]
    j = vals.argmin(1)
    return dict(tau=tau, T=T, f=vals.min(1), E=E[j], H=Hh[j], lines=len(lines), chan=[b[1] for b in best])


def race(p: Arr, name: str, seeds: int = 400) -> None:
    S = Source(p)
    rng = np.random.default_rng(0)
    mask = p > 0
    sgrid = np.array([0.0, 0.1, 0.3, 0.6, 1.0, 1.5, 2.0, 2.5])
    out = path(p, sgrid)
    tau = out['tau']
    print('%s tau %.6f  best code / tau %.4f' % (name, tau, out['T'] / tau), flush=True)
    for s, r, f in zip(sgrid, out['chan'], out['f']):
        e, h = score_channel(p, r)
        vals = []
        for _ in range(seeds):
            E = rng.exponential(size=r.shape[0])
            with np.errstate(divide='ignore'):
                g = np.where(mask, (E[:, None, None] / np.where(r > 0, r, 1e-300)).argmin(0), 0)
            vals.append(S.score(S.cells(g)))
        vals = np.array(vals)
        print('   s %.1f  f(s)/tau %.4f  E(V_s)/tau %.4f  H(V_s|Z) %.4f  (E + 3H)/tau %.4f   race mean/tau %.4f  best seed/tau %.4f' %
              (s, f / tau, e / tau, h, (e + 3 * h) / tau, vals.mean() / tau, vals.min() / tau), flush=True)


def parts(p: Arr, r: Arr) -> tuple[float, float, float, float]:
    """M = I(X;Y|V), B = I(V;Y|X) + I(V;X|Y), collision deficit d = 1 - E sum_i r_i(Z)^2, and H(V|Z)."""
    q = r * p[None]
    pi, qx, qy = q.sum((1, 2)), q.sum(2), q.sum(1)
    Iz, Ix, Iy = H(pi) + H(p) - H(q), H(pi) + H(p.sum(1)) - H(qx), H(pi) + H(p.sum(0)) - H(qy)
    return mi(p) + Iz - Ix - Iy, 2 * Iz - Ix - Iy, 1 - float((p * (r ** 2).sum(0)).sum()), H(pi) - Iz


def temper(p: Arr, name: str, seeds: int = 200) -> None:
    """Sharpen the optimal posterior without merging labels: r_beta ~ r^beta."""
    n = p.shape[0]
    S = Source(p)
    mask = p > 0
    rng = np.random.default_rng(0)
    if n > 6:                                    # cyclic: one translated bump per symbol
        x = np.arange(n)
        D = np.minimum(np.abs(x[:, None] - x[None]), n - np.abs(x[:, None] - x[None]))
        g = np.exp(-(D / (0.11 * n)) ** 2)
        r0 = np.where(mask[None], g[:, :, None] * g[:, None, :], 0)
        r0 = em(p, r0 / np.where(mask, r0.sum(0), 1.0)[None], 0, 20000)
    else:                                        # few labels, so that no label is duplicated
        r0 = min((soft(p, rng, k, starts=20) for k in (2, 3)), key=lambda t: round(t[0], 9))[1]
    tau, h0 = score_channel(p, r0)
    T = S.hard(ks=(2, 3, 4, 5), restarts=3)[0]
    print('%s tau %.6f labels %d H(V|Z) %.3f  best code/tau %.4f' % (name, tau, r0.shape[0], h0, T / tau), flush=True)
    price = lambda a: a * lgamma(1 - 1 / a) - 0.5772156649015329          # the race price j(a)
    for beta in (1, 1.5, 2, 3, 4, 8, 20):
        r = np.where(mask[None], r0 ** beta, 0)
        r = r / np.where(mask, r.sum(0), 1.0)[None]
        M, B, d, hv = parts(p, r)
        U = M + 4 * B + 3 * price(3.0) * d
        vals = []
        for _ in range(seeds):
            E = rng.exponential(size=r.shape[0])
            with np.errstate(divide='ignore'):
                g = np.where(mask, (E[:, None, None] / np.where(r > 0, r, 1e-300)).argmin(0), 0)
            vals.append(S.score(S.cells(g)))
        print('   beta %4.1f  E/tau %.3f  M/tau %.3f  B/tau %.3f  d %.3f  H %.3f   M + 4B + 3j(3)d = %.3f tau   (E + 3H)/tau %.3f   race mean/tau %.3f' %
              (beta, (M + B) / tau, M / tau, B / tau, d, hv, U / tau, (M + B + 3 * hv) / tau, np.mean(vals) / tau), flush=True)


def labels(p: Arr, name: str) -> None:
    """Best soft score with at most k labels, relative to tau (random starts, so upper estimates)."""
    rng = np.random.default_rng(0)
    tau = soft(p, rng, min(p.size, 2 * max(p.shape)), starts=4)[0]
    S = Source(p)
    mask = p > 0
    print('%s tau %.6f' % (name, tau), flush=True)
    for k in (2, 3, 4, 5, 6, 8):
        if k > p.size:
            break
        e, r = soft(p, rng, k, starts=16, iters=6000)
        M, B, d, hv = parts(p, r)
        vals = []
        for _ in range(200):
            E = rng.exponential(size=r.shape[0])
            with np.errstate(divide='ignore'):
                g = np.where(mask, (E[:, None, None] / np.where(r > 0, r, 1e-300)).argmin(0), 0)
            vals.append(S.score(S.cells(g)))
        print('   k=%d  score/tau %.4f  H(V|Z) %.3f  d %.3f  M + 4B + 3j(3)d = %.3f tau  race mean/tau %.3f' %
              (k, e / tau, hv, d, (M + 4 * B + 3 * (3 * lgamma(2 / 3) - 0.5772156649015329) * d) / tau, np.mean(vals) / tau), flush=True)


def merge(p: Arr, name: str) -> None:
    """Pair merge condition on path latents: 2 JS(a) + 2 JS(b) - (3 - s) JS(q) - s h(lam) >= 0."""
    def js(l: float, u: Arr, v: Arr) -> float:
        return H(l * u + (1 - l) * v) - l * H(u) - (1 - l) * H(v)

    sgrid = np.array([0.1, 0.3, 1.0, 2.0])
    out = path(p, sgrid)
    for s, r in zip(sgrid, out['chan']):
        q = r * p[None]
        pi = q.sum((1, 2))
        q, pi = q[pi > 1e-9], pi[pi > 1e-9]
        slack, sep = np.inf, np.inf
        for i in range(len(pi)):
            for j in range(i + 1, len(pi)):
                l = pi[i] / (pi[i] + pi[j])
                qi, qj = q[i] / pi[i], q[j] / pi[j]
                h = -l * np.log(l) - (1 - l) * np.log(1 - l)
                slack = min(slack, (2 * js(l, qi.sum(1), qj.sum(1)) + 2 * js(l, qi.sum(0), qj.sum(0)) - (3 - s) * js(l, qi, qj) - s * h) / h)
                sep = min(sep, js(l, qi, qj) / h)
        print('%s s %.1f  labels %d  least slack/h %.4f  least JS(q)/h %.4f  (s/(1+s) = %.4f)' % (name, s, len(pi), slack, sep, s / (1 + s)), flush=True)


def main() -> None:
    mode, names = sys.argv[1], sys.argv[2:]
    if mode == 'race':
        for nm in names:
            race(source(nm), nm)
    elif mode in ('temper', 'labels', 'merge'):
        for nm in names:
            {'temper': temper, 'labels': labels, 'merge': merge}[mode](source(nm), nm)
    elif mode == 'path':
        sgrid = np.concatenate([[0, 0.01, 0.02, 0.05], np.arange(0.1, 3.0001, 0.1)])
        kap = []
        for nm in names:
            t0 = time.time()
            out = path(source(nm), sgrid)
            k = out['H'] / out['E']
            kap.append(k)
            # exactly, the integral of kappa/(1 + s kappa) over [0, 3] is ln(T/tau); the grid starts at 0.01
            print('%s tau %.6f T %.6f ratio %.5f  exp(integral over [0.01, 3]) %.5f  lines %d  %.0fs' %
                  (nm, out['tau'], out['T'], out['T'] / out['tau'], np.exp(np.trapezoid((k / (1 + sgrid * k))[1:], sgrid[1:])), out['lines'], time.time() - t0), flush=True)
            for s, f, e, h in zip(sgrid, out['f'], out['E'], out['H']):
                print('   s %.2f  f/tau %.5f  E/tau %.5f  H %.5f  kappa %.4f' % (s, f / out['tau'], e / out['tau'], h, h / e))
        # the value at s = 0 depends on which optimum the iteration found, so start the envelope after it
        top = np.max(np.array(kap)[:, 1:], 0)
        print('pointwise largest kappa over %s: exp(integral over [0.01, 3]) = %.4f' % (' '.join(names), np.exp(np.trapezoid(top / (1 + sgrid[1:] * top), sgrid[1:]))))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
