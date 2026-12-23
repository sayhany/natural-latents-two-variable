# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "numba", "jax"]
# ///
"""Ascent of (heuristic hard score)/(fitted soft score) over ALL laws of a given size.

Sequential linear programming with a trust region.  At the current law the soft score is replaced by
the score of its fitted channel (a smooth upper model of tau) and the hard score by the least score
of a pool of locally optimal codes (each smooth in the law).  One linear program moves the log
masses, the move is accepted only if a fresh soft and hard search confirm an increase, and new
codes found at rejected points are added as cuts.  The quotient is NOT a bound: its numerator is
only an upper bound for T.  See ../Screens.md.

Usage (from this directory):
  uv run ascend.py run NX NY [seed] [iters] [START] [noise]   START: rand, cyc, six, C14 or a .json law
  uv run ascend.py grow START.json MAXSIZE [procs] [trials]   split a row and a column, ascend, keep the best
Laws are written to data/ as JSON matrices.
"""
import json, sys, time
from multiprocessing import get_context
from pathlib import Path
import numpy as np
import jax, jax.numpy as jnp
from scipy.optimize import linprog
from fast import Source, em, score_channel, mi

jax.config.update('jax_enable_x64', True)
Arr = np.ndarray
data = Path(__file__).resolve().parent / 'data'


def xlogx(v):
    return jnp.where(v > 0, v * jnp.log(jnp.where(v > 0, v, 1.0)), 0.0)


def ent(v):
    return -xlogx(v).sum()


@jax.jit
def code_score(theta, oh):
    """Score of the code with indicator oh[k, x, y] at the law softmax(theta)."""
    p = jax.nn.softmax(theta.ravel()).reshape(theta.shape)
    q = oh * p[None]
    B = -2 * xlogx(q.sum(2)).sum() - 2 * xlogx(q.sum(1)).sum() + xlogx(q.sum((1, 2))).sum()
    return B - ent(p) - ent(p.sum(1)) - ent(p.sum(0))


@jax.jit
def channel_score(theta, r):
    """Score of the fixed channel r[i, x, y] at the law softmax(theta)."""
    p = jax.nn.softmax(theta.ravel()).reshape(theta.shape)
    q = r * p[None]
    return 2 * ent(p) - ent(p.sum(1)) - ent(p.sum(0)) - 3 * ent(q) + 2 * ent(q.sum(2)) + 2 * ent(q.sum(1)) - ent(q.sum((1, 2)))


grad_code = jax.jit(jax.value_and_grad(code_score))
grad_channel = jax.jit(jax.value_and_grad(channel_score))


def soft(p: Arr, warm: Arr | None, seed: int, rand: int, iters: int = 20000) -> tuple[float, Arr]:
    k = min(p.size, 3 * max(p.shape))
    rng = np.random.default_rng(seed)
    mask = p > 0
    cands = [] if warm is None else [warm]
    for _ in range(rand):
        cands.append(rng.dirichlet(np.ones(k) * 0.3, size=p.shape).transpose(2, 0, 1))
    best = (mi(p), np.ones((1,) + p.shape))
    for r in cands:
        r = em(p, np.where(mask[None], r, 0), 0, iters)
        v = score_channel(p, r)[0]
        if v < best[0] - 1e-13:
            best = (v, r)
    return best


def codes(S: Source, pool: list[tuple[int, ...]], seed: int, kmax: int, steps: int) -> dict[tuple[int, ...], float]:
    """Distinct locally optimal codes with their scores: the pool re-polished, plus fresh annealing."""
    found: dict[tuple[int, ...], float] = {}

    def put(v: float, g: Arr) -> None:
        g = np.unique(g, return_inverse=True)[1]
        _, first = np.unique(g, return_index=True)
        order = np.argsort(first)
        rel = np.empty_like(order)
        rel[order] = np.arange(len(order))
        key = tuple(rel[g].tolist())
        found[key] = min(v, found.get(key, np.inf))

    put(S.mi, np.zeros(len(S.ps), np.int64))
    for g0 in pool:
        g0 = np.array(g0, np.int64)
        put(*S.polish(g0, int(g0.max()) + 2))
    for k in range(2, kmax + 1):
        for j in range(3):
            put(*S.sa(k, steps, seed * 100 + 7 * k + j))
    return found


def ascend(theta: Arr, iters: int = 200, seed: int = 0, delta: float = 0.1, log=print, tol: float = 0.03) -> tuple[float, Arr]:
    """Returns the final quotient and law."""
    nx, ny = theta.shape
    kmax = min(8, max(nx, ny))

    def evaluate(th: Arr, pool: list, warm: Arr | None, it: int):
        p = np.exp(th - th.max())
        p /= p.sum()
        S = Source(p)
        t, r = soft(p, warm, seed + it, rand=1 if warm is not None else 4)
        found = codes(S, pool, seed + it, kmax, 150 * p.size + 20000)
        return p, S, t, r, found, min(found.values())

    p, S, t, r, found, T = evaluate(theta, [], None, 0)
    cur = T / t if t > 1e-9 else 0.0
    for it in range(1, iters + 1):
        if t < 1e-9:
            break
        act = [(k, v) for k, v in sorted(found.items(), key=lambda kv: kv[1]) if v / t <= cur + tol][:60]
        pool = [k for k, v in act]
        Dv, Dg = grad_channel(jnp.array(theta), jnp.array(r))
        Dv, Dg = float(Dv), np.asarray(Dg).ravel()
        rows, rhs = [], []
        for key, v in act:
            G = S.matrix(np.array(key))
            kk = int(G.max()) + 1
            oh = np.zeros((max(nx * ny, 2),) + p.shape)
            oh[:kk] = np.where((p > 0)[None], (G[None] == np.arange(kk)[:, None, None]).astype(float), 0)
            Nv, Ng = grad_code(jnp.array(theta), jnp.array(oh))
            Nv, Ng = float(Nv), np.asarray(Ng).ravel()
            rows.append(np.concatenate([-(Ng / Dv - Nv * Dg / Dv ** 2), [1.0]]))        # t - grad.d <= value
            rhs.append(Nv / Dv)
        c = np.zeros(nx * ny + 1)
        c[-1] = -1
        res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(-delta, delta)] * (nx * ny) + [(None, None)], method='highs')
        if res.status != 0:
            delta *= 0.5
            continue
        thn = theta + res.x[:-1].reshape(nx, ny)
        pn, Sn, tn, rn, foundn, Tn = evaluate(thn, pool, r, it)
        new = Tn / tn if tn > 1e-9 else 0.0
        if new > cur + 1e-9:
            theta, p, S, t, r, T, cur, found = thn, pn, Sn, tn, rn, Tn, new, foundn
            delta = min(delta * 1.3, 0.5)
        else:                                       # keep the codes that beat the model, as cuts at the incumbent
            for key in foundn:
                if key not in found:
                    found[key] = S.score(np.array(key, np.int64))
            delta *= 0.6
        if it % 10 == 0 or delta < 1e-5:
            log('  it %3d quotient %.6f model %.6f hard %.6f soft %.6f active %d step %.2g' % (it, cur, res.x[-1], T, t, len(act), delta))
        if delta < 1e-5:
            break
    return cur, p


def start_law(start: str, nx: int, ny: int, rng: np.random.Generator, noise: float) -> Arr:
    if start == 'rand':                             # noisy band
        i = np.arange(nx)[:, None] * (ny - 1) / max(nx - 1, 1)
        return -(i - np.arange(ny)[None]) ** 2 / (2 * rng.uniform(0.6, 1.6) ** 2) + rng.normal(size=(nx, ny)) * 0.5
    if start == 'cyc':
        d = np.abs(np.arange(nx)[:, None] - np.arange(ny)[None])
        return -np.minimum(d, nx - d) ** 2 / (2 * (0.1 * nx) ** 2) + rng.normal(size=(nx, ny)) * noise
    if start in ('six', 'C14'):
        from paths import source
        return np.log(source(start)) + rng.normal(size=(nx, ny)) * noise
    return np.log(np.array(json.loads(Path(start).read_text()))) + rng.normal(size=(nx, ny)) * noise


def split_trial(args: tuple[Arr, int, int, int]) -> tuple[float, Arr]:
    p, i, j, seed = args
    rng = np.random.default_rng(seed)
    th = np.log(np.maximum(p, 1e-300))
    f = rng.uniform(0.3, 0.7)
    row = th[i:i + 1]
    th = np.concatenate([th[:i], row + np.log(f) + rng.normal(size=row.shape) * 0.15, row + np.log(1 - f) + rng.normal(size=row.shape) * 0.15, th[i + 1:]], 0)
    f = rng.uniform(0.3, 0.7)
    col = th[:, j:j + 1]
    th = np.concatenate([th[:, :j], col + np.log(f) + rng.normal(size=col.shape) * 0.15, col + np.log(1 - f) + rng.normal(size=col.shape) * 0.15, th[:, j + 1:]], 1)
    return ascend(th, 260, seed, log=lambda s: None)


def main() -> None:
    log = lambda s: print(s, flush=True)
    t0 = time.time()
    data.mkdir(exist_ok=True)
    if sys.argv[1] == 'run':
        nx, ny = int(sys.argv[2]), int(sys.argv[3])
        seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        iters = int(sys.argv[5]) if len(sys.argv) > 5 else 300
        start = sys.argv[6] if len(sys.argv) > 6 else 'rand'
        noise = float(sys.argv[7]) if len(sys.argv) > 7 else 0.02
        cur, p = ascend(start_law(start, nx, ny, np.random.default_rng(seed), noise), iters, seed, log=log)
        out = data / ('run_%dx%d_%d_%s.json' % (nx, ny, seed, Path(start).stem))
        out.write_text(json.dumps(p.tolist()))
        log('quotient %.6f  %dx%d seed %d start %s  written to %s  %.0fs' % (cur, nx, ny, seed, start, out.name, time.time() - t0))
    elif sys.argv[1] == 'grow':
        p = np.array(json.loads(Path(sys.argv[2]).read_text()))
        maxsize = int(sys.argv[3])
        procs = int(sys.argv[4]) if len(sys.argv) > 4 else 4
        trials = int(sys.argv[5]) if len(sys.argv) > 5 else 12
        rng = np.random.default_rng(0)
        while max(p.shape) < maxsize:
            nx, ny = p.shape
            jobs = []
            for t in range(trials):
                i, j = int(rng.integers(nx)), int(rng.integers(ny))
                if t % 4 == 3 and nx == ny:
                    j = i                               # split the same index on both sides
                jobs.append((p, i, j, int(rng.integers(1 << 30))))
            with get_context('spawn').Pool(procs) as pool:
                res = sorted(pool.map(split_trial, jobs), key=lambda r: -r[0])
            p = res[0][1]
            (data / ('grown_%dx%d.json' % p.shape)).write_text(json.dumps(p.tolist()))
            log('%dx%d -> %dx%d: best %.6f  all %s  %.0fs' % (nx, ny, nx + 1, ny + 1, res[0][0], np.round([r[0] for r in res], 4).tolist(), time.time() - t0))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
