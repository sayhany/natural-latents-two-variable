"""Interpolate the two sides of each clock test.

The left and right factors are chosen separately. They constrain
the lower threshold for the time ratio of the earliest rival.
The menus select a small subset of a common table of eligible tests.
"""

import functools as ft
import math
from fractions import Fraction
from functools import partial

import charges as price
import numpy as np
import scipy.optimize as sop
from curve import F, U, divide, ff, ge, ir, logfloor


def solution(matrices, vec, wt=None, eps=1.0e-11):
    # M v ≤ N w, v>=0, controls w>=0 and may be sparse
    M, N = matrices
    w = ff(vec)
    S = M * w
    B = N @ w
    I = np.flatnonzero(w > 1.0e-15)
    R = S[:, I]
    J = R.sum(1) > 1.0e-22
    B = B[J]
    R = R[J] / B[:, None]
    p = R.sum(0) > 0
    I = I[p]
    R = R[:, p]
    out = np.zeros_like(w)
    if len(I) == 0:
        return ir(out)
    J = R.sum(0)
    # minimize adverse discount versus endpoints
    v = np.linalg.lstsq(R, np.ones(len(R)), rcond=None)[0]
    w0 = abs(v).clip(0.02, 200.0)
    A = R * w0
    obj = w0 * J
    if wt is not None:
        obj = obj * wt[I]
    h = sop.linprog(
        -obj,
        A,
        np.ones(len(R)),
        bounds=(0.0, None),
        method="highs",
        options={"threads": 1, "primal_feasibility_tolerance": 1e-9},
    )
    if h.x is None:
        print(h.message)
        return ir(out)
    out[I] = h.x * w0
    y = out * w
    r = ir(y)
    # remove any small violations at tail supports
    R = M[:, I]
    for _ in range(3):
        X = M @ ff(r)
        frac = (N @ w) / (X + 1.0e-100)
        rat = np.where(R > 0.0, frac[:, None], 2.0).min(0)
        r[I] = np.array(
            [max(0, int(ri * min(1.0, q) * (1.0 - eps))) for ri, q in zip(r[I], rat)], object
        )
    return r


@ft.lru_cache(None)
def pool(a, c, tol=0.014, mode=0):
    r = np.unique(
        np.r_[np.arange(0.36, 0.96, 0.04), 0.96, 0.98, 0.99, 1.0, 1.04, 1.08, 1.12, 1.16]
    )
    f = np.array([0.3, 0.5, 0.8, 1.0, 1.3, 1.65, 2.0, 2.5, 3.0, 3.6, 4.2, 5.0, 6.0, 7.5])
    if mode == 1:
        r = r[::2]
        f = f[::2]
    r, f = (v.ravel() for v in np.meshgrid(r, f))
    z = r * f < 1.235 * a
    r = r[z]
    f = f[z]
    g = np.array(
        [price.make_ticket(a, tol, c, F, t, n=42, code=False) * 0.9 for F, t in zip(f, r)]
    )
    return r, f, g


def shift_data(o, sign, ns, loss):
    # ns= n*s as rational. k=ceil ns. D, etc from Lean function.
    k = math.ceil(ns)
    a = k - ns
    d = a.denominator
    u = a.numerator
    assert 0 <= u < d
    rp = o.r if sign == 1 else o.r.inv()
    p = price.std(o.L**sign)
    i, j = price.steps(U, p)
    z = math.exp(-loss / U) * ((p / U) ** (-float(a)))
    b = price.std(z * (1.0 - 3.0e-10))
    j0, j1 = price.steps(U, b)
    assert (logfloor(U, b, j0 - j1) - loss) * d + logfloor(U, p, i - j) * u >= 0
    phi = F(rp.d * (d * p * b), (rp.d * ((d - u) * p) + rp.n * (u * U)) * U)
    st = (p, b, j0, j1, i, j)
    return k, phi, rp, st


def changes(z, sign, L, loss, left, act=True):
    ns = z.n * L
    mat = []
    spec = []
    for o in z.pieces:
        k, ph, rp, st = shift_data(o, sign, ns, loss)
        R = ph * (rp ** (k + z.m)) if left else ph * (rp**k) / (rp**z.n)
        spec.append((st, R))
        if o.tail:
            continue
        D = R.d
        P = R.n
        C = divide([w * D for w in o.W] + [w * P for w in o.W], o.D * D, o)
        M = np.zeros((len(C), 2 * z.N))
        M[:, o.idx] = C[:, : len(o.idx)]
        M[:, o.idx + z.N] = C[:, len(o.idx) :]
        mat.append(M)
    T = np.vstack(mat)
    z.spec[left, sign] = spec
    return T[:, : z.N], T[:, z.N :]


def fits(z, key, WW, QQ):
    for o, (_, R) in zip(z.pieces, z.spec[key]):
        c = o.avg(WW) * R - o.avg(QQ)
        if not ge(c):
            return False
    return True


def round_down(z, key, WW, QQ):
    for c in [None, 0.99999999, 0.99999, 0.999, 0.98, 0.8]:
        if c:
            QQ = np.array([int(t * c) for t in QQ], object)
        if fits(z, key, WW, QQ):
            return QQ
    raise ValueError(("Ratio", key))


def discount_curves(
    s, a, L, loss=0.001, bump=0.8, sp=0.72, offset=0.0, vmax=3.0, verbose=False, **kw
):
    z = s.a1.hint
    z.spec = {}
    t = ff(z.f) / 2.0
    m = s.m
    v = np.sqrt(m / s.rho)
    step = max(0.032, min(0.27, v * 0.75 * bump))
    wid = step * sp
    ctr = np.arange(offset * step, min(0.88, max(v * vmax, 0.09)), step)
    W = np.exp(-0.5 * ((t[:, None] - ctr) / wid) ** 2)
    W = W / np.maximum(W.sum(1)[:, None], 1.0e-8)
    W[-6:] = 0.0
    W[W < 1.0e-6] = 0.0
    out = []
    den = []
    a0 = Fraction(a).limit_denominator(10**8)
    b = z.p
    slope = (3 * a0 - 1 - 2 * b) / (6 * a0 * (1 + b))
    z.frac = slope * z.n
    z.loss = price.std(loss)
    for sign in (1, -1):
        j = int(sign < 0)
        U0 = z.pair[:, j]
        assert U0.min() >= 0, U0.min()
        H = changes(z, sign, slope, 0, False)
        Q = solution(H, U0)
        O = z.pieces[-1]
        R = z.spec[False, sign][-1][1]
        if not j:
            Q[-6:] = np.array([max(0, int(w * 0.999999)) for w in z.pair[-6:, 1]], object)
        else:
            Q[-6:] = np.array(
                [max(0, int(w * math.exp(z.cap * (1.0 - L)) * 0.999999)) for w in z.pair[-6:, 1]],
                object,
            )
        for u in range(40):
            if ge(O.avg(U0) * R, O.avg(Q)):
                break
            Q[-6:] = np.array([int(x * 0.91) for x in Q[-6:]], object)
        else:
            Q[-6:] = 0
        Q = round_down(z, (False, sign), U0, Q)
        den.append(Q)
        X = changes(z, sign, slope, z.loss, True)
        opts = []
        for i, cc in enumerate(ctr):
            WW = np.array(
                [max(0, int(q * w * (1.0 - 1.0e-12))) for q, w in zip(z.wl[:, j], W[:, i])], object
            )
            if not max(WW):
                continue
            P = round_down(z, (True, sign), WW, solution(X, WW))
            opts.append((cc, WW, P))
        out.append(opts)
    return out, np.stack(den, 1)


def base_menu(s, g, j, u, x, cut):
    r, f, _ = pool(s.aa, s.c0, s.tol0)
    m = s.m
    ds = [(0.52, 1.3), (0.44, 1.65), (0.76, 1.65)]
    if m < 0.019:
        ds = [(0.56, 1.65), (0.8, 2.0)]
    if m < 0.010:
        ds = [(0.68, 2.0), (0.88, 2.5)]
    if m < 0.003:
        ds = [(0.8, 2.5), (0.92, 2.5)]
    if m < 0.001:
        ds = [(0.92, 2.5), (0.96, 2.5)]
    if m < 0.000075:
        ds = [(0.96, 2.5)]
    if m > 0.041:
        ds = [(0.56, 0.8), (0.68, 0.8)]
    return np.unique([np.argmin(abs(r - t) + abs(f - w)) for t, w in ds])


def wide_menu(s, g, j, u, x, cut):
    r, f, _ = pool(s.aa, s.c0, s.tol0)
    m = s.m
    ds = [(0.52, 1.3), (0.64, 1.65), (0.76, 1.65), (0.44, 1.65)]
    if m < 0.019:
        ds = [(0.56, 1.65), (0.68, 1.65), (0.8, 2.0), (0.88, 2.5)]
    if m < 0.007:
        ds = [(0.68, 2.0), (0.8, 2.5), (0.88, 2.5), (0.96, 3.0)]
    if m < 0.002:
        ds = [(0.84, 2.5), (0.9, 2.5), (0.96, 2.5)]
    if m > 0.041:
        ds = [(0.44, 0.8), (0.56, 0.8), (0.68, 0.8)]
    return np.unique([np.argmin(abs(r - t) + abs(f - w)) for t, w in ds])


def middle_menu(s, g, j, u, x, cut):
    r, f, _ = pool(s.aa, s.c0, s.tol0)
    m = s.m
    B = math.sqrt(m / s.rho)
    ds = [(0.4, 1.3), (0.48, 1.3), (0.56, 1.3)] if B > 0.239 else [(0.56, 1.3), (0.64, 1.65)]
    if B < 0.19:
        ds = [(0.52, 1.3), (0.64, 1.65), (0.72, 2.0)]
    if B < 0.15:
        ds = [(0.6, 1.3), (0.68, 1.65), (0.76, 2.0)]
    if B < 0.104:
        ds = [(0.72, 1.65), (0.8, 2.0), (0.84, 2.5)]
    if B < 0.067:
        ds = [(0.8, 2.0), (0.88, 2.5), (0.92, 2.5)]
    if B < 0.039:
        ds = [(0.88, 2.5), (0.92, 2.5), (0.96, 2.5)]
    return np.unique([np.argmin(abs(r - t) + abs(f - w)) for t, w in ds])


def discounts(s, P, vr, Tw, f, a, c, L, tol=0.014, loss=0.001, choice=base_menu, maxid=5, **kw):
    z = s.a1.hint
    if not hasattr(z, "curves"):
        z.curves = discount_curves(s, a, L, loss=loss, **kw)
    options, Q = z.curves
    cap = 1.25 * a
    r, fee, g = pool(a, c, tol)
    s.aa = a
    s.c0 = c
    s.tol0 = tol
    high = c * np.log1p(g / c)
    s.rids = []
    for j, sign in enumerate((1.0, -1.0)):
        right = s.orient(ff(Q))[:, j]
        y = 1.0 + sign * s.y
        for i, (t, W, V) in enumerate(options[j]):
            v = s.left(ff(V)) * right
            w = s.left(ff(W)) * y
            h = np.flatnonzero(w > 0.0)
            if len(h) == 0:
                continue
            pay = np.sqrt((r - v[h, None] / w[h, None]).clip(min=0.0) * fee / cap)
            G = np.zeros((s.N, len(g)))
            G[h] = high * (1.0 + 2 * cap * (pay + np.log1p(-pay)) / g) * w[h, None]
            I = choice(s, G, j, W, 0.0, maxid)
            if not len(I):
                continue
            u = vr("r" + str(j) + "_" + str(i), len(I), True)
            s.rids.append((u, j, i, t, r[I], fee[I], g[I]))
            s.sel.append(u)
            P.co(u, G[h[:, None], I], Tw[h, None])


base_discounts = partial(discounts, choice=base_menu)
middle_discounts = partial(discounts, choice=middle_menu)
wide_discounts = partial(discounts, choice=wide_menu)
