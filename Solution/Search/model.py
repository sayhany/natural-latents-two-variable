"""Set up the global and per-cell variables for each width group.

The six linear expressions are the coefficients of the joint densities,
the two marginal charges, their product and the replica density. After
the two orientations are combined they supply the eight coefficients
in cells.cpp. Endpoint comparisons share their curve data and objective.
"""

import math
from types import SimpleNamespace

import numpy as np
import scipy.sparse as spa
from curve import C as fixed
from curve import F as Fra
from curve import Shape, ff, fit_curve, inp, knots, odd_contrast, response
from discount import base_discounts, middle_discounts, wide_discounts
from solver import WidthProgram


def price_and_refund(a):
    y = 1 / a

    def last(t):
        return 0.25 + t * 0.2 + t * t / 6 + t**3 / 7 + t**4 / (8 * (1 - t))

    price = a * (
        1.644935 * 0.5 * y * y
        + 1.202059 / 3 * y**3
        + y**4 * (last(y) + 0.082324 * last(y / 2))
    )
    A = 1 / (a - 1)
    B = 1 / (4 * a - 2)
    C = 1 / (18 * a - 6)
    k = 5 / (6 * a - 2)
    err = (
        A / 2
        + (k * k - 2 * A * k - B) / 4
        + (A * k * k + 2 * B * k + C) / 4
        - 3 * (B * k * k + 2 * C * k) / 8
        + 3 * C * k * k / 4
    )
    return 3 * price, 3 * (price - err) ** 2 / 0.28769


class Coefficients:
    """Collect the sparse linear map from global variables to cell data."""

    def __init__(self):
        self.n = 0
        self.a = []
        self.ind = []
        self.j = []

    def var(self, count):
        self.n += count
        return np.arange(self.n - count, self.n)

    def co(self, mat, w, dest):
        r, c, v = np.broadcast_arrays(dest, np.asarray(mat), w)
        self.ind.append(r.ravel())
        self.j.append(c.ravel())
        self.a.append(v.ravel())


def scale(s, wt, wd):
    # Γ scaling
    v = s.m / s.rho
    X = s.left(s.a1.sqr)[s.rid] / v
    Y = s.right(s.a1.sqr)[s.rid] / v
    w = (1.0 + 0.02 * (X * X + Y * Y)) ** wd
    s.wt = wt / w
    s.a *= s.wt
    s.f *= s.wt
    s.map = spa.diags(np.tile(s.wt, 8)) @ s.map
    s.c = s.c * s.wt


def make(b, m, shape, **opt):
    s = SimpleNamespace(m=m, b=b)
    s.rho = b / (1 + b)
    a = s.a1 = shape
    n = s.n = len(a.x)
    i, j, d = np.meshgrid(np.arange(n), np.arange(n), [1, -1], indexing="ij")
    s.i = i = i.ravel()
    s.j = j = j.ravel()
    s.d = d = d.ravel()
    s.N = len(i)
    s.ii = np.arange(s.N)
    s.vv0 = (j * n + i) * 2 + (d < 0)
    s.left = lambda z: z[i]
    s.right = lambda z: z[j]
    s.orient = lambda z: z[
        j[:, None], np.where(d[:, None] == 1, np.array([0, 1]), np.array([1, 0]))
    ]
    l, r, o = s.left, s.right, s.orient
    s.hx = l(a.h)
    s.hy = r(a.h)
    s.dx = l(1 + a.m)
    s.dy = r(1 + a.m)
    s.field = opt
    s.x = l(a.x)
    s.u = l(a.u)
    s.y = r(a.x) * d
    s.v = r(a.u) * d
    s.lx = 2 * (1.0 + s.rho) * l(a.t)
    s.ly = 2 * (1.0 + s.rho) * r(a.t) * d
    s.cA = np.sum(l(a.p) * o(a.p), 1) * 0.5
    s.dA = -s.cA - np.sum(l(a.lp) * o(a.p) + l(a.p) * o(a.lp), 1) * 0.5
    s.eA = np.sum(l(a.mass) * o(a.mass), 1) * 0.5
    s.cB = np.sum(l(a.wl) * o(a.p), 1) * 0.5
    s.dB = -s.cB - np.sum(l(a.ll) * o(a.p) + l(a.wl) * o(a.lp), 1) * 0.5
    s.angle = l(a.angle) + r(a.angle)
    vmax = min(1.0, (1 + s.rho) ** 2 / s.rho * m / (1 + m))
    s.sep = (l(a.sep) * s.dy + r(a.sep) * s.dx) / (1.0 + vmax)
    return s


def build_endpoint(
    s,
    x,
    a,
    bp,
    mref,
    L,
    hi,
    mrg=True,
    factor=None,
    odd=(0.0, 1.0, 3.0, np.inf),
    pad=0.0,
    rk=False,
    params=None,
    **kw,
):
    la0, c, delta, gamma = x
    mu = la0 + c - delta
    m = s.m
    r = s.rho
    v = m / r
    x = s.x
    y = s.y
    l = s.left
    R = s.right
    P = s.P = Coefficients()
    N = s.N
    Tq, Tr, Tv, Tw, Tc, Tt = np.arange(6 * N).reshape(6, -1)
    s.ids = {}
    s.bound = []
    s.sel = []
    s.offcol = []

    def vr(n, count=None, pos=False):
        if count is None:
            count = s.n
        z = P.var(count)
        s.ids[n] = z
        if pos:
            s.bound.extend(z)
        return z

    gain = vr("objective", 1)
    p = s.a1
    z = p.hint
    s.sep = l(p.sep) * s.dy + R(p.sep) * s.dx
    s.eB = np.zeros_like(s.d)
    s.dB += s.cB
    f = np.stack(
        [
            mu * s.eA,
            mu * s.dA,
            delta * s.eB,
            delta * s.dB,
            0.0 * s.d,
            c * (2.0 + s.angle),
        ]
    )
    norm = s.dx * s.dy
    P.co(gain, -norm, Tq)
    for j, (e, q) in enumerate([(Tq, Tr), (Tv, Tw)]):
        A = vr("A" + str(j))
        M = vr("M" + str(j))
        U0 = vr("U" + str(j))
        P.co(l(A), -s.dy, e)
        P.co(l(A), 1.0, q)
        P.co(l(M), s.d * R(p.sum) / np.sqrt(m), e)
        P.co(l(U0), (R(p.m) - mref) / m, e)
        B = vr("B" + str(j))
        Z = vr("Z" + str(j))
        s.offcol.append((B, Z))
        P.co(l(B), y / np.sqrt(m), q)
        P.co(l(Z), -1.0 / np.sqrt(m), q)
    K = vr("K")
    O = vr("O")
    T = vr("T")
    P.co(l(K), -s.dy, Tq)
    P.co(R(K), s.hx, Tv)
    P.co(l(O), -s.dy, Tv)
    P.co(l(O), s.hy, Tc)
    P.co(l(T), -s.hx * s.dy, Tv)
    P.co(l(T), 1.0, Tt)
    cv = vr("cov0", 1, True)
    P.co(
        cv,
        (
            l(p.quad) * s.dy
            - (1 - r) * (l(p.even) * R(p.even) + s.d * l(p.odd) * R(p.odd))
        )
        / v**2,
        Tq,
    )
    P.co(cv, l(p.sqr) * R(p.sqr) / v**2, Tr)
    s.con = []
    for j, k in enumerate(odd):
        F0, G0 = odd_contrast(p, m, hi, k)
        u = vr("con" + str(j), 1, True)
        P.co(u, l(F0) * R(F0) * s.d - l(G0), Tq)
        s.con.append((k, u, F0, G0))
    amt = price_and_refund(a)[0]
    hh = 0.158218 if a < 4.0 else 0.178294
    f[0] += hh * s.sep - amt * norm
    assert factor is not None
    change = ff(z.f)
    s.tilt = til0 = L * (l(change) + s.d * R(change))
    tl = abs(til0)
    s.tb = tl + np.expm1(-tl) - l(ff(z.e)) - R(ff(z.e))
    f[5] += 1.5 * a * factor * s.tb
    s.mb = np.zeros(N)
    if mrg and gamma > 0.0:
        q0 = 1.0 + x * y
        mg = ff(z.merge)
        m1 = (l(mg[:, 0]) * (1.0 + y) + l(mg[:, 1]) * (1.0 - y)) / 2
        m2 = (R(mg[:, 0]) * (1.0 + s.d * x) + R(mg[:, 1]) * (1.0 - s.d * x)) / 2
        direction = ff(z.dir)
        arg = 1.0 + l(direction) * s.d * R(direction)
        s.mb = (2 * bp + 1) * (m1 + m2 + q0 * np.log(arg / q0.clip(min=1.0e-30)))
        mix = vr("mix", 1, True)
        s.sel.append(mix)
        P.co(mix, gamma * s.mb, Tr)
    if rk:
        rk(s, P, vr, Tw, f, a, c, L, params=params, **kw)
    s.params = (np.r_[la0, c, delta, gamma, a], bp, L, factor, hh, amt)
    assert len(P.ind) == len(P.a) == len(P.j)
    P.mat = spa.csc_matrix(
        (np.concatenate(P.a), (np.concatenate(P.ind), np.concatenate(P.j))),
        shape=(6 * N, P.n),
    )
    P.mat.eliminate_zeros()
    idx = np.arange(s.N)
    tr = s.vv0
    ix = s.rid = idx[idx <= tr]
    iy = s.alt = tr[ix]
    s.nc = len(ix)
    s.a = np.stack([mu * s.cA[ix], delta * 0.5 * s.cB[ix], delta * 0.5 * s.cB[iy]])
    s.c = c
    A = P.mat.tocsr()

    def collapse(t):
        return [
            t[Tq[ix]] + t[Tq[iy]],
            t[Tr[ix]] + t[Tr[iy]],
            t[Tv[ix]],
            t[Tw[ix]],
            t[Tv[iy]],
            t[Tw[iy]],
            t[Tc[ix]] + t[Tc[iy]],
            t[Tt[ix]] + t[Tt[iy]],
        ]

    s.f = np.stack(collapse(f.ravel())) * 0.5
    s.map = spa.vstack(collapse(A), format="csr") * 0.5
    s.cols = P.n

    scale(s, wt=kw.get("wt", 0.55), wd=kw.get("wd", 0.65 if m < 0.04 else 0.38))
    s.opts = {"mLo": mref, "mHi": mref}
    s.block = SimpleNamespace(n=s.cols + 10 * s.nc)
    s.cross = np.arange(s.cols, s.cols + 3 * s.nc).reshape(3, -1)
    s.uvr = s.cross + 3 * s.nc
    s.E = s.cross[0] + 6 * s.nc
    return s


PATCH_SCALE = 10**8


def patch_coefficient(x):
    return Fra(int(x), PATCH_SCALE)


def cubic(a, y):
    return patch_coefficient(a[0]) + y * (
        patch_coefficient(a[1])
        + y * (patch_coefficient(a[2]) + y * patch_coefficient(a[3]))
    )


def fit_peak(z, v, u):
    cap = z.split[2]

    def T(o):
        y = o.r ** (z.m + z.n)
        return Fra(y.n - y.d, y.n + y.d) ** 2

    def f(o):
        return fixed(u) * cubic([0, *v[:3]], T(o))

    def w(o):
        e = T(o)
        p = 1 + o.w
        return (1 - fixed(u)) * (p * (e / (1 + fixed(cap)))) + fixed(u) * (
            p * cubic(v[3:7], e)
        )

    z.bonus = response(z, f, ep=5.0e-13)
    z.pnew = response(z, w, ep=5.0e-13)


def add_peak(sl, v, mx=0.155, rate=None):
    s = sl[0]
    z = s.a1.hint
    X, _, _, _, h, _ = s.params
    if rate is None:
        rate = X[1] / (X[1] + mx + h / 2.0)
    u = inp(math.floor(rate * 10**5) / 10**5)
    if not hasattr(z, "uold"):
        z.uold = z.unitsep.copy()
    if v is None:
        z.bonus = np.zeros_like(z.uold)
        z.pnew = z.uold.copy()
        u = 0
        v = np.zeros(12, dtype=int)
    else:
        fit_peak(z, v, u)
    z.pc = v
    z.patch_share = u
    z.unitsep = z.pnew
    for s in sl:
        if not hasattr(s, "fbase"):
            s.fbase = s.f.copy()
        s.f = s.fbase.copy()
        P = ff(z.unitsep - z.uold)[s.i]
        Q = ff(z.bonus)[s.i]
        i = s.rid
        j = s.alt
        s.f[0] += h * s.wt * (P[i] * s.dy[i] + P[j] * s.dy[j])
        s.f[2] += h * s.wt * Q[i] * s.dy[i]
        s.f[4] += h * s.wt * Q[j] * s.dy[j]
    return sl


def nodes_for(b, m, params):
    n, a = params["n"], params["stretch"]
    h, taper = params["height"], params["taper"]
    if not params.get("focus"):
        return knots(b, m, n=n, a=a, h=h, taper=taper)
    z = np.sqrt(m * (1 + b) / b)
    scale = min(a * z, 0.9)
    speed = np.arcsinh(h / scale)
    boost, start, stop = params["focus"]
    # Parametrize by length on the main part of the curve, allowing
    # additional points in the range of likely active constraints.
    r = np.linspace(0.0, 1.0, 4001)
    t = scale * np.sinh(speed * r)
    wt = 1 + boost / (1 + (t / (stop * z)) ** 6)
    if start > 0:
        wt -= boost / (1 + (t / (start * z)) ** 4)
    ct = np.cumsum(wt) - wt / 2
    u = (ct - ct[0]) / (ct[-1] - ct[0])
    q = np.interp(np.linspace(0.0, 1.0, n) ** (1.0 - taper), u, r)
    return scale * np.sinh(speed * q)


def solve(campaign, endpoints, params, control, cone):
    """Use one objective for all endpoints and constrain each pair of slopes."""
    b, bp = campaign["weight"], campaign["next"]
    x = np.array(campaign["price"])
    a = x[4]
    slope = (3 * a - 1.0 - 2 * b) / (6 * a * (1 + b))
    lo, hi = endpoints[0], endpoints[-1]
    m = (lo + hi) / 2
    controls = nodes_for(b, m, params)
    z = Shape(b, controls, den=params.get("den", 3300))
    mix = params["mix"]
    shape = fit_curve(z, hi, slope, bp, mrg=mix, clamp=True, skew=params.get("skew", 0))
    discount = {
        "base": base_discounts,
        "middle": middle_discounts,
        "wide": wide_discounts,
        "off": False,
    }[params["discount"]]
    odd = tuple(v if v is not None else np.inf for v in params["signed"])
    sl = []
    for width in endpoints:
        s = make(b, m, shape)
        sl.append(
            build_endpoint(
                s,
                x[:4],
                a,
                bp,
                width,
                slope,
                hi,
                mrg=mix,
                factor=campaign["rates"][params["rate"]],
                rk=discount,
                bump=params["bump"],
                wd=params["wd"],
                odd=odd,
            )
        )
        s.truehi = hi
    patch = params["patch"]
    add_peak(
        sl,
        None if patch is None else np.array(patch, int),
        mx=0.00001 if params.get("quiet", False) else 0.14,
    )
    solver = WidthProgram(sl, **cone)
    margin = solver.solve(**control)
    if not np.isfinite(margin) or margin <= 0:
        raise ArithmeticError(f"No positive margin ({margin})")
    solver.unpack()
    return solver
