"""Compute bounds on the reflected curve and its nonnegative half.

F represents a rational function over integer polynomials. Each Ray
carries the coefficients on one interval. Shape attaches a final
interval extending to infinity. Logarithm estimates use the scale and
the ratio 65/64 from Fixed.lean.
"""

import math
import warnings
from fractions import Fraction
from types import SimpleNamespace

import numpy as np
import scipy.optimize as sop
from flint import fmpz_poly as P

# SciPy forwards this HiGHS option even when its wrapper does not list it.
warnings.filterwarnings(
    "ignore", message="Unrecognized options detected.*threads", category=sop.OptimizeWarning
)
import spline as sp

U = 180504441117 * 10**15
LO = 15504186535942 * 180504441117
HI = 15504186535989 * 180504441117
step = math.log(65.0 / 64)


def inp(v):
    return round(v * U) if isinstance(v, (float, np.floating)) else int(v)


def ir(v):
    return np.array([round(t * U) for t in v], object)


def ff(v):
    return np.array(v / U, float)


def logfloor(x, y=U, n=None):
    x = int(x)
    y = int(y)
    if n is None:
        n = round(math.log(x / y) / step)
    a = max(n, 0)
    b = max(0, -n)
    z = x * 64**a * 65**b
    w = y * 65**a * 64**b
    k = U * (w * w + 19 * z * w + 10 * z * z)
    d = 3 * z * (3 * w * w + 6 * z * w + z * z)
    return z * k // d - w * k // d - 1 + a * LO - b * HI


def piv(w):
    assert w > 0
    r = round(w * U)
    n = round(math.log(U / r) / step)
    return (r, max(0, n), max(-n, 0))


def poly(v):
    return v if isinstance(v, P) else P([int(v)])


def at(v):
    return v if isinstance(v, F) else F(v)


def C(v):
    return F(inp(v), U)


class F:
    __slots__ = ["d", "n"]

    def __init__(s, n, d=1):
        s.n = poly(n)
        s.d = poly(d)

    def __mul__(s, x):
        if not isinstance(x, F):
            return F(s.n * poly(x), s.d)
        return F(s.n * x.n, s.d * x.d)

    def __neg__(s):
        return F(-s.n, s.d)

    def __add__(s, x):
        x = at(x)
        return F(s.n * x.d + s.d * x.n, s.d * x.d)

    def __sub__(s, x):
        return s + -x

    __radd__ = __add__
    __rmul__ = __mul__

    def __rsub__(s, x):
        return x + -s

    def __pow__(s, i):
        if i < 0:
            return s.inv() ** (-i)
        return F(s.n**i, s.d**i)

    def __truediv__(s, x):
        return s * at(x).inv()

    def __rtruediv__(s, x):
        return x * s.inv()

    def inv(s):
        return F(s.d, s.n)

    def up(s, k=None):
        if k is None:
            k = piv(s.center())
        r, p, n = k
        x = s.n * U
        y = s.d * r
        return F(
            (x - y) * (x * x + 19 * x * y + 10 * y * y), 3 * y * (3 * x * x + 6 * x * y + y * y)
        ) - C(logfloor(U, r, p - n))

    def lo(s, k=None):
        return -s.inv().up(k)

    def center(s):
        return int(s.n(1)) / int(s.d(1))

    def __str__(s):
        return str((s.n.degree(), s.d.degree()))


def rowvec(q):
    return [int(x) for x in q.coeffs()]


def ge(x, a=0):
    return all(k >= 0 for k in (at(x) - a).n.coeffs())


def comp(A, B):
    p = (A - B).n
    return (p.degree(), max([abs(int(k)).bit_length() for k in p.coeffs()] or [0]), ge(A, B))


def divide(Ps, Q, n):
    vals = [int(j) for j in Q.coeffs()]
    # coefficients for lanes with a nonzero denominator
    D = [q for q in vals if q]
    cols = [i for i, q in enumerate(vals) if q]
    assert min(D) > 0 and len(D) > 0, (len(D), min(D, default=0))
    # insert division through int/int to avoid overflow
    return np.array([[int(p[j]) / d for j, d in zip(cols, D)] for p in Ps]).T


class Ray:
    def __init__(o, s, p, t0, offset):
        a, b = p.ray[0].numerator, p.ray[0].denominator
        c, d = (p.ray[1].numerator, p.ray[1].denominator) if p.ray[1] else (1, 0)
        o.m = m = s.m
        o.n = n = s.n
        o.edge = p.ray
        o.r = F(P([a, c]), P([b, d]))
        o.tail = d == 0
        o.extra = max(0, 15 - m - 2 * n) if d else 0
        tu = [0, m, n, m + n, 2 * n, 2 * n + m]
        H = [o.r.n**u * o.r.d ** (m + 2 * n + o.extra - u) for u in tu]
        o.idx = np.array(p.idx) + offset
        o.W = [sum(a * int(b) for a, b in zip(H, w)) for w in p.T.T]
        o.D = sum(o.W)
        o.Q = p
        o.s0 = math.log(a / b) * n * 0.5
        o.s1 = math.log(c / d) * n * 0.5 if d else math.inf
        o.mid = 0.5 * (o.s0 + o.s1) if d else o.s0
        o.t0 = t0
        o.rx = o.r**n
        o.ru = o.r**m
        o.x = F(o.rx.n - o.rx.d, o.rx.n + o.rx.d)
        o.u = F(o.ru.n - o.ru.d, o.ru.n + o.ru.d)
        o.p = (1 + o.x, 1 - o.x)
        o.v = (1 + o.u, 1 - o.u)
        o.w = o.x * o.u
        o.sep = (o.x + o.u) ** 2 / (1 + o.w)
        o.quartic = o.w - F(m, n) * o.x**2 * (1 + o.w)
        o.angle = o.v[0] * o.v[1] / (o.p[0] * o.p[1])
        o.a = math.tanh(o.mid)
        o.b = math.tanh(o.mid * m / n)
        o.pv = [piv(1 + sg * o.b) for sg in (1.0, -1.0)]
        if o.tail:
            o.pv[0] = piv(2.0)
        o.pa = piv((1.0 - o.a**2) / (1.0 - o.b**2))
        o.K = F(a, b) if o.tail else o.r
        o.L = math.exp(o.mid * 2 / n)
        o.load = piv(1.0 / o.L)
        o.high = piv(o.L)
        o.llo = o.K.lo(o.load) * n
        o.lhi = o.K.up(o.high) * n

    def avg(o, v, den=U):
        return F(sum(w * int(v[i]) for w, i in zip(o.W, o.idx)), o.D * den)

    def condition(o, f, w=1, sign=1, rel=1):
        # linear relation w * sum W Z ≤ f * sum W , up to a positive constant scale
        w = at(w)
        f = at(f)
        l = w.n * f.d
        r = w.d * f.n
        d = w.d * f.d * o.D
        if rel == 2:
            d = o.D * l
        ps = [k * l for k in o.W] + [o.D * r]
        R = divide(ps, d, len(o.idx))
        return R[:, :-1] * sign, R[:, -1] * sign


class Shape:
    def __init__(s, b, kn, ep=None, den=3300):
        p = b if isinstance(b, Fraction) else Fraction(b).limit_denominator(70)
        s.p = p
        s.m = m = p.numerator
        s.n = n = p.numerator + p.denominator
        assert U % (m + n) == 0, (m, n)
        s.r = m / n
        s.b = float(p)
        parts = []
        for kp in [kn, [kn[-1], np.inf]]:
            for eps in [ep] if ep else [2.0e-9, 5.0e-8, 2.0e-6, 3.0e-5, 0.0003]:
                try:
                    w = sp.exact(m, n, kp, U, eps, den)
                    break
                except (ArithmeticError, AssertionError, ValueError) as e:
                    last = e
            else:
                raise last
            w.ep = eps
            parts.append(w)
        s.charts = parts
        s.Q = Q = np.vstack([a.Q for a in parts])
        s.N = len(Q)
        s.x, s.u, s.w, s.sq, s.z = [Q[:, i] for i in range(1, 6)]
        s.odd = s.z + (s.x * m - n * s.u) // (m + n)
        assert np.max(np.abs((s.x * m - n * s.u) % (m + n))) == 0
        s.pair = np.stack([U + s.x, U - s.x], 1)
        s.mass = np.stack([U + s.w + s.u + s.x, U + s.w - s.u - s.x], 1)
        s.knots = np.array([math.log(float(k)) * n * 0.5 for k in parts[0].ts])
        s.cap = s.knots[-1] * 2.0
        s.pieces = [
            Ray(w, p, s.cap / 2.0, k) for w, k in zip(parts, [0, len(parts[0].Q)]) for p in w.pieces
        ]
        s.buildhint()

    def buildhint(s):
        t = np.arctanh(ff(s.x).clip(-0.999999999999, 0.99999999999))
        t = s.t = np.minimum(t, s.cap * 0.5)
        s.lp_w = np.ones(s.N)


def response(s, fn, sgn=1, ep=3.0e-12, sc=None, lb=None):
    # compute near-feasible control vector with least-squares weights, then largest common lift
    H = []
    K = []
    for o in s.pieces:
        g = fn(o)
        if not isinstance(g, tuple):
            g = (g, F(1))
        if g[0] is None:
            continue
        f, w = g
        R, y = o.condition(f, w, sgn)
        z = np.abs(R).sum(1)
        t = z > 1.0e-14
        r = np.zeros((t.sum(), s.N))
        r[:, o.idx] = R[t] / z[t, None]
        H.append(r)
        K.append(y[t] / z[t])
    M = np.vstack(H)
    B = np.concatenate(K)
    v = np.linalg.lstsq(M, B, rcond=1.0e-16)[0]
    adj = B - M @ v
    if sc is None:
        sc = np.maximum(np.abs(adj), 1.0e-10)
    else:
        sc = np.full_like(B, sc)
    # normalize around fitted values for accuracy
    n = np.maximum(np.abs(M).T @ sc / np.abs(M).sum(0).clip(1.0e-10), 3.0e-14)
    d = (np.abs(M) @ n).clip(1.0e-14)
    c = np.abs(M).sum(0)
    L = n * c
    c = c * np.maximum(n / n.max(), 2.0e-6)
    bounds = (None, None) if lb is None else np.stack([(lb - v) / n, n * 0.0 + np.inf], 1)
    res = sop.linprog(
        -sgn * c,
        M * n[None, :] / d[:, None],
        adj / d,
        bounds=bounds,
        method="highs",
        options={
            "threads": 1,
            "primal_feasibility_tolerance": 1.0e-9,
            "dual_feasibility_tolerance": 1.0e-8,
        },
    )
    if res.x is None:
        res = sop.linprog(
            -sgn * L / max(L),
            M * n[None, :] / d[:, None],
            adj / d,
            bounds=bounds,
            method="highs",
            options={"threads": 1},
        )
    if res.x is None:
        res = sop.linprog(
            -M.sum(0), M, B, bounds=(lb, None), method="highs", options={"threads": 1}
        )
        if res.x is None:
            raise ValueError(res.message)
        q = res.x
    else:
        q = v + res.x * n
    rem = M @ q - B
    y = q - sgn * (max(0.0, rem.max()) + ep)
    for tol in [0.0, 1.0e-12, 1.0e-10, 1.0e-8, 1.0e-6]:
        x = ir(y - sgn * tol)
        for o in s.pieces:
            g = fn(o)
            if not isinstance(g, tuple):
                g = (g, F(1))
            f, w = g
            if f is None:
                continue
            if not ge((f - w * o.avg(x)) * sgn):
                break
        else:
            return x
    raise ValueError(f"Could not fit the bound at weight {s.p}")


def fit_log_terms(s):
    s.quartic = response(s, lambda o: o.quartic, ep=2.0e-16)
    s.sep = response(s, lambda o: o.sep, ep=1.0e-13)
    s.angle = response(s, lambda o: o.angle.lo(o.pa) / 2, ep=1.0e-13)
    for j in range(2):
        for o in s.pieces:
            if not j:
                o.log = []
            o.log.append(o.v[j].up(o.pv[j]))

    def sides(j):
        x = response(s, lambda o: (F(1), o.v[j]), ep=2.0e-12, lb=0.2)
        y = response(s, lambda o: o.p[j] * o.log[j], -1)
        z = response(s, lambda o: o.avg(x) * o.log[j], -1)
        assert x.min() > 0
        return x, y, z

    s.wl, s.lp, s.ll = [np.stack(e, axis=1) for e in zip(sides(0), sides(1))]
    return s


def fit_tilt(s, S):
    H = math.ceil(s.cap + 0.42)
    A = math.ceil((S + 2 * S * S * H) * 1.0e8 + 1) / 1.0e8
    B = math.ceil(S * S * 1.0e8 + 1) / 1.0e8
    f = []
    for o in s.pieces:
        if o.tail:
            continue
        x1, y1 = o.condition(o.llo)
        x2, y2 = o.condition(o.lhi)
        f.append((o, x1, y1, x2, y2))
    Fm = []
    Fm1 = []
    for o, X, Y, T, M in f:
        L1 = np.zeros((len(Y), s.N - 6))
        L2 = np.zeros((len(M), s.N - 6))
        L1[:, o.idx] = X
        L2[:, o.idx] = T
        Fm.extend([L1, L2])
        Fm1.extend([Y, M])
    z = np.linalg.lstsq(np.vstack(Fm), np.concatenate(Fm1), rcond=None)[0]
    f = ir(np.r_[z, np.full(6, s.cap)])
    s.H = H
    s.A = cA = inp(A)
    s.B = cB = inp(B)
    s.f = f
    V = f * f

    def fee(o, dir):
        F0 = o.avg(f)
        V0 = o.avg(V, U * U)
        p = F0 - o.llo if dir else o.lhi - F0
        return C(cA) * p + C(cB) * (V0 - F0 * F0) / 2

    def both(step):
        # separate upper fences plus joint maximum via smooth envelope costs
        return response(s, lambda o: fee(o, step), -1)

    # Check the actual denominator used for TiltAt.adjust. Splitting this
    # average into two fractions introduces an extra polynomial factor.
    def gap(o, e, k):
        combined = o.avg(2 * U**2 * e - cB * V, U**3)
        residual = (
            combined
            + C(cB) * o.avg(f) ** 2
            - 2 * C(cA) * (o.avg(f) - o.llo if k else o.lhi - o.avg(f))
        )
        return residual.n

    ee = np.maximum(both(False), both(True))
    for o in s.pieces:
        for k in range(2):
            val = gap(o, ee, k)
            if all(j >= 0 for j in val.coeffs()):
                continue
            step = gap(o, ee + 1, k) - val
            bump = max(
                (-int(val[j]) + int(step[j]) - 1) // int(step[j])
                for j in range(val.degree() + 1)
                if val[j] < 0
            )
            ee[o.idx] += bump
    for o in s.pieces:
        assert all(j >= 0 for k in range(2) for j in gap(o, ee, k).coeffs())
    s.e = ee

    return s


def knots(b, m, n=21, a=1.25, h=2.65, taper=0.0, **kw):
    z = np.sqrt(m * (1 + b) / b)
    scale = min(a * z, 0.9)
    q = np.linspace(0.0, 1.0, n) ** (1.0 - taper)
    return np.sinh(q * np.arcsinh(h / scale)) * scale


def separation(s, h):
    uu = (1 + s.r) ** 2 / s.r
    b = inp(uu / (1.0 + h) ** 2)

    # max shape slope in polynomial coordinates
    def lf(o):
        u = o.sep - C(b) * o.w
        return np.max(divide([u.n], u.d, o)[..., 0])

    a = inp(max(lf(o) for o in s.pieces) + 1.0e-13)
    cap = inp((a + b * h) / (U * (1.0 + h)) + 2.0e-11)
    for o in s.pieces:
        assert ge((C(a) + C(b) * o.w) * (1 + o.w), (o.x + o.u) ** 2)
    return a, b, cap


def offmatrix(s):
    C = []
    for o in s.pieces:
        f = o.u
        t = divide([w * f.n for w in o.W] + [w * f.d for w in o.W], o.D * f.d, o)
        z = np.zeros((t.shape[0], s.N * 2))
        z[:, o.idx] = t[:, : len(o.idx)]
        z[:, o.idx + s.N] = -t[:, len(o.idx) :]
        C.extend(z)
    return np.array(C)


def merges(s, bp, skew):
    # mixture weight t=(100+skew)/200
    th = Fraction(bp).limit_denominator(70)
    k = F(th.numerator + th.denominator, 2 * th.numerator + th.denominator)
    sigma = skew * 0.01
    kk = (bp + 1) / (2 * bp + 1)
    H = []
    K = []
    for o in s.pieces:
        t = np.linspace(0.0, np.pi, 12)
        g = (1 + np.cos(t)) / 2
        # evaluate as a Bernstein expansion
        d = max(w.degree() for w in o.W)
        j = np.arange(d + 1)
        M = (1 - g[:, None]) ** j * g[:, None] ** (d - j)
        h = M @ np.array([[int(w[i]) / int(o.D(1)) for w in o.W] for i in j])
        h = h / h.sum(1)[:, None]
        A = np.zeros((len(h), s.N))
        A[:, o.idx] = h
        X = h @ ff(s.x[o.idx])
        Y = h @ ff(s.u[o.idx])
        Z = h @ ff(s.w[o.idx])
        r = np.clip((X + Y) / (1 + Z), -1, 1)
        H.append(A)
        K.append(np.tanh(kk * np.arctanh(sigma * r)))
    gg = np.vstack(H)
    v = np.concatenate(K)
    # Keep near-null directions close to the pointwise value.
    rat = np.clip(ff(s.x + s.u) / ff(U + s.w), -1, 1)
    baseline = np.tanh(kk * np.arctanh(sigma * rat))
    u = baseline + np.linalg.lstsq(gg, v - gg @ baseline, rcond=1.0e-9)[0]
    s.dir = ir(np.clip(u, -0.99999, 0.99999))
    for o in s.pieces:
        o.pkap = [piv(1.0 / (1.0 + j * o.a)) for j in (1.0, -1.0)]
        o.ap = []
        o.lc = []
        for j in (1, -1):
            q = F(
                4 * ((100 + j * skew) * o.rx.n * o.ru.n + (100 - j * skew) * o.rx.d * o.ru.d),
                200 * (o.rx.n + o.rx.d) * (o.ru.n + o.ru.d),
            )
            qq = 1 + j * o.avg(s.dir)
            a = piv(1 / q.center())
            b = piv(qq.center())
            o.ap.append((a, b))
            o.lc.append(k * q.lo(a) - qq.up(b))

    def side(j):
        return response(s, lambda o: o.lc[j], ep=1.0e-14)

    one = side(0)
    two = side(1)
    s.common = np.minimum(one, two)

    def fit(j):
        return response(
            s,
            lambda o: o.p[j] * ((1 - k) * o.p[j].lo(o.pkap[j]) - k * o.log[j] + o.avg(s.common)),
            ep=1.0e-13,
        )

    return np.stack([fit(0), fit(1)], 1)


def fit_curve(s, hi, S, bp, mrg=True, clamp=True, skew=0):
    fit_log_terms(s)
    fit_tilt(s, S)
    a, b, cap = separation(s, hi)
    s.split = (a, b, cap)
    s.unitsep = np.array([t * U // (U + cap) - 1 for t in s.sep], object)
    if clamp:
        w0 = s.pieces[-1]
        for j in (0, 1):
            z = w0.v[j]
            vv = int(z.n(0)) / int(z.d(0))
            m = inp((1.0 / vv if j else 0.5) - 1.0e-9)
            s.wl[-6:, j] = m
            g = math.log(vv if j else 2.0) + 2.0e-8
            s.ll[-6:, j] = inp(g * m / U)
            s.lp[-6:, j] = ir(np.array(s.pair[-6:, j], float) * g / U + 2.0e-10)
            for x, y in [
                (F(1), w0.avg(s.wl[:, j]) * z),
                (w0.avg(s.lp[:, j]), w0.p[j] * w0.log[j]),
                (w0.avg(s.ll[:, j]), w0.avg(s.wl[:, j]) * w0.log[j]),
            ]:
                if not ge(x, y):
                    print("clamp bounds fail", j, float(vv), comp(x, y))
    s.skew = skew
    if mrg:
        s.merge = merges(s, bp, skew)
    else:
        s.merge = np.zeros_like(s.mass)
        s.dir = s.common = np.zeros_like(s.x)
    s.offm = offmatrix(s)
    w = np.ones(s.N)
    return SimpleNamespace(
        x=ff(s.x),
        u=ff(s.u),
        m=ff(s.w),
        sqr=ff(s.sq),
        sum=ff(s.x + s.u),
        one=w,
        p=ff(s.pair),
        mass=ff(s.mass),
        quad=ff(s.quartic),
        even=ff(s.sq + s.w),
        odd=ff(s.odd),
        sep=ff(s.unitsep),
        angle=ff(s.angle),
        wl=ff(s.wl),
        lp=ff(s.lp),
        ll=ff(s.ll),
        wh=np.ones((s.N, 2)),
        h=w,
        t=ff(s.f) / 2.0,
        hint=s,
    )


def odd_contrast(B, m, hi, k):
    s = B.hint
    r = s.r
    A = 3.0 / (r * (1.0 - r * r) * (m / r) ** 1.5)
    D = (B.u - r * B.x) * A
    if k == 0:
        return B.x / np.sqrt(m), np.zeros_like(B.x)
    if np.isinf(k):
        return D, np.zeros_like(D)
    w = B.m / hi
    W = 0.05 + 0.95 * w
    f = D * np.minimum(1.0, k / np.maximum(w, 1.0e-9))
    C = (f - D) ** 2 / W
    # use control point variant
    return f, C
