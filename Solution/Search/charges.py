"""Lower bounds on the discount for each admissible clock test.

The tangent at ss covers the full unit interval. The receipt includes
both endpoint values of its affine minorant, as in CreditTicket.lean.
"""

import math
from types import SimpleNamespace

import numpy as np
import scipy.optimize as sop
from curve import U, ff, logfloor, step


def std(v):
    return (
        int(v)
        if isinstance(v, (int, np.integer)) and v > 1000
        else round(float(v) * 1e11) * U // 10**11
    )


def diff(v):
    return f"⟨{max(v, 0)}, {max(0, -v)}⟩"


def enc(*a):
    return "⟨" + ", ".join([str(x) for x in a]) + "⟩"


def steps(x, y=U):
    i = round(math.log(x / y) / step)
    return max(i, 0), max(-i, 0)


def check_power(A, z, d, b, i, j):
    w = math.exp((1 + A / U) * math.log(z / U))
    x = std(max(w * d / U * 1.00000002, 1.0e-10) + 3.0e-10)
    m, n = steps(x, d)
    t, u = steps(U, z)
    v = logfloor(x, d, m - n) * U + logfloor(U, z, t - u) * (U + A)
    z2 = (U - x - d + logfloor(d, b, i - j)) * U + logfloor(z, U, u - t) * (U + A)
    if min(v, z2) < 0:
        raise ValueError((v / U**2, z2 / U**2, A / U, z / U, d / U, b / U, x / U))
    return enc(x, m, n, t, u)


def make_ticket(a, t, c, fee, r, n=36, l=0.036, h=None, code=True):
    n = max(n, 56)
    A, t, c, fee, r, l = map(int, map(std, (a, t, c, fee, r, l)))
    A -= U
    rate, factor = (438, 11095) if 2 * fee >= 3 * U else (365, 10000)
    h = std(h) if h else math.ceil(0.001 * rate * U / fee * 1.0e10) * (U // 10**10)
    assert 1000 * h * fee >= rate * U * U, (h / U, fee / U)
    assert 4.0e6 * fee * r <= 4990005 * (U + A) * U
    edges = [l] + [l + round((r - l) * ((i / n) ** 0.62)) for i in range(1, n)] + [r]
    w = ff(np.array(edges, object))
    z = (w[1:] + w[:-1]) * 0.5
    alpha = 1 + A / U
    D = 1.0 / (1.0 + z**alpha + 2.0 * z / ((alpha - 1) * (z + h / U)))
    # Choose tangents to the reciprocal at the midpoints.
    k2 = (alpha - 1) / (2 * (2 * alpha - 1))
    k3 = (alpha - 1) / (6 * (3 * alpha - 1))
    for _ in range(6):
        v = D - k2 * D**2 + k3 * D**3
        deriv = 1 - 2 * k2 * D + 3 * k3 * D**2
        D = 1 / (1 + z**alpha + 2 * z * deriv / ((alpha - 1) * (z + h / U) + v * z))
    ds = np.array([std(x) for x in D], object)
    B = D * (np.array([w[1:] ** alpha, w[:-1] ** alpha]))
    b = np.min(B * np.exp(1.0 - B - D), 0)
    bs = np.array(
        [std(max(0.00000000003, x * (1.0 - 6.0e-8) - 3.0e-10)) for x in b], object
    )
    v = 1.0 + (D - k2 * D**2 + k3 * D**3) / (alpha - 1)

    # Upper bound on the numerator before the clock discount, and
    # a certified lower bound on the return rate per unit numerator.
    den = 6 * U**3 - 6 * ds * U**2 + 3 * ds**2 * U - ds**3
    ps = (6 * bs * U**3 + den - 1) // den
    rates = (U**2 * (4 * A + 2 * U) - ps * U * A) // (A * (4 * A + 2 * U))
    pp, rr = ff(ps), ff(rates)
    m = 1 + h / U
    amount = (1 - pp) * rr * (2 * m + pp * rr) / (m + pp * rr) ** 2
    # (1-g/m)^(-2) - 1 <= amount, with directed rounding.
    cuts = np.array(
        [
            std(max(0.0, min(1.0, x - 3.0e-10)))
            for x in m * (1.0 - 1 / np.sqrt(1 + amount))
        ],
        object,
    )
    shift = 1.0 - ff(cuts)
    if code:
        for p, k, g in zip(ps, rates, cuts):
            M, pK, y = (U + h) * U, p * k, g * U
            assert (
                0 <= p <= U
                and k > 0
                and 0 <= g <= U
                and y * (2 * M - y) * (M + pK) ** 2
                <= (U - p) * k * (2 * M + pK) * (M - y) ** 2
            )

    def val(x, der=False):
        y = h / U + x * shift + (1 - x) * v * w[:-1]
        q = h / U + x * shift + (1 - x) * v * w[1:]
        k = (factor / 10000) * 0.9999 * ff(bs) * np.diff(w) / (y * q)
        if der:
            return t / U - np.sum(
                k * ((shift - v * w[:-1]) / y + (shift - v * w[1:]) / q)
            )
        return k.sum() + t / U * x

    if val(1.0, True) <= 0.0:
        ss = U
    elif val(0.0, True) >= 0.0:
        ss = 0
    else:
        ss = std(sop.brentq(lambda x: val(x, True), 0.0, 1.0))
    if not code:
        return val(ss / U)

    def width(x, z, d, g):
        den = 6 * (3 * A + 2 * U) * U**2
        adjust = d + (d**3 * A + den - 1) // den - (d**2 * A) // (2 * (2 * A + U) * U)
        return (x * (U - g) + h * U) * A + (A + adjust) * (U - x) * z

    G = [0, 0]
    certs = []
    for lo, hi, d, b, P, K, g in zip(edges, edges[1:], ds, bs, ps, rates, cuts):
        p = width(ss, lo, d, g)
        q = width(ss, hi, d, g)

        def plane(x, lo=lo, hi=hi, b=b, d=d, p=p, q=q):
            u = 3 * p * q - width(x, lo, d, g) * q - width(x, hi, d, g) * p
            return (
                u
                * (9999 * b * (hi - lo) * (U * U * A) ** 2)
                // (10000 * U * (p * q) ** 2)
            )

        i, j = steps(d, b)
        y = plane(0)
        e = plane(U)
        G[0] += y
        G[1] += e
        certs.append(
            enc(
                hi,
                d,
                b,
                diff(y),
                diff(e),
                i,
                j,
                check_power(A, lo, d, b, i, j),
                check_power(A, hi, d, b, i, j),
                enc(P, K, g),
            )
        )
    gain = min(factor * G[0] // 10000, factor * G[1] // 10000 + t)
    assert gain > 0
    j = steps(10 * c + 9 * gain, 10 * c)[0]
    slope = logfloor(10 * c + 9 * gain, 10 * c, j) * 10 * c // (9 * gain)
    ticket = enc(l, r, fee, gain, slope)
    rec = enc(h, ss, j, "[\n  " + ",\n  ".join(certs) + "]")
    return SimpleNamespace(
        a=A,
        t=t,
        c=c,
        gain=gain,
        fee=fee,
        slope=slope,
        left=l,
        right=r,
        h=h,
        s=ss,
        ticket=ticket,
        rec=rec,
    )
