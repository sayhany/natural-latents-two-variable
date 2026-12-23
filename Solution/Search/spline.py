"""Rational control points for the two powers in Coordinates.lean.

Find knots by collocation at high precision, then construct integer
Bernstein coefficients for inspection by the Lean curve checker.
"""

import functools
import math
from fractions import Fraction
from math import gcd
from types import SimpleNamespace

import mpmath as mp
import numpy as np
import scipy.optimize as sop

mp.mp.dps = 62


def prod(v):
    return math.prod(v)


def gc(M):
    return functools.reduce(gcd, map(int, np.asarray(M).ravel()))


def coeffs(m, n):
    H = [1, 1, 2, 2, 1, 1]
    X = [-1, -1, 0, 0, 1, 1]
    V = [-1, 1, -2, 2, -1, 1]
    W = [1, -1, 0, 0, -1, 1]
    Y = [1, 1, -2, -2, 1, 1]
    Z = [-1, 1, 2, -2, -1, 1]
    return np.array([H, X, V, W, Y, Z], object).T


def bloom(m, n, ts):
    p = mp.mp.dps
    mp.mp.dps = max(p, 62)
    es = [0, m, n, m + n, 2 * n, 2 * n + m]
    c = [1 / mp.mpf(prod(a - b for b in es if a != b)) for a in es]

    def pt(t):
        A = []
        for i, x in enumerate(t):
            j = t[:i].count(x)
            if x is None:
                A.append([int(k == j) for k in range(6)])
            else:
                A.append(
                    [v * u**j * (mp.mpf(x.denominator) / x.numerator) ** u for u, v in zip(es, c)]
                )
        A.append([1, 1, 2, 2, 1, 1])
        return list(mp.lu_solve(mp.matrix(A), mp.eye(6)[:, 5]))

    return np.array([pt(ts[i : i + 5]) for i in range(len(ts) - 4)], object)


def geometry(m, n, ts, u, eps):
    C = coeffs(m, n)
    k = m + n
    pts = bloom(m, n, [ts[0]] * 5 + ts[1:-1] + [ts[-1]] * 5)
    z = (pts @ C).astype(float)
    B = pts.copy()
    if ts[-1] is not None:
        for i, d in [(0, 1), (-1, -1)]:
            for p in range(5):
                B[i + d * p] += eps * sum(pts[i + d * p] - pts[i + d * j] for j in range(p + 1, 6))
    else:
        for i in range(5):
            B[i] += eps * sum(pts[i] - pts[j] for j in range(i + 1, 6))
    # round coeffs on first 5, using last to normalize
    for i in range(len(B)):
        for j in range(5):
            B[i, j] = int(mp.nint(B[i, j] * u / k)) * k
        if ts[-1] is not None:
            B[i, 1] += u % k
        B[i, 5] = u - sum(B[i, :5] * C[:5, 0])
    Q = B @ C
    assert min(Q[:, 1]) >= -u and max(Q[:, 1]) <= u
    return B, Q, z


def power(p, q, j):
    return [math.comb(j, i) * p ** (j - i) * q**i for i in range(j + 1)]


def expanded(m, n, l, h):
    a, b = l.numerator, l.denominator
    c, d = (1, 0) if h is None else (h.numerator, h.denominator)
    k = m + 2 * n
    return np.array(
        [
            np.convolve(
                np.convolve(np.array(power(a, c, i), object), np.array(power(b, d, k - i), object)),
                np.array(power(b, d, max(0, 15 - k) if h is not None else 0), object),
            )
            for i in (0, m, n, m + n, 2 * n, k)
        ],
        object,
    ).T


def invM(A):
    n = len(A)
    prev = 1
    G = np.c_[A, np.eye(n, dtype=object)]
    for i in range(n):
        k = next(j for j in range(i, n) if G[j, i] != 0)
        if k != i:
            G[[i, k]] = G[[k, i]]
        r = G[i, :].copy()
        pv = r[i]
        G = (G * pv - G[:, i, None] * r[None, :]) // prev
        G[i, :] = r
        prev = pv
    return G[:, n:]


def verify(s, j, pert=1.0e-10, sc=10**13):
    m, n, ts, B = s.m, s.n, s.ts, s.B
    H = expanded(m, n, ts[j], ts[j + 1])
    L = B[j : j + 6]
    T = invM(L)
    D = (L @ T)[0, 0]
    if D < 0:
        T = -T
        D = -D
    T = T // gc(T)
    T = np.array([[int(z) for z in row] for row in T], object)
    G = H @ T
    C = G.sum(1)
    M = np.array(G / C[:, None], float)
    if M.min() < -1.0e-13 or (ts[-1] is not None and M.min() < pert):
        an = [i for i in [j - 1, j + 6] if 0 <= i < len(B)]
        if not an:
            raise ValueError((j, "tail", M.min(), M[:, 0]))
        D = (L @ T)[0, 0]
        K = np.c_[-B[an] @ T, D * np.eye(len(an), dtype=object)]
        R = np.array(K / D, float)
        Z = np.c_[M, np.zeros((len(M), len(an)))]
        A = np.einsum("ij,kl->ilkj", M, R).reshape(Z.size, -1)
        sz = max(-M.min(), pert)
        rr = sop.linprog(
            np.tile(M.mean(0), len(an)),
            A_ub=-A,
            b_ub=(Z - pert).ravel() / sz,
            bounds=[(-900000.0, 900000.0)] * (len(an) * 6),
            method="highs",
            options={"threads": 1},
        )
        if rr.x is None:
            raise ValueError((j, "lp", M.min(), Z, rr.message))
        U = np.array([[round(z * sz * sc) for z in y] for y in rr.x.reshape(len(an), 6)], object).T
        T = np.c_[T * sc * D, np.zeros((6, len(an)), object)] + (T @ U) @ K
        T = T // gc(T)
        idx = list(range(j, j + 6)) + an
        G = H @ T
        C = G.sum(1)
        assert G.min() >= 0, (j, M.min(), np.min(np.array(G / C[:, None], float)))
        M = np.array(G / C[:, None], float)
        s.change = max(s.change, sz, np.max(np.abs(sz * rr.x)))
    else:
        idx = list(range(j, j + 6))
    assert G.min() >= 0, (j, M.min())
    assert np.array_equal(G @ s.Q[idx], (H @ coeffs(m, n)) * ((T @ B[idx])[0, 0]))
    return SimpleNamespace(
        idx=idx,
        T=T,
        weights=M,
        ray=[ts[j], ts[j + 1]],
        bits=max(abs(int(x)).bit_length() for x in T.ravel()),
    )


def exact(m, n, kn, u=10**21, ep=2.0e-8, den=3300):
    ts = [
        Fraction(np.exp(2 * t / n)).limit_denominator(den) if np.isfinite(t) else None for t in kn
    ]
    B, Q, z = geometry(m, n, ts, u, mp.mpf(ep))
    s = SimpleNamespace(m=m, n=n, u=u, ts=ts, B=B, Q=Q, z=z, change=0.0)
    s.pieces = [verify(s, j) for j in range(len(ts) - 1)]
    return s
