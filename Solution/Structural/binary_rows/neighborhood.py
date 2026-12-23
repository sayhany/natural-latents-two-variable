"""Uniform sharp comparison near the binary optimum. See neighborhood.md."""

from calculus import *
from calculus import base as constant_term
from prove import center
from taylor import TM, tmroot, sym


def col(x):
    return Matrix([[v] for v in x])


def vals(x):
    return [r[0] for r in x.tolist()]


def deriv(eq):
    return Matrix([f.d[1:7] for f in eq])


def cost(r, A):
    # Equivalent Hessian calculation in log(t), using a sum of squares for the variance.
    t = root(r.v, [x.v for x in A])
    v = poly(A, t)
    y = 2 * h(r) + 3 * r * t.log() - v.log()
    H = 3 * r * v.v - sum((i - 3 * r.v) * a * t**i for i, a in enumerate(A))
    den = sum(
        (i - j) ** 2 * A[i].v * A[j].v * t ** (i + j)
        for i in range(4)
        for j in range(i + 1, 4)
    )
    assert constant_term(den) > 0
    a = [x / den for x in H.d]
    hess = [[x + u * v for x, v in zip(row, H.d)] for row, u in zip(y.h, a)]
    return Jet(y.v, y.d, hess)


def eye(n):
    return Matrix([[int(i == j) for j in range(n)] for i in range(n)])


def domain(x, v, d):
    return [a + sym(d) * b for a, b in zip(x, v)]


def rho(m, r):
    # Equivalent density formula that avoids a small difference.
    E = ell(r).exp()
    D = ((1 + 4 * m * (1 - m) * E).sqrt() + 2 * m - 1) / (2 * (1 + E))
    p = m - D
    return -dell(r) / r * D / ((1 / p - 1 / (1 - p)) * D + 2)


def rings(m, r, t, u, v, a, b):
    p1 = v * t
    p0 = m - r * u
    return [
        2 * v * h(t) - phi(m, p1),
        2 * u * h(r) - h(m) + phi(m, p0),
        G(m, p1, v - p1),
        ell(b) - dphi(m, p1),
        ell(a) - dphi(m, p0),
    ]


def dens(m, a, b, n):
    for j in range(n):
        t = R(j).union(R(j + 1)) / n
        r = a + (b - a) * t
        yield r, (b - a) * rho(m, r) / n


def cons(x, n):
    m, _, _, w0, w1, a, b = x[:7]
    return rings(*x[:7]) + [w0 + w1 - 1 + sum(v for _, v in dens(m, a, b, n))]


def top(x, C, c, lam, n):
    m, r, t, u, v, a, b = x[:7]
    co = coeffs(*C)
    L = h(m) * (c + R(1) / 2) - c * (u * cost(r, co) + v * cost(t, co))
    L = L + sum(A * B for A, B in zip(lam, rings(*x[:7]))) + lam[-1] * (u + v - 1)
    return L + sum(w * (lam[-1] - c * cost(j, co)) for j, w in dens(m, a, b, n))


# Initial data: tangent, half acceleration, preconditioner and Lagrangian.
def baseinfo(n=12):
    ctx.cap = 13
    xt = [y + sym(R(1) / 2**86) for y in center]
    U, g = obj(xt, n)
    c = 1 / (2 * (U.v - 1))
    m = xt[0]
    lam = [-c * h(m) * t for t in xt[N:]]
    Z = deriv(g)
    P = Z.mid().inv().mid()
    slope = vals(-Z.inv() * col([q.d[0] for q in g]))
    d = [R(1)] + slope
    D = col(d + [R(0)] * 3)
    curv = vals(
        -Z.inv() * col([(D.transpose() * Matrix(q.h) * D)[0, 0] / 2 for q in g])
    )
    L = (U - U.v) * (-c * h(basis(0, m))) + sum(t * q for t, q in zip(lam, g))
    return xt[:7], d, curv, Z, P, L, xt[7:10], c, lam


def norm(A):
    return max(sum(abs(y).upper() for y in l) for l in A.tolist())


def ser(x, y):
    return [S([a, b]) for a, b in zip(x, y)]


def val(z, k):
    if isinstance(z, S):
        assert z.prec > k
        return z[k]
    return R(0) if k else z


def check(base, delta, B, n=16, order=4):
    x, d, e, Z, P, L, C, c, lam = base
    D = R(delta)
    ctx.cap = order + 1
    y = [R(1)] + [i + sym(D * B) for i in d[1:]]
    box = domain(x, y, D)

    def consv(x, d):
        return cons(ser(x, d), n)

    co = consv(x, d)
    rem = consv(domain(x, d, D), d)
    rr = [
        sum(sym(D ** (j - 2)) * val(v, j) for j in range(3, order))
        + sym(D ** (order - 2)) * val(w, order)
        for v, w in zip(co, rem)
    ]
    # correct curvature term is -P*F''(0)/2
    rr = [a + b for a, b in zip(vals((-P) * col(rr)), vals((P * Z) * col(e)))]

    def mat(x):
        g = cons([basis(i, t) for i, t in enumerate(ser(x, y))], n)
        return [
            deriv([t.map(lambda z: val(z, k)) for t in g]) for k in range(order + 1)
        ]

    U = mat(x)
    V = mat(box)
    K = eye(6) - P * Z
    for j in range(1, order + 1):
        K += (P * (V[j] if j == order else U[j])) * sym(D**j)
    assert norm(K) < 1
    test = max(abs(z).upper() for z in rr) + norm(K) * B
    print("constraint contraction", norm(K).str(6), "image radius factor", test.str(7))
    assert test < B
    return y, box


def proj(y, l):
    Y = Matrix(
        [[i] + [R(0)] * 3 for i in y]
        + [[R(0)] + [R(int(i == j)) for j in range(3)] for i in range(3)]
    )
    return Y.transpose() * Matrix(l.h) * Y


def getjet(X, y):
    x = []
    for i, q in enumerate(X):
        if i < 7:
            a = basis(0, q)
            a.d[0] = y[i]
        else:
            a = basis(i - 6, q)
        x.append(a)
    return x


def hessian_check(base, y, D, w, n=10):
    x, d, e, Z, P, L, C, c, lam = base
    t = domain(x, y, D)
    U = proj(y, L)

    def compute(t):
        w0 = getjet(t, y)
        return top(w0, w0[7:10], c, lam, n)

    ctx.cap = 2

    def trim(b):
        return Matrix([z[:4] for z in b.h[:4]])

    H = U
    for k in range(4):
        B = compute(
            ser(t, [u * (k == 0) for u in y])
            + [
                S([i + sym(q), R(int(k == j + 1))])
                for j, (i, q) in enumerate(zip(C, w))
            ]
        )
        H += trim(B.map(lambda t: val(t, 1))) * sym(([D] + w)[k])
    # Symmetrize the midpoint before testing negative definiteness.
    T = ((U.mid() + U.mid().transpose()) / 2).mid()
    assert all(v == 0 for r in (T - T.transpose()).tolist() for v in r)
    for j in range(1, 5):
        assert Matrix([row[:j] for row in (-T).tolist()[:j]]).det() > 0
    P = T.inv().mid()
    Q = eye(4) - P * H
    assert norm(Q) < 1 and norm(eye(4) - P * T) < 1
    print("Hessian test", norm(Q).str(6))
    return H


# Section 3 of README, with the exact sign patterns in (7).
def margins(x, c):
    m, l, r, wl, wr, a, b, pi, f, g = x
    co = coeffs(pi, f, g)
    p1 = r * wr
    p0 = m - wl * l
    q1 = (1 - r) * wr
    q0 = 1 - m - wl * (1 - l)
    u, v = dh(wr) - 2 * dh(p1 / m), dh(wr) - 2 * dh(q1 / (1 - m))

    def val(t, y=0):
        z = tmroot(t, co)
        A = 2 * y - 1 - 2 * c
        return (
            A * h(t) - 3 * c * t * z.log() + c * poly(co, z).log(),
            A * dh(t) - 3 * c * z.log(),
        )

    def meet(y):
        s, d = val(l, y)
        return val(a, y)[0] - s - (a - l) * d

    Ly = meet(0) / (meet(0) - meet(1))
    gl, nu = val(l, Ly)
    ell0 = gl - nu * l

    def w(t):
        j, d = val(t, Ly)
        return (j - ell0) / t - nu, (j - t * d - ell0) / (-2 * (1 - t).log())

    _, da = w(a)
    Fb, db = w(b)
    Fr, dr = w(r)
    Lx = (Fr - Fb - (ell(r) - ell(b)) * dr) / (
        u + (1 - r) * v / r + (ell(r) - ell(b)) * v / (r * r * dell(r))
    )
    Ls = -dr - Lx * v / (r * r * dell(r))
    out = [
        Lx,
        Ly,
        1 - Ly - Lx - Ls,
        -da,
        da - db,
        Ls + db,
        -b * u - (1 - b) * v,
        ell(b) - u,
        r * u + (1 - r) * v,
        ell(1 - r) + v,
    ]

    def curvature(y, sg):
        a = [
            (1 + 2 * c - 2 * y)
            * sum(
                (j - i) ** 2 * co[i] * co[j]
                for i in range(4)
                for j in range(i + 1, 4)
                if i + j == k
            )
            - c
            * sum(
                i * (3 - j) * co[i] * co[j]
                for i in range(4)
                for j in range(4)
                if i + j == k
            )
            for k in range(1, 6)
        ]
        out.extend([i * (1 if s == "+" else -1) for i, s in zip(a, sg)])

        def sign(t):
            z = tmroot(t, co)
            return sum(aa * z**k for k, aa in enumerate(a))

        return sign

    t0 = R(".304") + 0 * m
    t1 = R(".73") + 0 * m
    s = curvature(Ly, "-+++-")
    out.extend([-s(l), s(a)])
    s = curvature(Ly + Ls, "--++-")
    out.extend([s(a), s(t1), -s(r)])
    s = curvature(Ly + Ls + Lx, "--+--")
    out.extend([s(t0), s(t1)])
    for t, targets in [
        (t0, [R(0), t0 * u - 2 * h(t0)]),
        (t1, [t1 * u - 2 * h(t1), t1 * u + (1 - t1) * v]),
    ]:
        gap = t * (Fb + (ell(b) - ell(t)) * Ls - w(t)[0])
        out.extend([gap + Lx * delta for delta in targets])
    return out


def tcheck(base, D, w, B=35):
    x, d, e, Z, P, L, C, c, lam = base
    X = [TM.var(a, 0, D * b) for a, b in zip(x, d)]
    for i in range(1, 7):
        X[i] += TM.var(0, i + 3, B * D**2)
    X += [TM.var(a, i + 1, q) for i, (a, q) in enumerate(zip(C, w))]
    M = margins(X, c)
    assert all(v.box() > 0 for v in M)
    print(
        "dual inequalities",
        len(M),
        "min margin",
        min(v.box().lower() for v in M).str(7),
    )
    return M


if __name__ == "__main__":
    base = baseinfo(24)
    x, d, e, Z, P, L, C, c, lam = base
    D = R("0.0000181")
    w = [R("0.00001")] * 3
    # Exact center is in the box certified by prove.py
    for i, n in enumerate([467394845, 103723998, 96218031]):
        assert abs(C[i] - R(n) / 10**9) < R(1) / 10**9
    a, f, g = C
    assert abs(1 - f - g) * w[0] + w[1] < D
    y, X = check(base, D, 35, n=8, order=4)
    m, l, r, u, v, a, b = X
    assert 0 < l < a < b < R(".304") < R(".73") < r < 1
    assert 0 < m < 1 and 0 < u < 1 and 0 < v < 1
    assert 0 < r * v < m and 0 < m - l * u < m and 0 < (1 - r) * v < 1 - m
    H = hessian_check(base, y, D, w, 8)
    tcheck(base, D, w)
    print("PASS")
