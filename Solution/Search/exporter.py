"""Round a candidate into the integer tables in a Widths proof file.

This emits only declarations from K through the final bridge. The
surrounding proofs in the repository check these tables with Lean.
"""

import math
from fractions import Fraction

import charges as price
import numpy as np
from curve import U, inp, ir, step
from discount import round_down


def dd(k):
    k = int(k)
    return (k, 0) if k >= 0 else (0, -k)


def vec(*xs):
    return xs


def lean(value):
    """Print the small records and lists that stay readable in Lean."""
    if isinstance(value, tuple):
        return "⟨" + ",".join(map(lean, value)) + "⟩"
    if isinstance(value, list):
        return "[" + ",\n  ".join(map(lean, value)) + "]"
    return str(value)


def dvec(*xs):
    return vec(*(dd(x) for x in xs))


def dtr(t):
    return math.ceil(t * 10**11) * U // 10**11


# Match PackedMatrix.tokens. A list begins with its length. The Lean type
# of a record already specifies its fields, so tuples need no delimiter.
DIGITS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz@_"


def encode_nat(t):
    assert int(t) == t and t >= 0
    t = int(t)
    k = (t.bit_length() + 5) // 6
    assert k < 4096
    prefix = DIGITS[k] if k < 63 else "_" + DIGITS[k >> 6] + DIGITS[k & 63]
    return prefix + "".join(DIGITS[(t >> (6 * j)) & 63] for j in reversed(range(k)))


def encode(value):
    if isinstance(value, (tuple, list)):
        prefix = encode_nat(len(value)) if isinstance(value, list) else ""
        return prefix + "".join(map(encode, value))
    return encode_nat(value)


def packed(kind, data):
    s = encode(data)
    rows = (s[i:i + 120] for i in range(0, len(s), 120))
    return kind + '% "~\n' + "\n".join(rows) + '"'


def table(name, ty, values):
    return [f"def {name} : ℕ → {ty} := " + packed("column", values)]


def face(z, i, j):
    return dvec(z.pair[i, j], z.mass[i, j], z.wl[i, j], z.lp[i, j], z.ll[i, j])


def knot(z, i):
    p = dvec(z.x[i], z.u[i], z.w[i], z.sq[i], z.quartic[i], z.odd[i])
    return vec(
        p,
        face(z, i, 0),
        face(z, i, 1),
        dd(z.angle[i]),
        dd(z.unitsep[i]),
        dd(z.bonus[i]),
        dvec(z.f[i], z.e[i]),
        dd(z.merge[i, 0]),
        dd(z.merge[i, 1]),
        dd(z.dir[i]),
        dd(z.common[i]),
    )


def slope(s):
    X = s.params[0]
    a = Fraction(X[4]).limit_denominator(10**8)
    b = s.a1.hint.p
    return (3 * a - 1 - 2 * b) / (6 * a * (1 + b))


def site(s):
    z = s.a1.hint
    X, bp, _, fac, hh, amt = s.params
    la, c, delta, gamma, a = X
    amin = price.std(a - 1.0)
    den = z.pieces[-1].edge[0]
    R = vec(den.numerator, den.denominator)
    pitch = vec(R, dd(z.H * U), dd(z.A), dd(z.B))
    nt = Fraction(bp).limit_denominator(70)
    k = nt.numerator + nt.denominator
    l = k + nt.numerator
    form = vec(
        z.m,
        z.n,
        pitch,
        vec(*(dd(k) for k in z.split), dd(z.patch_share), patch_lean(z.pc)),
        "true" if "mix" in s.ids else "false",
        k,
        l,
        100 + z.skew,
    )
    frac = slope(s)
    ns = frac * z.n
    kt = math.ceil(ns)
    rem = kt - ns
    G = vec(vec(kt, rem.numerator, rem.denominator), getattr(z, "loss", U // 1000), amin)
    rate = vec(
        dd(price.std(la + c - delta)),
        dd(price.std(delta)),
        price.std(c),
        dd(price.std(hh)),
        dd(price.std(1.5 * a * fac)),
        dd(price.std(gamma)),
        dd(dtr(amt + 2.0e-9)),
    )
    lines = table("K", "Knot", [knot(z, i) for i in range(z.N)])
    lines += ["def F : Site ℕ := " + lean((form, "K", G, rate, frac.numerator, frac.denominator))]
    return lines


def rows(s):
    d = s.ids
    X = s.block.x
    m = s.m
    w = price.std(s.opts["mLo"])

    def v(tag, j, i):
        return float(X[d[tag + str(j)][i]])

    def mu(x):
        return round(U * U * x)

    def base(j, i):
        W = mu(v("U", j, i) / m)
        return dvec(
            mu(v("A", j, i)),
            mu(v("B", j, i) / math.sqrt(m)),
            mu(v("Z", j, i) / math.sqrt(m) + 5.0e-12),
            mu(v("M", j, i) / math.sqrt(m)),
            W,
            (w * W) // U + 1,
        )

    def policy(i):
        return vec(base(0, i), base(1, i), *[dd(mu(X[d[k][i]])) for k in ["K", "O", "T"]])

    return [policy(i) for i in range(s.n)]


def edge(s, tag="E", bid=None):
    z = s.a1.hint
    X = s.block.x
    l = table(tag + "P", "Policy", rows(s))
    W = price.std(s.opts["mLo"])
    cv = X[s.ids["cov0"]].item() / (s.m / s.rho) ** 2
    v = inp(cv) // z.n
    co = dvec(v * z.n, v * (z.n - z.m))
    con = []
    for i, (k, u, F0, G0) in enumerate(s.con):
        center, data = noise(s, k, u, F0, G0)
        name = tag + "D" + str(i)
        l += table(name, "ContrastAt", data)
        con.append(vec(center, name))
    share = max(0, inp(X[s.ids["mix"]].item() * (2 * s.params[1] + 1.0))) if "mix" in s.ids else 0
    fee = vec(co, con, tag + "P", dd(W), share)
    if bid is None:
        assert not hasattr(s, "rids")
        bid = "⟨⟨fun _ => 0,fun _ => 0⟩,[]⟩"
    l += ["def " + tag + " : Edge ℕ := " + lean((fee, bid))]
    return l


def pack(s, T, B):
    """Encode both signs, row by row in the upper triangle.

    Three signed coefficients use base B*T and four logarithm
    arguments carry 13 extra bits apiece. See PackedMatrix.decode.
    """
    X = s.block.x
    r = X[s.cross] / np.maximum(s.a, 1.0e-200)
    r[s.a <= 0] = 1.0
    e = X[s.E] / s.c
    w = X[s.uvr] / s.wt
    top = B * T
    Q = top * 8192

    def pivot(x):
        q = round(T * x)
        assert 0 < q < top, x
        k = round(math.log(q / T) / step)
        assert abs(k) < 4096
        return 8192 * q + k + 4096

    def pair(j):
        h = list(map(pivot, [*r[:, j], e[j]]))
        u = [round(T * k) + top // 2 for k in w[:, j]]
        assert min(u) >= 0 and max(u) < top
        z = u[0] + top * (u[1] + top * u[2])
        for k in h[::-1]:
            z = z * Q + k
        return z

    ll = []
    j = 0
    for i in range(s.n):
        row = []
        for k in range(i, s.n):
            assert s.rid[j] == 2 * (i * s.n + k)
            row.append(vec(pair(j), pair(j + 1)))
            j += 2
        ll.append(row)
    assert j == s.nc
    return ll


def noise(s, k, u, F0, G0):
    L = math.sqrt(s.block.x[u].item())
    m = s.m
    r = s.rho
    hi = s.truehi
    A = 3.0 * L / (r * (1 - r * r) * (m / r) ** 1.5)
    a, b = (-r * A, A) if k != 0 else (L / math.sqrt(m), 0.0)
    c, d = 0.05, 0.95 / hi
    a, b, c, d = inp(a), inp(b), inp(c) - 10**13, inp(d)
    center = dvec(a, b, c, d)
    p = s.a1.hint
    f = ir(F0 * L)
    v = f * U - a * p.x - b * p.u
    w = c * U + d * p.w
    assert min(w) > 0, min(w) / U**2
    g = np.array([t**2 // (j * U) + 1 for t, j in zip(v, w)], object)
    return center, [dvec(x, y) for x, y in zip(f, g)]


def patch_lean(v):
    return dvec(0, *v[:3]), dvec(*v[3:7]), dvec(*v[7:11]), dd(v[11])


def active_bids(s, tol=1.0e-5):
    x = s.block.x
    weights = {}
    for u, j, i, t, r, f, g in s.rids:
        for kk in np.flatnonzero(x[u] > tol):
            tag = (r[kk], f[kk])
            weights.setdefault(tag, []).append((x[u[kk]], j, i, t, g[kk]))
    return weights


def merged(s, tol=0.0, hi=None, ratio=1.0):
    z = s.a1.hint
    X = s.params[0]
    a = X[-1]
    c = X[1]
    opt, Q = z.curves
    tags = active_bids(s, tol)
    G = z.pair
    WW = G * 0
    out = {}
    for tag, ar in tags.items():
        r, f = tag
        W = G * 0
        V = G * 0
        g = price.make_ticket(a, s.tol0, c, f, r, n=42)
        for x, j, i, t, value in ar:
            assert abs(0.9 * g.gain / U - value) < 1.0e-9
            _, T, P = opt[j][i]
            w = round(x * ratio * 1.0e13)
            W[:, j] += T * w // 10**13
            V[:, j] += P * w // 10**13
        for j in range(2):
            V[:, j] = round_down(z, (True, 1 - 2 * j), W[:, j], V[:, j])
        out[tag] = (g, W, V)
        WW += W
    if np.min(z.wl - WW) < 0:
        assert ratio > 0.99
        return merged(s, tol, hi, ratio * 0.999998)
    return Q, out


def twotable(name, v):
    # The reader takes the true value before the false value.
    p = table(name + "vals", "Bool → ℕ", [(b, a) for a, b in v])
    p += [f"def {name} (i : Index ℕ) : ℕ := {name}vals i.2 i.1"]
    return p


def offers(s, tag="E", **kw):
    if not hasattr(s, "rids"):
        return edge(s, tag)
    z = s.a1.hint
    Q, d = merged(s, **kw)
    items = []
    lines = twotable(tag + "q", Q)
    for k, (key, (g, W, V)) in enumerate(d.items()):
        p = tag + str(k)
        lines += twotable(p + "w", W) + twotable(p + "v", V)
        lines += [f"def {p}t : Credit.Ticket := " + g.ticket]
        items.append(vec(p + "t", p + "w", p + "v"))

    R = vec("(fun i => (Outline.directed K i).left.p.lo)", tag + "q")
    assert z.pair.min() >= 0
    return lines + edge(s, tag, vec(R, items))


def piece(s, k, bits=1.9):
    z = s.a1.hint
    o = z.pieces[k]
    l, h = o.edge
    a = max(l.denominator, l.numerator, h.denominator if h else 1, h.numerator if h else 1)
    r = vec(l.numerator, l.denominator, h.numerator if h else 1, h.denominator if h else 0)
    u = z.m + 2 * z.n
    t = u * math.log2(a * 2) + o.Q.bits
    digits = math.ceil(bits * (t * 4 + 850))
    deg = max(15, u)
    if hasattr(o, "pkap"):
        digits = max(digits, 7200)
    g = vec(digits, deg * 6 + 7)
    ws = [(i, dvec(*w)) for i, w in zip(o.idx, o.Q.T.T)]
    mv = (
        vec(*[vec(*x) for x in [*o.pkap, *o.ap[0], *o.ap[1]]])
        if hasattr(o, "pkap")
        else vec(*[vec(0, 0, 0)] * 6)
    )
    marks = vec(*[vec(*x) for x in [*o.pv, o.pa, o.load, o.high]], mv)

    def st(sign):
        if hasattr(z, "spec"):
            return vec(*[vec(*z.spec[c, sign][k][0]) for c in [True, False]])
        return vec(vec(*[0] * 6), vec(*[0] * 6))

    return vec(r, g, o.extra, ws, marks, st(1), st(-1))


def link(sl, y, power=1.46):
    s, t = sl
    m = s.m
    l = s.opts["mLo"]
    h = t.opts["mLo"]
    k = (h / l) ** power
    t0, tl, th = y[-3:]
    a = (l * tl - h * th) / m**2
    b = (th - tl) / m**2
    z = vec(inp(k), *(dd(round(x * U**2)) for x in [a - 1.0e-14, b, t0 / m]))
    return z


def witnesses(sl, y, k, T, B, tolerance=0.0):
    z = sl[0].a1.hint
    K = sl[0].n
    parts = site(sl[0])
    parts += [
        "def points := List.range " + str(K),
        f"def keep (i : ℕ) := i.ble {K - 1}",
        "def prc : Precision := " + lean((T, B * T)),
    ]
    for i, t in enumerate(sl):
        # A negligible weight may be omitted. The remaining offers must
        # still pass every base, anchor and matrix check in Lean.
        parts += offers(t, f"A{i}x", tol=tolerance)
        data = packed("table", pack(t, T, B))
        parts += [f"def M{i} : List (List Site.Double) := " + data]
    rays = [piece(sl[0], i) for i in range(len(z.pieces))]
    parts += ["def rays : List (Piece ℕ) := " + packed("table", rays)]
    parts += [
        f"def G{i} : Bridge := " + lean(link(sl[i : i + 2], y[: len(y) - 3 * i], k))
        for i in range(len(sl) - 1)
    ]
    return "\n".join("noncomputable " + part for part in parts)
