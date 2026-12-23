"""Second-order Taylor enclosures in independent variables of absolute value <=1.
The first four variables have weight one. The others have weight two.
The scalar e bounds all discarded terms in absolute value.
"""

from calculus import R, root, poly, dp


def sym(q):
    return R(0, R(q))


def add(d, k, t):
    d[k] = d.get(k, R(0)) + t


def weight(i):
    return len(i) + sum(j >= 4 for j in i)


class TM:
    __slots__ = ("x", "a", "e")
    order = 2

    def __init__(self, x, a=None, e=R(0)):
        self.x = R(x)
        self.a = {} if a is None else a
        self.e = e

    @classmethod
    def var(cls, x, i, d):
        return TM(x, {(i,): d})

    def perm(self):
        return sum(map(abs, self.a.values()), R(0))

    def rad(self):
        return self.e + self.perm()

    def box(self):
        return self.x + sym(self.rad())

    def __neg__(self):
        return TM(-self.x, {i: -a for i, a in self.a.items()}, self.e)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return -self + o

    def __add__(self, o):
        if not isinstance(o, TM):
            return TM(self.x + o, self.a, self.e)
        c = dict(self.a)
        for k, v in o.a.items():
            add(c, k, v)
        return TM(self.x + o.x, c, self.e + o.e)

    __radd__ = __add__

    def __mul__(self, o):
        if not isinstance(o, TM):
            return TM(
                self.x * o, {i: a * o for i, a in self.a.items()}, self.e * abs(o)
            )
        b = {i: a * o.x for i, a in self.a.items()}
        for k, v in o.a.items():
            add(b, k, v * self.x)
        e = self.e * (abs(o.x) + o.rad()) + o.e * (abs(self.x) + self.perm())
        for i, x in self.a.items():
            for j, y in o.a.items():
                w = i + j
                if weight(w) <= self.order:
                    add(b, tuple(sorted(w)), x * y)
                else:
                    e += abs(x * y)
        return TM(self.x * o.x, b, e)

    __rmul__ = __mul__

    def __truediv__(self, o):
        return self * o.inv() if isinstance(o, TM) else self * (1 / R(o))

    def __rtruediv__(self, o):
        return self.inv() * o

    def analytic(self, v, c):
        d = TM(0, self.a, self.e) / self.x
        r = d.rad()
        assert r < 1
        b = TM(c(self.order))
        for k in range(self.order - 1, 0, -1):
            b = b * d + c(k)
        a = b * d + v
        a.e += r ** (self.order + 1) / (1 - r)
        return a

    def inv(self):
        return self.analytic(R(1), lambda k: R((-1) ** k)) / self.x

    def log(self):
        return self.analytic(self.x.log(), lambda k: R((-1) ** (k - 1)) / k)

    def __pow__(self, p):
        if isinstance(p, int) and p >= 0:
            y = TM(1)
            for _ in range(p):
                y = y * self
            return y
        assert 0 < p < 1

        def binom(k):
            u = R(1)
            for j in range(k):
                u *= (p - j) / (j + 1)
            return u

        return self.analytic(R(1), binom) * (self.x**p)


def tmroot(r, co):
    # Newton is only for choosing a trial polynomial. The mean value theorem
    # and a fresh residual evaluation certify its error independently.
    if not isinstance(r, TM):
        r = TM(r)
    t = TM(root(r.x, [b.x for b in co]))
    c = [(i - 3 * r) * a for i, a in enumerate(co)]
    c0 = [v.box() for v in c]
    for _ in range(3):
        t = t - poly(c, t) / dp(c, t)
        t.e = R(0)
    T = root(r.box(), [b.box() for b in co])
    d = dp(c0, T.union(t.box()))
    assert d > 0
    t.e = abs(poly(c, t).box() / d)
    return t
