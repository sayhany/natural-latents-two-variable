"""Outward bounds on the leading coefficient in the finite-row problem."""

from calculus import *
from prove import center

m, l, r, u, v, a, b, p, f, g = [t + R(0, R(1) / 2**86) for t in center[:10]]
c = R("1.8187821830137466874416", R("1.01e-22"))
co = coeffs(p, f, g)


def val(x, y):
    t = root(x, co)
    z = 2 * y - 1 - 2 * c
    return (
        z * h(x) - 3 * c * x * t.log() + c * poly(co, t).log(),
        z * dh(x) - 3 * c * t.log(),
    )


def tangent(y):
    z, d = val(l, y)
    return val(a, y)[0] - z - (a - l) * d


Y = tangent(0) / (tangent(0) - tangent(1))
z, d = val(l, Y)
L = z - l * d


def field(x):
    t = root(x, co)
    variance = (
        sum(
            (i - j) ** 2 * co[i] * co[j] * t ** (i + j)
            for i in range(4)
            for j in range(i + 1, 4)
        )
        / poly(co, t) ** 2
    )
    k = (1 + 2 * c - 2 * Y) / (x * (1 - x)) - 9 * c / variance
    g, d = val(x, Y)
    Wp = (g - x * d - L) / (-2 * (1 - x).log())
    Wpp = (k + 2 * Wp / (x * (1 - x))) / (x * dell(x) ** 2)
    z = ell(x).exp()
    q = (1 + 2 * m * z - (1 + 4 * m * (1 - m) * z).sqrt()) / (2 * (1 + z))
    v = 1 / q - 1 / (1 - q) + 2 / (m - q)
    assert base(Wpp) > 0 and base(v) > 0
    return ((Wpp / v).log() / 3).exp() * (-dell(x))


def integrate(n):
    rad = (b - a) / (2 * n)
    total = R(0)
    for j in range(n):
        x = a + (2 * j + 1) * rad
        y = field(S([x, R(1)]))
        z = field(S([x + R(0, rad), R(1)]))
        assert y.prec >= ctx.cap and z.prec >= ctx.cap and ctx.cap % 2 == 1
        for i in range(0, ctx.cap, 2):
            total += 2 * (y if i < ctx.cap - 1 else z)[i] * rad ** (i + 1) / (i + 1)
    return total**3 / (24 * h(m) / (2 * c))


if __name__ == "__main__":
    y = integrate(48)
    print(y.str(22))
    assert R("2.6882533244648523e-8") < y < R("2.6882533244648524e-8")
