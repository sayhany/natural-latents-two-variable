"""Verify the composition obstruction on a rational binary law.  See README.md here.

Only Python integers are trusted: rationals are exact and logarithms and roots use the
outward intervals of ../binary/intervals.py.  The file points.json holds one trial point
(q, rho) per set partition of the four cells.  The points are untrusted proposals: F is
concave and F(s t) = F(t) + 2 ln s, so <grad F(t0), t0> = 2 and for ANY positive point t0,

    max over the feasible polytope of F  <=  F(t0) - <grad F(t0), t0> + max <grad F(t0), t>
                                         =   F(t0) - 2 + sum_g max_i dF/dq[g][i]
                                                       + sum_i pi_i max_g dF/drho[g][i].

Run:  python3 -B Solution/Structural/compose/check.py
"""
import json, sys
from fractions import Fraction as Fr
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'binary'))
from intervals import Interval, Q, ceil_div                      # noqa: E402


def iv(x: Fr | int) -> Interval:
    """The outward interval of an exact rational."""
    x = Fr(x)
    return Interval(x.numerator * Q // x.denominator, ceil_div(x.numerator * Q, x.denominator))


def root4(x: Interval) -> Interval:
    return x.sqrt().sqrt()


def cube(x: Interval) -> Interval:
    return x * x * x


def xlogx(x: Fr) -> Interval:
    """Interval for x ln x with an exact positive rational x."""
    return iv(x) * iv(x).log()


def entropy(masses: list[Fr]) -> Interval:
    tot = iv(0)
    for m in masses:
        if m:
            tot = tot - xlogx(m)
    return tot


def set_partitions(n: int):
    def rec(i: int, cur: list[int]):
        if i == n:
            yield tuple(cur)
            return
        for lab in range(max(cur, default=-1) + 2):
            yield from rec(i + 1, cur + [lab])
    yield from rec(0, [])


# ---------------------------------------------------------------- the source and its optimum
k = Fr(144, 25)
A = k * k
y = Fr(1728, 1145)
# Olson's contact equation u^3 - (b+c) u^2 - bc (u + a + d) = 0 at u = k, b = c = y, a + d = A + 1
assert k ** 3 - 2 * y * k ** 2 - y * y * (k + A + 1) == 0
W = A + 1 + 2 * y
comp_laws = [[[A / W, y / W], [y / W, 1 / W]], [[1 / W, y / W], [y / W, A / W]]]     # q_i[x][y]
pi = [Fr(1, 2), Fr(1, 2)]
p = [[sum(pi[i] * comp_laws[i][x][yy] for i in range(2)) for yy in range(2)] for x in range(2)]
assert sum(map(sum, p)) == 1
a = [[sum(comp_laws[i][x]) for x in range(2)] for i in range(2)]                     # a_i(x)
b = [[comp_laws[i][0][yy] + comp_laws[i][1][yy] for yy in range(2)] for i in range(2)]
px = [sum(p[x]) for x in range(2)]
py = [p[0][yy] + p[1][yy] for yy in range(2)]

# every component is a contact of one kernel: q_i = w (a_i b_i)^(2/3), that is
# (q_1 / q_2)^3 = (a_1 b_1 / (a_2 b_2))^2 cell by cell
for x in range(2):
    for yy in range(2):
        lhs = (comp_laws[0][x][yy] / comp_laws[1][x][yy]) ** 3
        rhs = (a[0][x] * b[0][yy] / (a[1][x] * b[1][yy])) ** 2
        assert lhs == rhs, (x, yy)

Hp = entropy([p[x][yy] for x in range(2) for yy in range(2)])
L0 = Hp + entropy(px) + entropy(py)
joint = [pi[i] * comp_laws[i][x][yy] for i in range(2) for x in range(2) for yy in range(2)]
jx = [pi[i] * a[i][x] for i in range(2) for x in range(2)]
jy = [pi[i] * b[i][yy] for i in range(2) for yy in range(2)]
# score of the two-label latent: 2H(Z) - H(X) - H(Y) - 3H(V,Z) + 2H(V,X) + 2H(V,Y) - H(V)
S_latent = 2 * Hp - entropy(px) - entropy(py) - 3 * entropy(joint) + 2 * entropy(jx) + 2 * entropy(jy) - entropy(pi)
mutual = entropy(px) + entropy(py) - Hp


def comp_lower(part: tuple[int, ...], q: list[list[Fr]], rho: list[list[Fr]]) -> int:
    """Lower bound (integer numerator over Q) for the composition value of one assignment."""
    rows = max(part) + 1
    cell = lambda x, yy: part[2 * x + yy]
    assert all(v > 0 for row in q for v in row) and all(v > 0 for row in rho for v in row)
    F = iv(0)
    c = [[iv(0), iv(0)] for _ in range(rows)]
    for g in range(rows):
        m = [root4(iv(q[g][i]) * iv(rho[g][i]) * iv(rho[g][i]) * iv(rho[g][i])) for i in range(2)]
        for side, marg in ((0, a), (1, b)):
            for t in range(2):
                mass = sum(p[t][s] if side == 0 else p[s][t] for s in range(2)
                           if (cell(t, s) if side == 0 else cell(s, t)) == g)
                if mass == 0:
                    continue
                lin = m[0] * iv(marg[0][t]) + m[1] * iv(marg[1][t])
                F = F + iv(mass) * lin.log()
                for i in range(2):
                    c[g][i] = c[g][i] + iv(mass * marg[i][t]) / lin
    gq = [[iv(Fr(1, 4)) * cube(root4(iv(rho[g][i] / q[g][i]))) * c[g][i] for i in range(2)] for g in range(rows)]
    gr = [[iv(Fr(3, 4)) * root4(iv(q[g][i] / rho[g][i])) * c[g][i] for i in range(2)] for g in range(rows)]
    ub = F.u - 2 * Q
    ub += sum(max(gq[g][i].u for i in range(2)) for g in range(rows))
    for i in range(2):
        ub += (iv(pi[i]) * Interval(0, max(gr[g][i].u for g in range(rows)))).u
    # value = -L0 - 2 max F  >=  -L0.u - 2 ub
    return -L0.u - 2 * ub


points = {tuple(d['partition']): d for d in json.loads((here / 'points.json').read_text())}
worst = None
for part in set_partitions(4):
    d = points[part]
    q = [[Fr(v) for v in row] for row in d['q']]
    rho = [[Fr(v) for v in row] for row in d['rho']]
    lo = comp_lower(part, q, rho)
    print(part, 'composition value >= %.9f' % (lo / Q))
    if worst is None or lo < worst[0]:
        worst = (lo, part)

assert S_latent.l > 0 and mutual.l > 0
# the constant assignment has value exactly I(X;Y) (README, Corollary 1); every other one is larger
for part in set_partitions(4):
    if part != (0, 0, 0, 0):
        q = [[Fr(v) for v in row] for row in points[part]['q']]
        rho = [[Fr(v) for v in row] for row in points[part]['rho']]
        assert comp_lower(part, q, rho) > mutual.u, part


def code_score(part: tuple[int, ...]) -> Interval:
    """Score of the deterministic latent given by a partition of the four cells."""
    tot = iv(0) - L0
    for g in range(max(part) + 1):
        cells = [(x, yy) for x in range(2) for yy in range(2) if part[2 * x + yy] == g]
        rows = [sum(p[x][yy] for (x2, yy) in cells if x2 == x) for x in range(2)]
        cols = [sum(p[x][yy] for (x, y2) in cells if y2 == yy) for yy in range(2)]
        tot = tot + 2 * entropy(rows) + 2 * entropy(cols) - entropy([sum(rows)])
    return tot


best_code = min(code_score(part).u for part in set_partitions(4))
loss = Fr(146, 100)
assert mutual.l * loss.denominator >= loss.numerator * best_code, 'loss against the best code'
# claimed bounds, as exact comparisons of integers
ratio = Fr(237285, 100000)
assert worst[0] * ratio.denominator >= ratio.numerator * S_latent.u, 'ratio bound fails'
assert worst[0] <= mutual.u, 'the constant assignment attains the mutual information'
print('I(X;Y) in [%.12f, %.12f]' % (mutual.l / Q, mutual.u / Q))
print('score of the two-label latent in [%.12f, %.12f]' % (S_latent.l / Q, S_latent.u / Q))
print('T <= %.12f, so the composition minimum I(X;Y) is at least %s * T' % (best_code / Q, loss))
print('least certified composition value %.12f at partition %s' % (worst[0] / Q, worst[1]))
print('CHECKED: every contraction L gives E ln(P/D(LA,LB)) >= %s * (score of the latent) >= %s * tau' % (ratio, ratio))
