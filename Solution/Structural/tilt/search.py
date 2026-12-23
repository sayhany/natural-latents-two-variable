"""Regenerate or retune candidate planes. Only verify.cpp can certify them.

Run python3 -B search.py > /tmp/candidate.txt and compare with certificate.txt.
An optional input is a text file with one schedule per line, the five
integer fields t, alpha, lambda, xi and a from the certificate header.
"""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from check import parse, race_price


def planes(t, a, g, alpha, lam, grid, reserve):
    rho = t / (1 + t)
    theta = 2 * rho - 1
    v, z = np.meshgrid(np.linspace(-1, 1, 2 * grid + 1), np.linspace(0, 1, grid + 1))
    triangle = abs(v) <= z + 1e-15
    z, v = z[triangle], v[triangle]
    prod = z * v
    den = (1 + z * z) * (1 + v * v)

    def lift(x, y):
        return y - rho * x / (1 + theta * x * x) * (1 + y * y)

    columns = [den + 4 * prod, 4 * (z * z + v * v + 2 * prod**2), 16 * prod, 16 * prod**2]
    for k in range(1, 12, 2):
        columns.append(z**k * lift(z, v) + v**k * lift(v, z))
    lhs = np.array(columns).T

    difference = np.minimum(1 - 1e-10, abs(z + v) / np.maximum(1e-8, 1 + prod))
    length = 4 * np.arctanh(difference)
    eta = (3 * a - 1 - 2 * t) / (6 * a * (1 + t))
    delta = 2 * g / a
    distance = np.maximum(eta * length, 0)
    phi = distance + np.expm1(-distance)
    # Each objective samples a different part of the feasible moment region.
    targets = [
        (0.15, 0.33, 0.045), (0.4, 0.33, 0.035), (0.55, 0.32, 0.025),
        (0.7, 0.34, 0.017), (0.95, 0.33, 0), (1.12, 0.4, 0),
    ]
    for s, j, floor in targets:
        floor *= alpha / 0.125
        j *= (rho + 0.5) ** 1.55
        r = 2 * rho - theta * s * j * 0.8
        target = np.array([1, s, s * r, s * s * j] + [0] * 6)
        if floor > 0:
            h = np.maximum(0, np.sqrt(-np.expm1(-distance)) - np.sqrt(floor / (2 * alpha)))
            adjusted = np.maximum((1 - alpha * delta / (4 * floor)) * phi, phi - delta * h**2)
        else:
            h = np.maximum(distance - delta, 0)
            adjusted = h + np.expm1(-h)
        rhs = (1 - z * z) * (1 - v * v) * (-np.expm1(-(alpha / (delta * lam)) * adjusted))
        result = linprog(-target, A_ub=lhs, b_ub=rhs, bounds=[(-3, 3)] * 4 + [(0, 12)] * 6)
        if result.success and -result.fun < 1 and result.x[0] > -0.4:
            values = np.r_[floor, result.x]
            values[1] -= reserve
            yield np.rint(values * 10**6).astype(int)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("schedule", type=Path, nargs="?")
    parser.add_argument("--grid", type=int, default=42)
    parser.add_argument("--reserve", type=float, default=0.004)
    args = parser.parse_args()
    if args.schedule is None:
        rows = [r[:5] for r, _ in parse(Path(__file__).with_name("certificate.txt"))]
    else:
        rows = [list(map(int, s.split())) for s in args.schedule.read_text().splitlines() if s.strip()]
    for row in rows:
        t, alpha, lam, _, a = (x / 10**6 for x in row)
        g = int(10**9 * race_price(Fraction(row[4], 10**6)))
        values = list(planes(t, a, g / 10**9, alpha, lam, args.grid, args.reserve))
        print(*row, g, len(values))
        for p in values:
            print(*p)


if __name__ == "__main__":
    main()
