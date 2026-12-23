# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy"]
# ///
"""Checks for Circle.md, Section 2: the fixed-generator upper bound on the soft score and the concavity, on random laws."""
import numpy as np
rng = np.random.default_rng(1); H = lambda v: float(-(v[v > 0] * np.log(v[v > 0])).sum()); bad = [9., 9.]
for _ in range(3000):
    nx, ny, k, m = rng.integers(2, 5, 4); p, q = (rng.dirichlet(np.ones(nx * ny)).reshape(nx, ny) for _ in '12')
    pi = rng.dirichlet(np.ones(k)); a = rng.dirichlet(np.ones(nx), k); b = rng.dirichlet(np.ones(ny), k)
    t = np.einsum('v,vx,vy->vxy', pi, a ** (2 / 3), b ** (2 / 3)); S = t.sum(0); G = rng.integers(0, m, (nx, ny)); c = 1 + rng.random() * 2
    def soft(p):
        w = t / S * p; return 2 * H(p) - H(p.sum(1)) - H(p.sum(0)) - 3 * H(w) + 2 * H(w.sum(2)) + 2 * H(w.sum(1)) - H(w.sum((1, 2)))
    U = lambda p: -H(p) - H(p.sum(1)) - H(p.sum(0)) - 3 * (p * np.log(S)).sum()
    def T(p):
        w = np.array([p * (G == g) for g in range(m)]); return -H(p) - H(p.sum(1)) - H(p.sum(0)) - H(w.sum((1, 2))) + 2 * H(w.sum(2)) + 2 * H(w.sum(1))
    F = lambda p: T(p) - c * U(p)
    bad[0] = min(bad[0], U(p) - soft(p)); bad[1] = min(bad[1], F((p + q) / 2) - (F(p) + F(q)) / 2)
print('least U - score %.2e, least midpoint concavity margin %.2e' % tuple(bad))
