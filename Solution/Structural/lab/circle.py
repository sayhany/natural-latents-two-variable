# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""Stationary laws on the continuous circle (length 1) against k equal arcs of one coordinate, spectral quadrature.

log p(delta) = sum_j x_j cos(2 pi j delta) + const.  T_k = int p ln p - ln k + 2 * mean over u of H(arc of u + delta),
tau = int p ln(p/R^3), R = s*s, sqrt(s) = (p/R)*s.  All integrals are trapezoid sums of smooth periodic functions and the
arc probabilities come from the Fourier series of the distribution function.  Floating point only."""
import sys
import numpy as np
from scipy.optimize import minimize
Arr = np.ndarray


class Circle:
    def __init__(self, N: int, K: int, ks: tuple = (2, 3, 4, 5, 6), M: int = 96) -> None:
        self.N, self.K, self.ks = N, K, ks
        self.d = np.arange(N) / N
        self.B = np.array([np.cos(2 * np.pi * j * self.d) for j in range(1, K + 1)])
        self.A = {}
        m = np.arange(1, N // 2)
        for k in ks:                            # P(arc j | u) = sum_delta A[(j,u), delta] p(delta)
            u = np.arange(M) / (M * k); rows = []
            for j in range(k):
                hi, lo = (j + 1) / k - u, j / k - u
                S = (np.sin(2 * np.pi * np.outer(hi, m)) - np.sin(2 * np.pi * np.outer(lo, m))) / (np.pi * m)
                rows.append(1 / (k * N) + S @ np.cos(2 * np.pi * np.outer(m, self.d)) / N)
            self.A[k] = np.array(rows)          # k, M, N
        self.s = np.exp(-np.minimum(self.d, 1 - self.d) ** 2 / 0.03); self.key = None

    def conv(self, f: Arr, g: Arr) -> Arr: return np.fft.irfft(np.fft.rfft(f) * np.fft.rfft(g), self.N) / self.N

    def soft(self, p: Arr) -> tuple[float, Arr]:
        s = self.s
        for _ in range(100000):
            a = s * self.conv(p / self.conv(s, s), s); n = (a / a.mean()) ** (2 / 3)
            e = np.abs(n - s).max(); s = n
            if e < 3e-14: break
        self.s = s; R = self.conv(s, s); return float((p * np.log(p / R ** 3)).mean()), R

    def prob(self, x: Arr) -> Arr:
        l = x @ self.B; p = np.exp(l - l.max()); return p / p.mean()

    def ev(self, x: Arr) -> tuple:
        if self.key is not None and np.array_equal(x, self.key): return self.val
        p = self.prob(x); tau, R = self.soft(p); dp = (self.B - (self.B @ p / self.N)[:, None]) * p
        ent = float((p * np.log(p)).mean()); gt = dp @ (np.log(p) - 3 * np.log(R)) / self.N; r, J = [ent / tau], []
        ge = dp @ np.log(p) / self.N; J.append((ge * tau - ent * gt) / tau ** 2)
        for k in self.ks:
            P = np.maximum(self.A[k] @ p, 1e-300); T = ent - np.log(k) - 2 * float((P * np.log(P)).sum(0).mean())
            gT = ge - 2 * np.einsum('ju,jun,in->i', np.log(P), self.A[k], dp, optimize=True) / P.shape[1]
            r.append(T / tau); J.append((gT * tau - T * gt) / tau ** 2)
        self.key, self.val = x.copy(), (np.array(r), np.array(J), tau, ent); return self.val

    def solve(self, sig: float) -> tuple:
        e = np.minimum(self.d, 1 - self.d); m = e < 0.35; K = self.K
        x = np.linalg.lstsq(np.c_[self.B.T, np.ones(self.N)][m], np.maximum(-e ** 2 / (2 * sig ** 2), -25)[m], rcond=None)[0][:K]
        res = minimize(lambda z: -z[-1], np.r_[x, self.ev(x)[0].min()], jac=lambda z: np.r_[np.zeros(K), -1.0], method='SLSQP',
                       constraints={'type': 'ineq', 'fun': lambda z: self.ev(z[:K])[0] - z[-1], 'jac': lambda z: np.c_[self.ev(z[:K])[1], -np.ones(len(self.ks) + 1)]},
                       options={'maxiter': 500, 'ftol': 1e-15})
        return res.x[:K], self.ev(res.x[:K])


if __name__ == '__main__':
    for N, K, sig in ((128, 8, .08), (128, 12, .08), (192, 12, .08), (192, 16, .08), (256, 16, .08), (192, 12, .062), (192, 14, .05), (192, 10, .115)):
        c = Circle(N, K); x, (r, J, tau, ent) = c.solve(sig); names = (1,) + c.ks
        act = np.where(r < r.min() + 1e-7)[0]
        lam = np.linalg.lstsq(np.r_[J[act].T, np.ones((1, len(act)))], np.r_[np.zeros(K), 1.0], rcond=None)[0]
        print('N %d modes %d: quotient %.10f tau %.10f I %.8f tight arcs %s weights %s residual %.1e others %s' %
              (N, K, r.min(), tau, ent, [names[i] for i in act], np.round(lam, 6), np.abs(lam @ J[act]).max(), {names[i]: round(float(r[i]), 4) for i in range(len(r)) if i not in act}), flush=True)
        if sig == .08: print('   coefficients', np.round(x, 6))
