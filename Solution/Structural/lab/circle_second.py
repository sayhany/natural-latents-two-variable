# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""Second variation of T - c tau at the circle candidate, for perturbations eta(x,y) = exp(2 pi i m x) f(y-x) of every momentum m.

T is bounded by the arc codes with k = 3, 4 in either coordinate, with arc ends free to move (their linear response is
included) and averaged over rotations.  tau'' is the exact constrained minimum over variations of the optimal latent.
Upper estimate for T'' minus exact tau'': if it is negative on the critical directions, the candidate is a local maximum
to second order.  Floating point only."""
import sys
import numpy as np
from scipy.linalg import eigh, solve, null_space
from scipy.optimize import minimize
from circle import Circle
N, K, LM = 64, 16, 10
C = Circle(N, K); X, (rat, J0, tau, ent) = C.solve(.08); c = rat.min(); p = C.prob(X); d = C.d; s = C.s
lam = np.linalg.lstsq(np.r_[J0[[2, 3]].T, np.ones((1, 2))], np.r_[np.zeros(K), 1.], rcond=None)[0]
print('c %.10f tau %.10f weights %s' % (c, tau, lam), flush=True)
e = lambda t: np.exp(2j * np.pi * t); ls = np.arange(-LM, LM + 1); ph = np.fft.fft(p) / N
coef = np.array([0.] + list(X)); lo = np.log(p[0]) - coef[1:].sum()
P = lambda t: np.exp(lo + sum(coef[j] * np.cos(2 * np.pi * j * t) for j in range(1, K + 1)))
dP = lambda t: P(t) * sum(-2 * np.pi * j * coef[j] * np.sin(2 * np.pi * j * t) for j in range(1, K + 1))
Y = np.arange(N) / N; gl, gw = np.polynomial.legendre.leggauss(40)
F = np.array([e(l * d) * p for l in ls]).T                                    # f on the grid, one column per mode
herm = lambda A: (A + A.conj().T) / 2


def common(m):
    eta2 = F.conj().T @ (F / p[:, None]) / N
    fx = F.mean(0); fy = (e(-m * d)[:, None] * F).mean(0)                       # marginal amplitudes
    return eta2, np.outer(fx.conj(), fx), np.outer(fy.conj(), fy)


def Q_code(m, k, swap):
    """averaged second derivative of the k-arc score; also the linear functional (nonzero only if k divides m)"""
    E2, XX, YY = common(m)
    T = np.eye(len(ls))
    xs = [(j + (gl + 1) / 2) / k for j in range(k)]; wt = gw / (2 * k)
    def eta(x, y):                                                            # rows y, columns modes; arc variable x
        if not swap: t = y[:, None] - x[None]; return np.array([e(m * x)[None] * P(t) * e(l * t) for l in ls])
        t = x[None] - y[:, None]; return np.array([e(m * y)[:, None] * P(t) * e(l * t) for l in ls])
    Jj, dJ = [], []
    for j in range(k):
        Jj.append(P(Y[:, None] - xs[j][None]) @ wt); dJ.append(np.einsum('lyx,x->yl', eta(xs[j], Y), wt))
    b = np.arange(k) / k; dens = [P(Y - bb) for bb in b]; slope = [-dP(Y - bb) for bb in b]; bval = [eta(np.array([bb]), Y)[:, :, 0].T for bb in b]
    u = [-2 * np.log(v) for v in Jj]
    n = len(ls); H = np.zeros((n + 1, n + 1), complex)                        # last variable: boundary amplitude
    lin = np.zeros(n, complex)
    for j in range(k):
        A = np.c_[dJ[j], e(m * b[(j + 1) % k]) * dens[(j + 1) % k] - e(m * b[j]) * dens[j]]
        H += -2 * A.conj().T @ (A / Jj[j][:, None]) / N; q = A.mean(0); H += k * np.outer(q.conj(), q); lin += (u[j][:, None] * dJ[j]).mean(0)
        w = u[j - 1] - u[j]; H[n, n] += (w * slope[j]).mean()                 # arc j-1 ends and arc j starts at b_j
        cr = e(-m * b[j]) * (w[:, None] * bval[j]).mean(0); H[n, :n] += cr; H[:n, n] += cr.conj()
    H = herm(H); h, v, g = H[:n, :n], H[:n, n], H[n, n].real
    red = h - (np.outer(v, v.conj()) / g if g > 1e-9 else 0)
    S = red + E2 + ((-XX + YY) if not swap else (XX - YY))
    # linear part of the remaining terms
    lin = lin + ((np.log(p)[:, None] * F).mean(0) if m == 0 else 0)
    return herm(S), lin, g


R = C.conv(s, s); a0 = s ** 1.5; a0 = a0 / a0.mean()


def Q_tau(m):
    E2, XX, YY = common(m); i = np.arange(N)
    q0 = (p / R)[(i[None] - i[:, None]) % N] * np.outer(s, s); q0 /= q0.mean() # density of Z given the label at zero
    n2 = N * N; sq = np.sqrt(q0).ravel(); ia = np.repeat(i, N); ib = np.tile(i, N)
    Rw = np.zeros((N, n2)); Rw[ia, np.arange(n2)] = sq / N; Cl = np.zeros((N, n2)); Cl[ib, np.arange(n2)] = sq / N
    al, be = q0.mean(1), q0.mean(0)
    M = 3 * np.eye(n2) - 2 * N * (Rw.T @ (Rw / al[:, None])) - 2 * N * (Cl.T @ (Cl / be[:, None])) + np.outer(sq, sq) / n2
    # constraint: mean over a of e(-m a) phi(a, a+d) = f(d),  phi = sqrt(q0) psi
    A = np.zeros((N, n2), complex); A[(ib - ia) % N, np.arange(n2)] = e(-m * ia / N) * sq / N
    sc = 1 / np.sqrt(p); A = A * sc[:, None]; B = F * sc[:, None]
    M = M + 0j; reg = 1e-11
    G = solve(M + 50 * N * (A.conj().T @ A) + reg * np.eye(n2), A.conj().T, assume_a='pos', check_finite=False) # augmented form, same constrained minimum
    W = np.linalg.inv(A @ G)                                                  # min of psi*(M+50N A*A)psi subject to A psi = B
    val = B.conj().T @ (W - 50 * N * np.eye(N)) @ B / n2
    return herm(val - 2 * E2 + XX + YY)


if __name__ == '__main__':
    # finite-difference check at m = 0 along an even circulant direction
    v = np.zeros(len(ls)); v[LM + 2] = v[LM - 2] = .5; v[LM] = -(p * np.cos(4 * np.pi * d)).mean(); h = 1e-3; f = (F @ v).real
    def val(t):
        pp = p + t * f; tt, _ = C.soft(pp); en = (pp * np.log(pp)).mean(); out = [tt]
        for k in (3, 4): Pk = C.A[k] @ pp; out.append(en - np.log(k) - 2 * (Pk * np.log(Pk)).sum(0).mean())
        return np.array(out)
    fd = (val(h) - 2 * val(0) + val(-h)) / h ** 2; C.soft(p)
    an = [(v @ Q_tau(0) @ v).real] + [(v @ Q_code(0, k, False)[0] @ v).real for k in (3, 4)]
    print('second derivatives along a test direction, finite difference', np.round(fd, 5), 'formula', np.round(an, 5), flush=True)
    gram = common(0)[0]
    for m in range(0, 15):
        Qt = Q_tau(m); fam = [(k, sw) + Q_code(m, k, sw) for k in (3, 4) for sw in (False, True)]; n = len(ls)
        con = []
        if m == 0: con.append((F.mean(0)).conj())
        for k, sw, S, lin, g in fam:
            if m % k == 0:
                gt = ((np.log(p) - 3 * np.log(R))[:, None] * F).mean(0) if m == 0 else 0
                con.append((lin - c * gt).conj())
        Z = null_space(np.array(con).conj()) if con else np.eye(n)
        gz = herm(Z.conj().T @ gram @ Z)
        def top(w):
            w = np.abs(w) / np.abs(w).sum(); A = sum(wi * fa[2] for wi, fa in zip(w, fam)) - c * Qt
            return eigh(herm(Z.conj().T @ A @ Z), gz, eigvals_only=True)[-1]
        if m == 0: w0 = np.repeat(lam, 2) / 2; best, w = top(w0), w0
        else:
            rs = [minimize(top, w, method='Nelder-Mead', options={'maxiter': 300, 'xatol': 1e-4, 'fatol': 1e-6}) for w in (np.ones(4), [1, 1, .1, .1], [.1, .1, 1, 1])]
            q = min(rs, key=lambda z: z.fun); best, w = q.fun, np.abs(q.x) / np.abs(q.x).sum()
        print('momentum %2d: least possible top of T\'\' - c tau\'\' = %+.5f  weights(3X,3Y,4X,4Y) %s  critical dimension %d  boundary stiffness %s  top tau\'\' %.3f' %
              (m, best, np.round(w, 3), Z.shape[1], np.round([fa[4] for fa in fam[::2]], 3), eigh(Qt, gram, eigvals_only=True)[-1]), flush=True)
