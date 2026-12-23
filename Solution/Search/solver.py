"""Log-barrier iteration for the positive semidefinite matrices in CellGram.

The two Gram matrices at a single cell depend on eight affine functions
of the global variables and seven local unknowns. The C++ code eliminates
the local unknowns before the global solve and recovers them afterwards.
"""

import ctypes as ct
import itertools
from pathlib import Path

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

# Restrict the ABI to contiguous arrays of the expected width. All arrays
# are constructed locally, and remain live until each call returns.
lib = ct.CDLL(str(Path(__file__).resolve().with_name("cells.so")))
vector = np.ctypeslib.ndpointer(dtype=np.float64, flags=("C_CONTIGUOUS", "ALIGNED"))
indices = np.ctypeslib.ndpointer(dtype=np.int32, flags=("C_CONTIGUOUS", "ALIGNED"))
lib.loss.argtypes = [ct.c_int, vector, vector, vector]
lib.loss.restype = ct.c_double
lib.assemble.argtypes = [
    ct.c_int,
    ct.c_int,
    vector,
    vector,
    vector,
    indices,
    indices,
    vector,
    vector,
    vector,
    vector,
    vector,
]
lib.assemble.restype = ct.c_double
lib.recover.argtypes = [ct.c_int, vector, vector, vector]
lib.recover.restype = None


def barrier(p, a, v):
    n = len(a)
    if p.shape != (n, 8) or a.shape != (n, 4) or v.shape != (n, 7):
        raise ValueError("Unexpected local variable dimensions")
    return lib.loss(n, p, a, v)


class Newton:
    def __init__(o, sl, k=1.5, mul=0.1, pad=1.0e-8, cone=0.5):
        o.sl = sl
        # Interleave the eight coordinates for every cell.
        maps = []
        vals = []
        cost = []
        pn = 0
        cn = 0
        bound = []
        sels = []
        for s in sl:
            s.vo = pn
            s.co = cn
            bound.extend(np.ravel(s.bound) + pn)
            for i in s.sel:
                sels.append(i + pn)
            pn += s.cols
            cn += s.nc
            mm = s.map[np.arange(8 * s.nc).reshape(8, -1).T.ravel()].tocsc()
            idx = s.ids["objective"][0]
            # diagonal margins for phase one and strict PSD
            m = s.wt[:, None] * np.r_[0.0, 0.9, 0.25, 0.25, 0.25, 0.25, 0.03, 0.0] * mul
            t = mm[:, idx] - sp.csc_matrix(m.reshape(-1, 1))
            maps.append(sp.hstack((mm[:, :idx], t, mm[:, idx + 1 :]), format="csr"))
            F = s.f.T.copy()
            F[:, :7] -= pad
            F[:, 7] -= pad * 0.1
            vals.append(F)
            cost.append(np.column_stack([s.a.T, s.c]))
        pn += 3 * (len(sl) - 1)
        o.m = pn
        o.n = cn
        o.p = np.ascontiguousarray(np.vstack(vals))
        o.a = np.ascontiguousarray(np.vstack(cost))
        o.A = sp.block_diag(maps, format="csr")
        o.A.resize((cn * 8, pn))
        o.A.eliminate_zeros()
        o.A.sort_indices()

        o.y = np.zeros(pn)
        o.y[bound] = 0.003
        o.v = np.zeros((cn, 7))
        o.v[:, :3] = o.a[:, :3]
        o.v[:, 6] = o.a[:, 3] * 2.0
        J = np.array([s.vo + s.ids["objective"][0] for s in sl], int)
        for i in range(1, len(sl)):
            bound.extend([pn - 3 * i + 1, pn - 3 * i + 2])
            o.y[-3 * i + 1] = o.y[-3 * i + 2] = 1.0e-7
        tr = []
        rhs = []
        for v in sels:
            z = np.zeros(pn)
            z[v] = -1.0
            tr.append(z)
            rhs.append(1.0)
        for il, (L, H) in enumerate(itertools.pairwise(sl), 1):
            m = L.m
            lo, hi = L.opts["mLo"], H.opts["mHi"]
            sc = (hi / lo) ** k
            for j in range(2):
                li = L.vo + L.ids["U" + str(j)]
                vi = H.vo + H.ids["U" + str(j)]
                for z, v, d in zip(li, vi, L.a1.m):
                    h = np.zeros(pn)
                    h[z] = -1.0
                    h[v] = sc
                    if not j:
                        h[-3 * il] = -(1 + d)
                        h[-3 * il + 1] = (lo - d) / m
                        h[-3 * il + 2] = (d - hi) / m
                    else:
                        h[-3 * il] = 1.0
                    tr.append(h)
                    rhs.append(0.0)
            # Identify the margin variable at consecutive endpoints.
            o.A = o.A.tocsc()
            a0 = o.A[:, J[0]] + o.A[:, J[il]]
            o.A = sp.hstack(
                [a0, o.A[:, 1 : J[il]], sp.csc_matrix((8 * cn, 1)), o.A[:, J[il] + 1 :]],
                format="csr",
            )
            o.A.eliminate_zeros()
            o.A.sort_indices()

            o.y[H.vo + H.ids["U1"]] = 0.03 * il
            o.y[H.vo + H.ids["U0"]] = 0.03 * il

        o.D = np.array(tr).reshape(-1, pn)
        o.b = np.array(rhs)
        o.bound = np.asarray(bound, int)
        # Start with a negative margin, inside the matrix constraints.
        o.y[0] = -2.0
        for s in sl:
            for nm, v in s.ids.items():
                if nm.startswith(("cov", "con")):
                    o.y[s.vo + v] = s.m**3 * 0.01
                if nm.startswith("U"):
                    o.y[s.vo + v] *= 0.00001

        o.v[:, 6] *= np.exp(np.maximum(-0.5 * o.f()[:, 7] / o.a[:, 3], 0.0).clip(max=10.0))
        for _ in range(40):
            f = o.f()
            v = barrier(f, o.a, o.v)
            if np.isfinite(v):
                break
            o.y[0] *= 2.0
        else:
            raise ArithmeticError("No strictly feasible starting point")
        o.buf = np.empty((o.n, 7, 9))

    def f(o):
        return o.p + (o.A @ o.y).reshape(-1, 8)

    def solve(o, its=160, eps=1.0e-5, reg=1.0e-8, finish=1, bar=0.12, first=1.0, boost=0.35):
        n = o.n
        m = o.m
        A = o.A
        lam = n * bar
        y = o.y
        v = o.v
        mask = o.bound
        D = o.D
        g0 = np.zeros(m)
        g0[0] = 1.0
        target = o.a[:, [0, 0, 1, 1, 2, 2, 3, 3]]
        tr = boost / (0.15 + target)
        tr[:, 7] = 0.0
        tg = A.T @ tr.ravel()

        p = o.p + (A @ y).reshape(-1, 8)
        H = np.empty((m, m))
        g = np.empty(m)
        d = np.zeros(1)
        if A.shape != (n * 8, m) or m * m >= 2**31:
            raise ValueError("Inconsistent global system size")
        A.check_format(full_check=True)
        args = (A.indptr, A.indices, A.data, g, H, o.buf, d)
        col = np.r_[np.ones(1), np.full(m - 1, reg)]
        col[0] = reg
        F = None
        o.stop = "iteration limit"
        for it in range(its):
            H.fill(0.0)
            g.fill(0.0)
            vl = lib.assemble(n, m, p, o.a, v, *args)
            if not np.isfinite(vl):
                # The last finite point can suffice for rounding.
                o.stop = "boundary"
                break
            W = D @ y + o.b
            if len(W):
                tD = D.multiply((1.0 / W)[:, None]).tocsr()
                g -= np.array(tD.sum(0)).ravel()
                H += (tD.T @ tD).toarray()
            if len(mask):
                k = 1.0 / y[mask]
                g[mask] -= k
                H[mask, mask] += k * k
            # Newton decrement for changing lam
            g += col * y + tg
            H.flat[:: m + 1] += col
            E = 1.0 / np.sqrt(H.diagonal().clip(min=1.0e-40))
            HH = H * E[:, None] * E[None, :]
            for j in range(7):
                try:
                    F = la.cho_factor(HH, check_finite=False)
                    break
                except la.LinAlgError:
                    HH.flat[:: m + 1] += 10.0 ** (j - 13)
            # At a nearly singular iterate, reuse the previous factor of the
            # scaled Hessian as a preconditioner. The line search below
            # still evaluates the new point against the current constraints.
            if F is None:
                raise ArithmeticError("Could not factor the initial Hessian")
            vec = (
                la.cho_solve(F, np.column_stack((g0, g)) * E[:, None], check_finite=False)
                * E[:, None]
            )
            tvec = vec[:, 0]
            cvec = vec[:, 1]
            th = tvec[0]

            def decr(k, g=g, tvec=tvec, cvec=cvec):
                return (k * g0 - g) @ (k * tvec - cvec) + d[0]

            oldde = decr(lam)
            # take a central path step with limited Newton decrement
            step = first * np.sqrt(n)
            r0 = cvec[0] / th
            low = decr(r0)
            bnd = max(lam, min((r0 + np.sqrt(max(0.0, step * step - low) / th)), lam * 4.0))
            if oldde < 0.65 * step * step:
                lam = bnd
            dy = lam * tvec - cvec
            delta2 = decr(lam)
            dp = (A @ dy).reshape(-1, 8)
            dv = np.empty_like(v)
            lib.recover(n, dp, o.buf, dv)
            mx = max((-(D @ dy) / W).max(initial=0.0), (-dy[mask] / y[mask]).max(initial=0.0))
            rate = min(1.0, 0.99 / max(mx, 0.01))
            vl0 = vl - np.log(y[mask]).sum() - np.log(W).sum() + 0.5 * col @ (y * y) + tg @ y
            while rate > 1.0e-14:
                nv = barrier(p + rate * dp, o.a, v + rate * dv)
                if np.isfinite(nv):
                    yt = y + rate * dy
                    new = (
                        nv
                        - np.log(yt[mask]).sum()
                        - np.log(D @ yt + o.b).sum()
                        + 0.5 * col @ (yt * yt)
                        + tg @ yt
                    )
                    if new - vl0 < lam * rate * dy[0] - 0.035 * rate * delta2 + 1e-9:
                        break
                rate *= 0.5
            if rate < 1.0e-14:
                o.stop = "line search"
                break
            y += rate * dy
            p[:] = o.f()
            v += rate * dv
            if y[0] > eps and finish:
                o.stop = "target"
                break
            if n / lam < 1.0e-4 and oldde < 0.01 * n:
                o.stop = "converged"
                break
        o.iterations = it + 1
        return y[0]

    def unpack(o):
        for s in o.sl:
            z = np.zeros(s.block.n)
            z[: s.cols] = o.y[s.vo : s.vo + s.cols]
            z[0] = o.y[0]
            v = o.v[s.co : s.co + s.nc]
            z[s.cross] = v[:, :3].T
            z[s.uvr] = v[:, 3:6].T
            z[s.E] = v[:, 6]
            s.block.x = z


class WidthProgram(Newton):
    def __init__(o, sl, k=1.5, mul=0.42, pad=1.0e-9, cone=0.5):
        super().__init__(sl, k=k, mul=mul, pad=pad, cone=cone)
        Ds = [sp.csr_matrix(o.D)]
        for s in o.sl:
            M = sp.coo_matrix(-s.a1.hint.offm)
            for B, Z in s.offcol:
                ids = np.r_[B, Z] + s.vo
                Ds.append(sp.coo_matrix((M.data, (M.row, ids[M.col])), shape=(M.shape[0], o.m)))
                o.y[Z + s.vo] = 0.002 * np.sqrt(s.m)
        o.D = sp.vstack(Ds, format="csr")
        o.D.eliminate_zeros()
        o.b = np.pad(o.b, (0, o.D.shape[0] - len(o.b)))
        assert min(o.D @ o.y + o.b) > 0.0
        for _ in range(40):
            if np.isfinite(barrier(o.f(), o.a, o.v)):
                break
            o.y[0] *= 2.0
