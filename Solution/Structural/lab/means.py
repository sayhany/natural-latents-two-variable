# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath"]
# ///
"""Check: max over the weight of the pointwise Jensen-Shannon term equals I - G^2/L, and L + I <= A + G (Alzer)."""
from mpmath import mp, mpf, log, exp, sqrt, findroot

mp.dps = 40


def K(lam: mpf, p: mpf, q: mpf) -> mpf:
    m = lam * p + (1 - lam) * q
    return lam * p * log(p / m) + (1 - lam) * q * log(q / m)


worst_gap = mpf(10); worst_ratio = mpf(0); worst_max = mpf(0)
for k in range(-400, 401):
    if k == 0: continue
    t = exp(mpf(k) / 20)                      # p = t, q = 1, t from e^-20 to e^20
    A = (t + 1) / 2; G = sqrt(t); L = (t - 1) / log(t); I = exp(t * log(t) / (t - 1) - 1)
    lam = (I - 1) / (t - 1)                    # the weight at which the mixture equals the identric mean
    closed = I - G * G / L
    # the closed form is the maximum over the weight: compare with a fine scan
    scan = max(K(mpf(j) / 2000, t, mpf(1)) for j in range(1, 2000))
    worst_max = max(worst_max, abs(K(lam, t, mpf(1)) - closed), scan - closed)
    worst_gap = min(worst_gap, (A + G - L - I) / (A - G))
    worst_ratio = max(worst_ratio, closed / (A - G))
print('closed form vs value at the stationary weight, and scan minus closed form (should be <= 0): %.3e' % float(worst_max))
print('least (A + G - L - I)/(A - G) over t in [e^-20, e^20]: %.6e  (Alzer: positive)' % float(worst_gap))
print('largest (I - G^2/L)/(A - G): %.12f' % float(worst_ratio))
for e in (mpf('1e-3'), mpf('1e-6')):
    t = 1 + e; A = (t + 1) / 2; G = sqrt(t); L = (t - 1) / log(t); I = exp(t * log(t) / (t - 1) - 1)
    print('t = 1 + %.0e: (I - G^2/L)/(A - G) = %.15f, (A + G - L - I)/(A-G)^2 = %.6f' % (float(e), float((I - G * G / L) / (A - G)), float((A + G - L - I) / (A - G) ** 2)))
