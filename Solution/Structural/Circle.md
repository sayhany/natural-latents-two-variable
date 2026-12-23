# The continuous circle

This note asks whether the worst law is the cyclic one in the limit
of many symbols. **It is not, as far as the numerics can tell.** The
best translation-invariant law found has quotient $2.0248814288$, and
small ripples that break the symmetry increase it slightly. No bound
on $C^*$ changes. Section 1 is a derivation, Section 2 is a paper
proof, and everything else is floating point. Scores are in nats.

## 1. Equations for a translation-invariant law

Let $X$ be uniform on a circle of length one and $Y=X+\delta$ with
$\delta$ of even density $p$. Take a uniform label on the circle whose
components have marginal profile proportional to $s^{3/2}$. With
$R=s\star s$ the fitted optimum satisfies
$$
 s^{1/2}=(p/R)\star s,\qquad \tau=\int p\ln\frac p{R^3}.
$$
The code that cuts $X$ into $k$ equal arcs has score
$$
 T_k=\int p\ln p-\ln k+2\,h_k,
$$
where $h_k$ is the mean over $u$ of the entropy of the arc of
$u+\delta$. If the codes with weights $\lambda_k$ are the tight ones
and $c$ is the quotient, stationarity among translation-invariant laws
reads
$$
 (c-1)\ln p=3c\ln R+\sum_k\lambda_k g_k+\text{const},
$$
with $g_k$ the derivative of $2h_k$ in $p$.

[lab/circle.py](lab/circle.py) solves this with $p$ the exponential of
a cosine polynomial. Each tie between two arc counts gives its own
solution:

| tight arc counts | quotient against arc codes | $\tau$ | $I(X;Y)$ |
|---|---|---|---|
| 1, 3 | 2.0096792 | 0.4316856 | 0.8675 |
| 3, 4 | **2.0248814288** | 0.4319455780 | 1.0944 |
| 4, 5 | 2.0164493 | 0.4319819 | 1.3492 |
| 5, 6 | 2.0121837 | 0.4319937 | 1.5517 |

The (3, 4) value is the same to ten digits with 12 to 16 modes at 192
and 256 grid points, with weights $0.506477$ and $0.493523$. Its
circle holds about three and a half ideal arcs, so neither count fits.
The other rows were each solved at one resolution.

The tight codes depend on one coordinate only. On 24, 36, 48 and 60
symbols an unrestricted search found nothing below these arc codes.
The search gives upper estimates of $T$, so the true quotients could
be smaller. The certified value $2.0129943$ is unaffected.

## 2. What stationarity does prove

For probability vectors $\pi$, $a_v$, $b_v$ put
$S(x,y)=\sum_v\pi_va_v(x)^{2/3}b_v(y)^{2/3}$. For every law $p$ with
$S>0$ on its support,
$$
 \tau(p)\le U_S(p):=-H(p)-H(p_X)-H(p_Y)-3\,\mathbb E_p\ln S. \tag{1}
$$
*Proof.* Use the channel
$r_v=\pi_va_v^{2/3}b_v^{2/3}/S$. Its score is
$2H(p)-H(p_X)-H(p_Y)-3H(Z,V)+2H(X|V)+2H(Y|V)+3H(V)$. Replace the last
three entropies by the larger cross entropies against $a_v$, $b_v$
and $\pi$. The logarithms add up to $-3\,\mathbb E\ln(r_vS)$, and
$H(Z,V)=H(p)-\mathbb E\ln r_V$. $\square$

For a code $G$, as a function of $p$,
$$
 T_G=-H(p)-H(p_X)-H(p_Y)-H(G)+2H(G,X)+2H(G,Y).
$$
If $c\ge1$, then $T_G-cU_S$ is concave in $p$. The first three
entropies get the coefficient $c-1\ge0$, the term
$3c\,\mathbb E_p\ln S$ is linear, and
$$
 2H(G,X)+2H(G,Y)-H(G)=H(X|G)+H(G,X)+2H(G,Y)
$$
is a sum of concave functions of $p$.

So if an average $\bar T$ of code scores satisfies the first-order
conditions of $\bar T-cU_S$ over all laws on the product alphabet,
with value zero, then
$$
 T(p)\le\bar T(p)\le c\,U_S(p)\qquad\text{for every law }p. \tag{2}
$$
For a translation-invariant law, averaging the arc codes over
rotations and over the two coordinates gives such an average.

**This is weaker than $T\le c\,\tau$.** By (1) $U_S$ lies above $\tau$,
with equality only where $S$ is optimal. A law for which another $S$
is better can have a larger quotient. The ripples below do exactly
that.

[lab/circle_check.py](lab/circle_check.py) tests (1) and the concavity
on 3000 random laws and generators.

## 3. The symmetric law is not a local maximum

Perturb the law to $p(x,y)(1+\epsilon u(x,y))$ with $u$ of momentum
$m$ in $x+y$.
[lab/circle_second.py](lab/circle_second.py) computes the second
variation of $\bar T-c\tau$ with free arc ends, and its formulas agree
with finite differences at $m=0$. For $m=1,\dots,4$ some average of
the codes makes it negative. For $m=5,\dots,13$ no average of these
codes does. This alone proves nothing about $T$, since other codes
may do better.

The base of the test must be the best symmetric law **on the same
number of symbols**, not the continuous law sampled at $n$ points.
[lab/circle_finite.py](lab/circle_finite.py) computes it:

| symbols | best symmetric law | continuous law sampled | unrestricted ascent |
|---|---|---|---|
| 24 | $1.9997487$ | $1.99582$ | $1.99964$ |
| 36 | $2.0136405$ | $2.01193$ | $2.01349$ |
| 48 | $2.0185443$ | $2.01755$ | $2.01814$ |
| 60 | $2.0208215$ | $2.02014$ | $2.02049$ |

In each row the 3- and 4-arc codes tie and a heavy search over all
codes found nothing lower. The ascents ran 40 minutes each over all
laws, starting from the sampled law. None of them beat the symmetric
law of its size.

[lab/circle_ripple.py](lab/circle_ripple.py) takes the worst direction
of the second variation, recomputes $\tau$, and searches all codes,
scoring every code found at every amplitude. Change of the quotient
from the best symmetric law:

| symbols, $m$ | 0.005 | 0.01 | 0.015 | 0.02 | 0.03 | 0.05 |
|---|---|---|---|---|---|---|
| 48, 7 | $+0.000014$ | $+0.000057$ | $-0.000170$ | $-0.000523$ | $-0.0012$ | $-0.0025$ |
| 60, 5 | $+0.000002$ | $+0.000006$ | $+0.000014$ | $+0.000025$ | $-0.000202$ | $-0.0010$ |
| 60, 7 | $+0.000014$ | $+0.000058$ | $-0.000250$ | $-0.000612$ | $-0.0012$ | $-0.0025$ |
| 60, 8 | $+0.000001$ | $+0.000004$ | $+0.000010$ | $+0.000018$ | $+0.000040$ | $-0.000102$ |
| 60, 9 | $-0.000084$ | $-0.000169$ | $-0.000791$ | $-0.0015$ | $-0.0028$ | $-0.0055$ |

The quotient first rises quadratically, because the ripple lowers
$\tau$. Then a code that bends with the ripple takes over. Such codes
are about $0.001$ worse at the symmetric law and improve linearly in
the amplitude.

Consequences, all numerical:

* The symmetric law is not a local maximum, so $2.0248814288$ is not
  the exact constant.
* The gains seen are at most $6\cdot10^{-5}$. A nearby local maximum
  would have more tight codes, some of them not one-coordinate, and
  less symmetry. Combined ripples were not tried.
* Arc codes alone are misleading for rippled laws. For the sampled law
  on 96 symbols with $m=5$ and amplitude $0.4$ they give $2.0287$, and
  the search finds a code at $2.0076$.

## 4. Close contacts on the cycles

For a component $P$ with a close neighbour $P'$, let $f$ and $g$ be
the standardized logarithms of the ratios of the $X$ and $Y$
marginals. Put $K=\mathbb Ef^4$ and $J=\mathbb Ef^2g^2$. The
upper-bound session derived $J\le2K/(K+1)$ in the limit of zero
distance. At Hellinger deficit below $0.001$ the 14-symbol cycle has
$K=2.826$, $J=1.474$, against $1.477$, and the 30-symbol cycle has
$K=2.903$, $J=1.488$, against $1.488$. A Gaussian pair with
correlation $1/2$ has $K=3$, $J=3/2$ and equality.

A lower bound for the information of $P$ that uses only $f(x)$ and
$g(y)$ is, for every real $a$,
$$
 I_P(X;Y)\ge\mathbb E_P\bigl[a f(X)g(Y)-\ln M(af(X))\bigr],
 \qquad M(t)=\mathbb E_{P_Y}e^{tg(Y)}.
$$
It is the Donsker–Varadhan inequality on each fibre $X=x$. At the best
$a$ it keeps $0.864$ to $0.872$ of the information for pairs at
deficit below $1/4$ on these two cycles. The six-symbol, $6\times6$ and
$12\times12$ examples cannot test this: their distinct components are
at deficit $0.61$ or more, and their closer pairs are duplicates of one
component.

The kernel $|2\sin((x-y)/2)|^{-2/3}$ on the circle, normalized, gives
exact contacts that are not translates of each other. By Lieb's sharp
Hardy–Littlewood–Sobolev inequality its $3/2\to3$ norm is attained at
the conformal images of the constant, so the components are
$w(x-y)(u_z(x)u_z(y))^{2/3}$ with $u_z$ the Poisson kernel of any point
$z$ of the disk. In the close limit $K=3/2$ and $J=6/5$, again with
$J=2K/(K+1)$. Each component has information $0.8301$. Sources built
from this family have not been studied here.
