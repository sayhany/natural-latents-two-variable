# Composing the optimal contacts: a concave program and an obstruction

This note settles the composition question left open in
[CutMerge, Section 3](../CutMerge.md). Logs are natural.

**Status of the statements.**

* Section 1 is a paper proof.
* Section 2 is computer-assisted. It uses exact rationals and outward
  integer intervals in Python and is separate from the Lean
  submissions. It changes no bound on $C^*$.
* Section 3 is floating point and proves nothing.

## The question

Let $V$ be a stochastic optimum with prior $\pi_i$ and component
marginals $a_i(x)$, $b_i(y)$. Following
[Operators](../Operators.md) put
$A_{ix}=\pi_i^{3/4}a_i(x)p_x^{-3/4}$,
$B_{iy}=\pi_i^{3/4}b_i(y)p_y^{-3/4}$ and
$P_{xy}=p_{xy}/\sqrt{p_xp_y}$. For every nonnegative $\ell^{4/3}$
contraction $L$ with rows $g$, the matrices $LA$ and $LB$ are again
contractions, so
$$
 T\le \mathrm{Comp}(L)=\mathbb E_p\ln\frac{P_{xy}}{\max_g\,[(LA)_{gx}(LB)_{gy}]^2}.
$$
The composition route tries to prove a universal bound by exhibiting
a good $L$. Put $\mathrm{Comp}=\min_L\mathrm{Comp}(L)$. The last
session found local optima near $2.585\,\tau$ on the 34-symbol
example and asked for a lower contraction or a proved lower bound on
a small explicit source.

## 1. A concave program for every assignment

By [the factorization lemma](../Operators.md), $L$ is a contraction
if and only if $L_{gi}\le q_{gi}^{1/4}u_{ig}^{3/4}$ with every
$q_{g\cdot}$ and every $u_{i\cdot}$ a probability vector. The
objective is monotone in $L$, so equality may be assumed. Write
$\rho_{gi}=\pi_iu_{ig}$, so that $\sum_g\rho_{gi}=\pi_i$, and
$$
 m_{gi}=q_{gi}^{1/4}\rho_{gi}^{3/4},\qquad
 \alpha_g(x)=\sum_im_{gi}a_i(x),\qquad
 \beta_g(y)=\sum_im_{gi}b_i(y).
$$
Then $(LA)_{gx}=\alpha_g(x)p_x^{-3/4}$ and likewise for $B$. Since
the negative logarithm of a maximum is a minimum of negative
logarithms, the expectation of the maximum is a minimum over
assignments $\sigma$ of cells to rows. Collecting the powers of
$p_x$ and $p_y$ gives

**Theorem 1.** $\mathrm{Comp}=\min_\sigma\mathrm{Comp}_\sigma$ and
$$
 \mathrm{Comp}_\sigma=-H(p)-H(p_X)-H(p_Y)-2\max_{q,\rho}F_\sigma,
 \qquad
 F_\sigma=\sum_zp_z\,[\ln\alpha_{\sigma(z)}(x)+\ln\beta_{\sigma(z)}(y)].
$$
The maximum is over the product of simplices
$\{\sum_iq_{gi}=1\}\times\{\sum_g\rho_{gi}=\pi_i\}$. The function
$F_\sigma$ is jointly concave in $(q,\rho)$, and
$F_\sigma(t\theta)=F_\sigma(\theta)+2\ln t$.

*Proof of concavity.* Each $m_{gi}$ is a weighted geometric mean,
hence concave and homogeneous of degree one. So are $\alpha_g(x)$
and $\beta_g(y)$, and the logarithm of a positive concave function
is concave. The total mass of the logarithms is two. $\square$

So for a fixed assignment the best contraction is the solution of a
convex problem, and local searches over $L$ can only fail in the
choice of the assignment. Concavity and Euler's relation
$\langle\nabla F_\sigma(\theta_0),\theta_0\rangle=2$ give a
certificate from **any** positive point $\theta_0$:
$$
 \max F_\sigma\le F_\sigma(\theta_0)-2
   +\sum_g\max_i\partial_{q_{gi}}F_\sigma(\theta_0)
   +\sum_i\pi_i\max_g\partial_{\rho_{gi}}F_\sigma(\theta_0). \tag{1}
$$

**Corollary 1 (one row).** The constant assignment has value exactly
$I(X;Y)$, so $T\le\mathrm{Comp}\le I(X;Y)$ at every optimum. Indeed
with one row $\rho_i=\pi_i$, and Jensen with Hölder give
$$
 \sum_xp_x\ln\frac{\alpha(x)}{p_x}\le\ln\sum_im_i
     \le\ln\Big[\big(\sum_iq_i\big)^{1/4}\big(\sum_i\pi_i\big)^{3/4}\Big]=0,
$$
with equality at $q=\pi$, where $\alpha=p_X$ and $\beta=p_Y$.

**Corollary 2 (merged labels).** For a partition of the labels into
groups $C$ take $\rho_{Ci}=\pi_i$ and $q_{Ci}=\pi_i/\pi_C$ on $C$.
Then $\alpha_C=\pi_C^{3/4}\bar a_C$ and the value is the score bound
of the merged centres in the table of CutMerge, Section 3. So the
merged centres are one feasible point of the program and are not
optimal in general.

## 2. A binary law where composition loses a factor above 2.37

Take Olson's symmetric chord with $k=144/25$. With $A=k^2$ and
$y=1728/1145$ the contact equation
$k^3-2yk^2-y^2(k+A+1)=0$ holds exactly. Let
$$
 Q_1=\frac1W\begin{pmatrix}A&y\\y&1\end{pmatrix},\qquad
 Q_2=\frac1W\begin{pmatrix}1&y\\y&A\end{pmatrix},\qquad
 W=A+1+2y,\qquad p=\tfrac12(Q_1+Q_2).
$$
The latent with components $Q_1,Q_2$ and equal weights is the
stochastic optimum of $p$ by
[Olson's binary theorem](../binary/README.md).

**Theorem 2 (computer-assisted).** For this latent every nonnegative
$\ell^{4/3}$ contraction $L$, with any number of rows, satisfies
$$
 \mathrm{Comp}(L)\ \ge\ I(X;Y)\ \ge\ 2.37285\,\mathcal E(V)\ \ge\ 2.37285\,\tau(p),
 \qquad I(X;Y)\ge1.46\,T(p).
$$
Equality holds in the first inequality for the one-row contraction.

*Proof.* Only cells that win matter, so at most four rows are used
and there are fifteen assignments. The constant one has value
$I(X;Y)$ by Corollary 1. For each of the other fourteen,
[check.py](check.py) evaluates the right side of (1) at a rational
point with outward intervals and finds a value above $I(X;Y)$. It
also checks the contact equation and the common-kernel identity
$(Q_1/Q_2)^3=(a_1b_1/(a_2b_2))^2$ exactly, and bounds
$0.41158522997<I(X;Y)<0.41158522998$,
$0.17345540262<\mathcal E(V)<0.17345540264$ and
$T<0.28156195059$. The least bound among the fourteen is
$0.42001121$. $\square$

~~~sh
python3 -B Solution/Structural/compose/check.py
~~~

The points in [points.json](points.json) are untrusted proposals
from `search.py points`. The inequality
$\mathrm{Comp}(L)\ge2.37285\,\tau$ needs only $\mathcal E(V)\ge\tau$
and does not depend on Olson's theorem. That theorem is used only to
say that $V$ is the optimum, so that this is the composition of the
optimal contacts. In floating point the dual norm of the common
kernel is one and the fitted iteration does not move.

**Consequences.**

* On this law $T/\tau\approx1.6233$, while composition gives nothing
  beyond the trivial code. So **no argument that composes the optimal
  contacts with one common positive contraction can prove
  $C^*<2.37285$**. This holds for the sharper inequality
  $T\le\mathbb E\ln(P/D(LA,LB))$ itself, before the Cauchy–Schwarz
  step of [Operators (10)](../Operators.md).
* The sharp binary law of [binary](../binary/README.md) is not an
  obstruction: there the constant code is optimal, so
  $\mathrm{Comp}=T$.
* The obstruction is not about many labels or about cutting. Two
  labels and four cells suffice.

## 3. Floating point

Run `uv run search.py binary` and `uv run search.py cyclic` in this
directory.

**Binary laws.** The `binary` run scans chord laws with
$4.5\le k\le7.5$, off-diagonal ratios $c/b$ from $0.7$ to $1$ and
weights $0.5$, $0.52$, $0.56$. Its largest value of
$\mathrm{Comp}/\tau$ is $2.4026$ at $k=5.85$, $c/b=0.8$ and equal
weights. For $k$ above about $5.83$ another assignment undercuts
the constant one, so $I(X;Y)/\tau$ keeps growing and the composition
value does not. An earlier unrecorded ascent over all binary laws
reached $2.4034$ near $p=(0.4600,0.0418,0.0382,0.4600)$. So the
obstruction of Section 2 is close to the largest available on
binary laws.

**The 34-symbol example.** With the fitted witness of
[the grid](../packing34/grid.txt) and band assignments with $k$ arcs,
the concave program gives

| assignment | score of the code$/\tau$ | $\mathrm{Comp}_\sigma/\tau$ | bound (1)$/\tau$ |
|---|---|---|---|
| constant | 2.5256 | 2.5256 | exact |
| 2 arcs | 2.2754 | 2.6555 | 2.6555 |
| 3 arcs | 2.0144 | 2.5850 | 2.5850 |
| 4 arcs | 2.0252 | 2.8059 | 2.8059 |
| 5 arcs | 2.1870 | 3.2062 | 3.1957 |
| 6 arcs | 2.4406 | 3.7076 | 3.6275 |

So the value $2.585$ of the last session is the global optimum of the
three-arc assignment, up to floating point. It is not the minimum
over contractions: the one-row contraction already gives $2.5256$.
Only band assignments were tried here, so no lower bound for
$\mathrm{Comp}$ on this source is claimed. The gap between a code's
own score and the composition value for the same assignment is at
least $0.38\,\tau$ in every row of the table.

## 4. What this leaves

The loss is in replacing the fitted block marginals of a code by
positive combinations $\sum_im_{gi}a_i$ of the optimal marginals
with weights constrained by $m=q^{1/4}\rho^{3/4}$. On the binary
chord the two optimal marginals are too far apart for any such
combination to match a block marginal of the best code. A route by
composition therefore has to start from other contacts than the
optimal ones, for instance those of a latent on the entropy path, or
to use different contractions on the two sides.
