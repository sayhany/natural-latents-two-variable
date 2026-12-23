# The last four weights in the original proof

For the current descent, see [the combined proof](Structural/NEXT_AGENT.md). In the original proof, the [first eight steps](README.md) give $T\le 3.83009593(M+\tfrac53B)$ for every finite latent on a connected component. Here $T$ is the optimal deterministic error, $M$ is the conditional mutual information and $B$ is the sum of the two redundancy terms. This note describes the argument from that bound to weight one.

## Where the gain comes from

Suppose the predictor at $X$ gives labels $i,j$ similar probabilities. Its clock for $j$ might beat the clock for $i$ by a large margin. In some cells the actual race could then hardly ever select $i$. A predictor can discount $i$ when this happens. The proof has to account for every occasion when $i$ still wins. Looking only at the earliest rival makes the discounts for different rivals disjoint.

Fix the observation $X=x$. Write $u_i$ for the posterior at $x$, $q_i$ for the probability of winning at the full observation $z=(x,y)$ and $E_i$ for the independent unit exponential clocks. At predictor times $\tau_i=E_i/u_i$, [RankTest](RankTest.lean) chooses $j$ strictly first among labels other than $i$ and tests $l\le\tau_j/\tau_i<r$. This includes both orders of arrival. On the event that $i$ wins the actual race, $\tau_j/\tau_i$ is at least $q_j u_i/(q_i u_j)$.

For a test of size $f>0$ the charge is

$$
\min\{10,-\log(1-\exp(-3\tau_i/(8f)))\}.
$$

Conditionally on a win, the time left on the rival's exponential clock is again exponential. Bounding its density by one costs the length of the allowed interval. Integrating in the winning time using [FeeMean](FeeMean.lean) and [RankCost](RankCost.lean) bounds the unconditional expense on wins by

$$
q_i u_j f \left(r-\max\left\{l,\frac{q_j u_i}{q_i u_j}\right\}\right)_+.
$$

The gain in the predictor inequality uses the same clocks. [RankCredit](RankCredit.lean) integrates lower bounds over adjacent subintervals and obtains a credit of the form $u_i u_j(g-t u_i)$. [RankGap](RankGap.lean) allows a factor $9/10$ of that credit alongside the harmonic estimate. [RankReserve](RankReserve.lean) pays for the term in $t$ from the diagonal component information. The test can be skipped, and is used only above a threshold on the component information.

## Moving the estimate to posterior pairs

Let $P,R$ be the laws given $i,j$, and let $J$ be the observation law given these two labels in independent posterior draws. The expense above uses the tilted rates $q$. [RankPlan](RankPlan.lean) bounds the threshold from below using

$$
\log(P_X/R_X)-(1-s)\log(P/R)-\mathrm{loss}
$$

as a lower bound for its logarithm. Here $s=(3a-1-2b)/(6a(1+b))$ and $a$ is the race exponent. [RankDebit](RankDebit.lean) converts the expense into a charge $H$ at the original rates. It uses the part of the exponential tangent remainder left after the tilt estimate. In detail, with $\phi(v)=|v|-1+\exp(-|v|)$, for $0\le z_0<1$ one has

$$
e^v z_0^2 \le -2(z_0+\log(1-z_0))+e^v-1-v-\phi(v).
$$

For a fixed ordered pair and coordinate, [RankTransfer](RankTransfer.lean) accepts any $h$ with

$$
cP_X(x)(e^{h(x)}-1)
\le \tfrac9{10}P_X(x)g(x)-\sum_y P(x,y)H(x,y).
$$

The variational inequality for relative entropy then gives a contribution

$$
c\left[D(J\Vert P)-D(J_X\Vert P_X)+\mathbb E_{J_X}h\right].
$$

The difference of divergences is the conditional relative entropy inside the fibers. The same argument applies to $Y$. [Peak](Peak.lean) retains a coordinate-dependent surplus from the harmonic comparison, and [PeakCredit](PeakCredit.lean) shows how to combine it with the test. [RankSum](RankSum.lean) puts the estimates together in `pair_race`.

There is also a choice of where to spend $M$. On the $P$ side of each pair the usual charge is $I_P(X;Y)$. The alternative is the mean over the two axes of

$$
\mathbb E_{J_X} D(P_{Y\mid X}\Vert P_Y)
\quad\text{and}\quad
\mathbb E_{J_Y} D(P_{X\mid Y}\Vert P_X).
$$

Summing over the other label restores the original observation law given the first label. Thus the new charge also averages to $M$, as proved in [RowPayment](RowPayment.lean). Both charges appear with nonnegative coefficients in [Campaign](Campaign.lean). The alternative can be higher on pairs that are expensive to round.

## Certifying a pair inequality on the full domain

For each distinct pair the aim is to pay three times the Gamma price cap. [Campaign](Campaign.lean) defines the precise inequality in `Campaign.Paid`. It adds the two information charges, the harmonic and tilt estimates, the conditional divergences and tests, and a saving from the next weight. For the last term [MergeTotal](MergeTotal.lean) tests the next supporting kernel on mixtures of the two sets of marginals. [ExtraTilt](ExtraTilt.lean) also uses the comparison at the original marginals.

Here is how the finite checks can work with arbitrary alphabet sizes. Set $\rho=b/(1+b)$, $\alpha=1/(1+\rho)$, $X_0=(\alpha/2)\log(P_X/R_X)$, $x=\tanh X_0$, $u=\tanh(\rho X_0)$, and define $y,v$ on the other coordinate in the same way. There is a probability law $N$ with marginals $A,B_0$ such that

$$
P=\frac{N(1+x)(1+y)}{1+\sigma},\qquad
R=\frac{N(1-x)(1-y)}{1+\sigma},\qquad
\mathbb E_N[y\mid X]=u,\quad \mathbb E_N[x\mid Y]=v.
$$

The width $\sigma=\mathbb E_A[xu]=\mathbb E_{B_0}[yv]$ lies strictly between zero and one. See [Coordinates](Coordinates.lean) and [Normalized](Normalized.lean). For $\rho=m/n$ the two contrasts on an axis can be parametrized by powers $r^n,r^m$ of one positive real. This gives a rational curve for each weight.

* [Obstruction](Obstruction.lean) converts a failed payment into a positive linear functional on cells with fixed width and fixed minimum component information.
* [CellClaim](CellClaim.lean) and [CellSlack](CellSlack.lean) combine lower bounds with marginal identities and covariance estimates. [CellGram](CellGram.lean) uses quadratic lower bounds in square roots of densities and two small positive semidefinite matrices. This covers the full range of density values at a cell.
* [RayAtlas](RayAtlas.lean) uses one common interpolation on each axis, including the reflected half of the curve. [Fixed](Fixed.lean) supplies the arithmetic for rigorous logarithm bounds. The tables contain integer witnesses for the inequalities.
* [Endpoints](Endpoints.lean) proves a whole width interval by comparing slopes. If a payment failed inside it, the left certificate would have positive average slope and the right one negative. The comparison rules out those two signs together. Only the slopes need to be compared, so the other coefficients can be chosen independently at the two ends.

For each weight, [Widths](https://github.com/sayhany/a1-natural-latent-constant/tree/bb88df441ff7ba7310d375a046b9ec67953570b1/Solution/Widths) contains a separate argument next to zero and 23 groups covering 48 further intervals. The 71 endpoint matrix checks per weight include shared endpoints within each group. The [numerical search](Search/README.md) is outside the proof. Lean checks the witnesses by exact arithmetic and joins the intervals before applying the descent theorem. For example, see [W100Near](https://github.com/sayhany/a1-natural-latent-constant/blob/bb88df441ff7ba7310d375a046b9ec67953570b1/Solution/Widths/W100Near.lean), [W100Part01](https://github.com/sayhany/a1-natural-latent-constant/blob/bb88df441ff7ba7310d375a046b9ec67953570b1/Solution/Widths/W100Part01.lean) and [W100](https://github.com/sayhany/a1-natural-latent-constant/blob/bb88df441ff7ba7310d375a046b9ec67953570b1/Solution/Widths/W100.lean).

## Exact descent

For consecutive weights $b<b'$, take optimizers at both weights and denote their costs by $M,B$ and $M',B'$. The theorem `Campaign.transferred` in [ExtraTilt](ExtraTilt.lean) gives

$$
T+\gamma(M'+b'B')\le (A+\gamma)M+(D+\gamma b')B.
$$

Given $T\le R(M'+b'B')$ for $R=C_{b'}>0$, it suffices to choose

$$
C_b\ \ge\ \frac{R}{R+\gamma}\max\left\{A+\gamma,\frac{D+\gamma b'}{b}\right\}.
$$

The four exact steps in [Descent](Descent.lean) are

| $b$ | $A$ | $D$ | $\gamma$ | $C_b$ |
|---:|---:|---:|---:|---:|
| [3/2](Widths/W150.lean) | 5.8028135463 | 4.75934025819 | 23.66928036754 | 4.104854806 |
| [4/3](Widths/W133.lean) | 6.77327705821 | 4.42082139532 | 27.66128809382 | 4.449671171 |
| [7/6](Widths/W117.lean) | 7.62887337912 | 4.3276357521 | 27.43629914119 | 4.893327246 |
| [1](Widths/W100.lean) | 8.59051755721 | 4.32365213086 | 25.60119255807 | 5.486599815 |

Optimality at each weight extends the inequality to all finite latents. The reduction in [Solution.lean](../Solution.lean) then gives the claimed bound on the full domain.
