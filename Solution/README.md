# The original twelve-weight proof for C = 5.486599815

See the [current proof and measurements](Structural/NEXT_AGENT.md) for the combined submission. The [earlier theorem](https://github.com/sayhany/a1-natural-latent-constant/blob/bb88df441ff7ba7310d375a046b9ec67953570b1/Solution.lean) described here covers arbitrary finite observation alphabets and arbitrary measurable latent spaces. It uses the pinned reduction to finite latents and connected supports. The proof of the [lower endpoint](#the-lower-endpoint) rules out $C=1.95455$ with a six-symbol law and a binary latent.

The descent starts at weight $5/2$. The first eight weights use the pair inequalities below and reach $C_{5/3}=3.83009593$. The [last four steps](SecondArrival.md) use the time of the first rival in the exponential race, a second way to distribute the information cost, and certificates in the normalized coordinates of a pair of contacts. See [Descent.lean](Descent.lean) for the chain of implications.

## Prior work and scope

* [David Lorell's stoch_to_det](https://github.com/DLorell/stoch_to_det) supplies the theorem at 1771 and the finite information, attainment, dual contact and connected-component infrastructure.
* [Satya Benson's PR #5](https://github.com/DLorell/stoch_to_det/pull/5) introduced the shared exponential race and contact estimates used in this line of proofs.
* [Jeremy Gillen's PR #6](https://github.com/DLorell/stoch_to_det/pull/6) at [7b41957d](https://github.com/DLorell/stoch_to_det/tree/7b41957da9500716102cba323b3a48af0f23751c) proves 9.4. It uses powered predictors on the two coordinates, an entropy ledger and a continuous inequality for pairs of contacts. An earlier independent attempt on this branch also used these ideas. Gillen's work predates that attempt.
* [Alexis Olson's natural-latents](https://github.com/AlexisOlson/natural-latents/tree/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c) supplies the Gamma race price and cap, the [replica identities](https://github.com/AlexisOlson/natural-latents/blob/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c/docs/replica.md), contact moments, and the earlier entropy interpolation with defect correction in [pair charge C](https://github.com/AlexisOlson/natural-latents/blob/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c/docs/pair-charge.md). The current proof replaces the entropy interpolation with a common change of measure and a density-ratio inequality. The selected modules under [Olson](Olson/) adapt this public source and its upstream adaptations to the pinned Lean version and definitions. Their original notices are preserved. See [NOTICE](Olson/NOTICE) and [LICENSE](Olson/LICENSE).
* Olson's [landscape](https://github.com/AlexisOlson/natural-latents/blob/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c/docs/landscape.md) lists an unpublished paper proof at about 6.94486 and an unpublished standalone kernel-verified proof at about 6.94580. The changes described below are relative to the public proofs. No inference about the techniques in unpublished proofs is needed.

## Trading mediation for redundancy

Write $Z=(X,Y)$, $M=I(X;Y\mid L)$ and $B=I(L;X\mid Y)+I(L;Y\mid X)$. The following argument uses nats. For each weight $b$ we minimize $M+bB$ among stochastic latents. The deterministic objective $T$ stays the same throughout. In particular we can round *different* latents when deriving different upper bounds on the same $T$.

For an optimizer at weight $b$, draw $L_1,L_2$ independently from the posterior at $Z$. Write $\mu$ for their pair law and $d$ for the probability that they disagree. For a pair $i,j$ let $P,R$ be the component distributions and $t$ the law of $Z$ given the pair. Put

$$
V(p,q)=\sum_x\frac{(p_x-q_x)^2}{2(p_x+q_x)},\qquad
\Psi(p,q)=\frac{V(p,q)}{1+V(p,q)},\qquad
S_{ij}=\Psi(P_X,R_X)+\Psi(P_Y,R_Y),\qquad S=\sum_{ij}\mu_{ij} S_{ij}.
$$

Zero denominators contribute zero. For each weight, let $a$ be the race exponent. Write $j(a)=a\log\Gamma(1-1/a)-\gamma_E$ for Olson's race price and $e=3\bar j(a)$ for three times its rational upper bound in [Price.lean](Price.lean). The estimates below use $h_a=0.158218$ for $3\le a<4$ and $h_a=0.178294$ for $a\ge4$.

Let $\phi(t)=|t|-1+\exp(-|t|)$, and define

$$
G_s(P,R;t)=\sum_z t(z)\phi(s(\log P(z)-\log R(z))),\qquad
G_s=\sum_{ij}\mu_{ij} G_s(P_i,P_j;t_{ij}).
$$

## The eight weights from $5/2$ to $5/3$

Here $s=(3a-1-2b)/(6a(1+b))$. Write $I_i=I_{P_i}(X;Y)$ and $M_\Delta=\sum_i\mu_{ii}I_i$. The coefficient pair $(\eta_{ij},U_{ij})$ depends on $\min(I_i,I_j)$. Compare this minimum to the three thresholds in `Profile.cut`, starting with the highest. Use the first applicable pair of coefficients. For components below all three thresholds the base coefficients $(\eta,U_0)$ apply. The estimates in [Rounding.lean](Rounding.lean) and [JointPayment.lean](JointPayment.lean) give

$$
\begin{aligned}
T+h_a S+\tfrac32 a\sum_{ij}\mu_{ij}\eta_{ij}G_s(P_i,P_j;t_{ij})
&\le M+\tfrac{3a-1}{2}B+e d+\lambda M_\Delta,\\
g d + M_\Delta
&\le (1+\beta)M+\beta B+\kappa S+
\beta\sum_{ij}\mu_{ij}U_{ij}G_{s_0}(P_i,P_j;t_{ij}).
\end{aligned}
$$

The pair certificates use a fixed slope $s_0$ at each weight. To vary the race exponent independently, [Descent.lean](Descent.lean) takes a factor $u\in[0,1]$ with $us_0\le s$. Monotonicity and the scaling inequality in [BendLoss.lean](BendLoss.lean) give $G_s\ge G_{us_0}\ge u^2G_{s_0}$.

| $b$ | $\beta$ | $\kappa$ | $g$ | $a$ | $\lambda$ | $u$ | $r_b$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5/3 | 0.07325 | 0.045835 | 0.21073 | 3.90649 | 3.4518225 | 0.99999937 | 0.20774923 |
| 7/4 | 0.07177 | 0.055214 | 0.21917 | 4.00003 | 3.22914439 | 1 | 0.11526519 |
| 9/5 | 0.072711 | 0.056457 | 0.224105 | 4.00002 | 3.15804476 | 1 | 0.45584167 |
| 2 | 0.078154 | 0.064691 | 0.242698 | 4.20145 | 2.75573253 | 1 | 0.39694495 |
| 11/5 | 0.082095 | 0.074226 | 0.259905 | 4.46282 | 2.40202375 | 0.99999258 | 0.07791708 |
| 9/4 | 0.082032 | 0.077995 | 0.263869 | 4.60072 | 2.28572692 | 1 | 0.10259218 |
| 7/3 | 0.084604 | 0.08158 | 0.270621 | 4.68113 | 2.18550609 | 1 | 0.17910295 |
| 5/2 | 0.086711 | 0.096416 | 0.281752 | 5.24237 | 1.84921486 | 1 | 0 |

The following pairs give the coefficients for each threshold, with the strongest saving on the left.

| $b$ | High | Middle | Low | Base |
|---:|---:|---:|---:|---:|
| 5/3 | (0.95817693, 23.027394) | (0.90619474, 21.822731) | (0.77133544, 18.697395) | (0.60949556, 14.946755) |
| 7/4 | (0.9572939, 25.280855) | (0.90776623, 23.99868) | (0.7740279, 20.536412) | (0.61449316, 16.406293) |
| 9/5 | (0.95573444, 26.957579) | (0.90665859, 25.675387) | (0.77214899, 22.160972) | (0.61449264, 18.041691) |
| 2 | (0.95251807, 29.505167) | (0.90455329, 28.119902) | (0.77597679, 24.428317) | (0.62480876, 20.126148) |
| 11/5 | (0.94974553, 32.635862) | (0.89528999, 30.787377) | (0.78238975, 26.954839) | (0.63736781, 22.031737) |
| 9/4 | (0.95039637, 35.072871) | (0.89492916, 33.081297) | (0.78745761, 29.262346) | (0.6436516, 24.236889) |
| 7/3 | (0.94858004, 36.987374) | (0.88873113, 34.715154) | (0.78818089, 30.897819) | (0.64721402, 25.546658) |
| 5/2 | (0.95455239, 46.810943) | (0.89244718, 43.765332) | (0.80693405, 39.571789) | (0.67020086, 32.866405) |

Each row has $e\le\lambda g$, $\lambda\kappa\le h_a$ and $\lambda\beta U_{ij}\le 3a\eta_{ij}u^2/2+r_b$. Multiply the second estimate by $\lambda$, add the first and use the scaled estimate above. This gives

$$
T\le A M + D B+r_b G_{s_0},\qquad
A=1+\lambda(1+\beta),\qquad D=(3a-1)/2+\lambda\beta.
$$

[Schedule.lean](Schedule.lean) starts at $b=5/2$, where $r_b=0$, $A\le C_b$ and $D\le bC_b$ for $C_b=3.00956213$. Optimality extends $T\le C_b(M+bB)$ to every finite latent.

At a smaller weight $b$, write $b'$ for the next higher weight and $M',B'$ for the costs at its optimizer. Choose $\delta\in[0,1]$ so that $\alpha'=\alpha(1-\delta s_0)$, where $\alpha=(1+b)/(1+2b)$ and $\alpha'$ is defined at $b'$. [Curvature.lean](Curvature.lean) gives

$$
M'+b'B'+\tfrac12(2b'+1)\delta^2 G_{s_0}\le M+b'B.
$$

The proof tests the supporting kernel at $b'$ on the contact marginals at $b$. The logarithm of the ratio of the test density to the original density has the form $c(z)-\delta s_0\log P_i(z)$. The common term $c(z)$ cancels in differences between labels. The exponential tangent remainder then gives the extra term above using $\phi(\delta x)\ge\delta^2\phi(x)$.

Take weight $v$ on the row inequality and $1-v$ on $T\le C_{b'}(M'+b'B')$. The coefficients are chosen so that $v r_b\le (1-v) C_{b'}(2b'+1)\delta^2/2$. The remaining coefficients are at most $C_b,bC_b$. Optimality again extends the result to every finite latent.

The eight steps give $C_{5/3}=3.83009593$. The [first-rival tests and width certificates](SecondArrival.md) then give $C_1=5.486599815$. Substitute a latent attaining $\tau$ in this last comparison. The proof never has to identify any two choices of optimizer.

## Constructing the weighted optima

Let $\rho=b/(1+b)$ and $\alpha=1/(1+\rho)$. The component cost up to a term depending only on the law of $Z$ is $(1+b)(H(P_X)+H(P_Y))-(1+2b)H(P)$. [Exposed.lean](Exposed.lean) applies a compact convex hull argument to the functions $u(x)^\alpha v(y)^\alpha$ with $u,v$ probability vectors. Maximizing the weighted geometric mean over that hull gives a nonnegative kernel $W$ with

$$
\sum W(x,y)u(x)^\alpha v(y)^\alpha\le 1.
$$

Equality holds at every active pair of the finite convex combination. [Maximize.lean](Maximize.lean) recovers the component laws $P=W(P_XP_Y)^\alpha$, merges duplicates, and establishes full support on the connected component. [WeightedOptimum.lean](WeightedOptimum.lean) uses the kernel to give a common lower bound on the averaged component cost, attained by this family. [Variation.lean](Variation.lean) tests the second derivative of the kernel inequality in two centered marginal directions. It bounds the maximal correlation of each contact by $\rho$.

## Changing the winning probabilities

The predictors use the coordinate posteriors of the optimizer. The exponential race itself uses a different probability vector at each cell. The earlier 5.88215 proof on this branch used the optimizer for both. The new calculation accounts for the change exactly in the logarithmic terms.

Let $r$ be the original posterior at a fixed cell $z$ and $q$ the probabilities used in the race there. The contact equations imply that the change in the two logarithmic fees is

$$
3a\left(D_{\rm KL}(q\Vert r)+s\sum_i(q_i-r_i)\log P_i(z)\right).
$$

The remaining part of the bill depends on the extra clocks appended to each label's first arrival. [Appendage.lean](Appendage.lean) uses Olson's Laplace transform for those clocks and integrates the winning time first. Define

$$
\Phi(v)=\int_0^\infty(1-\exp(-v(1+u)^{-a}))\,du,\quad H(v)=\frac{\Phi(v)}{1+\Phi(v)}.
$$

For a label of probability $x$, the expected log gain is

$$
\int_0^\infty\frac{e^{-v}}{v}\frac{x\Phi(v)}{1+x\Phi(v)}\,dv
\ \ge\ xj(a)+x(1-x)\int_0^\infty\frac{e^{-v}}{v}H(v)^2\,dv.
$$

To bound $j(a)$ from above, [Price.lean](Price.lean) uses Olson's product expansion. With $x=1/(na)$, keep the terms of $-\log(1-x)-x$ through degree seven and bound the rest by $x^8/(8(1-x))$. For terms of degree four and higher we use $n^{-k}\le n^{-4}$. For $n\ge2$, evaluate the factor after extracting $n^{-4}$ at $1/(2a)$. This leaves only the bounds $1.644935$, $1.202059$ and $1.082324$ on $\zeta(2),\zeta(3),\zeta(4)$. The smaller race price reduces the multiplier of the pair charge.

Test the square at $v\mapsto c(1-e^{-v})$. The integral of the squared test with weight $e^{-v}/v$ is $c^2\log(4/3)\le0.28769c^2$. For the cross term, [ErrorIntegral.lean](ErrorIntegral.lean) bounds the integral of $e^{-2v}H(v)/v$ from above by $E_a$. Put $\ell=5/(6a-2)$. The bound follows by integrating the polynomial on the right of

$$
H(v)\le \Phi(v)(1-\ell v)^2+(\ell v)^2
\le\left(\frac{v}{a-1}-\frac{v^2}{2(2a-1)}+\frac{v^3}{6(3a-1)}\right)(1-\ell v)^2+(\ell v)^2.
$$

After division by $v$, integrate each monomial $v^m$ against $e^{-2v}$ to get $m!/2^{m+1}$. For $0\le c\le1/2$ the coefficient $1-2cx$ is nonnegative, so replacing $j$ by the cap in the resulting bill gives the upper bound $x(1-x)(e-d_1 x)$ per label, where

$$
d_1=3\left[2c\left(\bar j(a)-E_a\right)-0.28769c^2\right].
$$

[Shift.lean](Shift.lean) takes a tangent to this cubic at $t_i r_i$, with $t_i$ chosen according to the information of label $i$. At the base level $t_i=1$. At the other levels the exact factors are recorded in [Descent.lean](Descent.lean). [Winning.lean](Winning.lean) sets

$$
v_i=\frac{2(e+d_1)t_i r_i-3d_1(t_i r_i)^2}{3a}-s\log P_i(z),\qquad
q_i=\frac{r_i e^{v_i}}{\sum_j r_j e^{v_j}}.
$$

The resulting improvement includes $3a(\log\mathbb E_r e^v-\mathbb E_r v)$. [BendLoss.lean](BendLoss.lean) bounds the parenthesis below by $\tfrac12\mathbb E_{i,j\sim r}\phi(v_i-v_j)$ for independent labels. The tangent now leaves the following amount for a label of posterior mass $x$ with factor $t$.

$$
R(x,t)=x^2\big[d_1(1-x)-(1-t)^2(e+d_1-d_1 x(1+2t))\big].
$$

Write $o(\eta)=\eta/(1-\eta)$. For $k=o(\eta)$ and $t=|x-y|$, the refined translation estimate in [BendLoss.lean](BendLoss.lean) is

$$
\eta\phi(x)-\phi(y)\le
\frac{kt-\log(1+k(1-e^{-t}))}{1+k}
\le \frac{k t^2}{2+(k+1/2)t}.
$$

The first inequality uses $|x|\le |y|+t$ and the tangent bound on the exponential. For the second, differentiate the difference and use $(2+t)(1-e^{-t})\le 2t$. With $A=3a$ and bias $B(x)=(2(e+d_1)-3d_1x)x$, the charge per label at factor $t$ is $kB(tx)^2/(4A+(1+2k)B(tx))$. The two biases in a pair are nonnegative, so their absolute difference is at most the larger one. The charge is increasing in both $k$ and the bias.

[Shift.lean](Shift.lean) proves that at factor $t=1$ twice this charge is at most $d_1 x$ for $0\le x\le1$ under the conditions

$$
7d_1\le 2e,\quad d_1/2\le k(2e-8d_1),\quad
k(2e-d_1)(2e-2d_1)\le 2A d_1+d_1(2e-d_1)/2.
$$

Multiplying by $x(1-x)$ and summing pays for the base coefficient $\eta$. For any of the three higher levels let $m$ be the threshold and $k$ the odds for that level. We verify a separate inequality on $0\le x\le1$.

$$
  2x(1-x)\frac{kB(tx)^2}{4A+(1+2k)B(tx)}\le R(x,t)+\lambda m x^2.
$$

Clearing the positive denominator and extracting $x^2$ gives a quartic. At a rational point $s_*$ chosen near its minimum the certificate bounds the quartic below by a quadratic with the same value and derivative. Nonpositivity of the discriminant completes the check. The point $s_*$ and the tangent factor $t$ can vary by level and weight.

On a pair, the common odds are at most those for either label, so the individual estimates add. A label at threshold $m$ has $I_i\ge m$, and the extra payment for it is bounded by $\lambda r_i^2 I_i$. Averaging gives the $\lambda M_\Delta$ term.

## A saving from the random seed

Write $E$ for the seed of the shared exponential race with Olson's appended clocks. Let $A=A_E(Z)$ be its winning label. Fix a coordinate $X$, with the same argument for $Y$. For label $i$ use

$$
\pi_i=\Pr[L=i],\qquad u_i(x)=\Pr[L=i\mid X=x],\qquad
q=\frac{\Pr[A=i\mid E,X=x]}{u_i(x)},\qquad
b=\frac{\Pr[A=i\mid E]}{\pi_i},\qquad
f=\frac{Q_i(u(x))}{u_i(x)}.
$$

Here $Q_i(u)=u_i^a C_i/\sum_j u_j^a C_j$ is the powered predictor with appended clock masses $C_j$. The two comparisons in the ledger, for conditional entropy and for mutual information, leave a combined remainder. Put $D(q,r)=q\log(q/r)+r-q$. For $H_\alpha(v,w)=(\alpha/v+(1-\alpha)/w)^{-1}$ use the kernel

$$
K(v,w)=\tfrac{17}{25}H_{1/2}(v,w)
+\tfrac4{25}H_{16/17}(v,w)+\tfrac4{25}H_{1/17}(v,w).
$$

Each harmonic mean is zero when either input vanishes. After expansion in [Balance.lean](Balance.lean) the remainder at each coordinate is the sum over $i$ with weights $\pi_i$, averaged over the seed and $x$ drawn from the component marginal $P_X$, of

$$
\tfrac32 D(q,f)+\tfrac12D(q,b)\ \ge\
\tfrac32 f+\tfrac12 b-2 f^{3/4}b^{1/4}\ \ge\
\tfrac{239}{500}\big[f+b-2K(f,b)\big].
$$

[EntropyGap.lean](EntropyGap.lean) proves the scalar inequality, including the zero mass cases. The earlier $13/2$ version used only $H_{1/2}$ and a coefficient of $4/11$. For $x,x'$ independent under the same component, [Harmonic.lean](Harmonic.lean) proves

$$
\mathbb E_x[f+b-2K(f,b)]\ \ge\
\mathbb E_{x,x'}\left[\frac{f+f'}{2}-K(f,f')\right].
$$

The key is positive semidefiniteness. A pivot identity proves this for $H_{1/2}$. To get $K$ from its Gram representation, replace the vector at $v$ by the sum of that vector and one quarter of the vector at $16v$, and multiply the resulting Gram matrix by $17/50$.

### Integrating three harmonic means

[Stable.lean](Stable.lean) deduces $\mathbb E_E Q_i(u)=u_i/\sum u_j$ from Olson's exact expected log loss. Multiply coordinate $i$ of a probability vector by $r>0$ and normalize. Applying the logarithm tangent to the ratio of the two normalizers gives

$$
(1+(r-1)u_i)^a\le 1+(r^a-1)\mathbb E_E Q_i(u).
$$

Equality at $r=1$ determines the derivative. For two rows $u=u(x)$ and $v=u(x')$ set

$$
c_j^a=\alpha u_i(u_j/u_i)^a+(1-\alpha)v_i(v_j/v_i)^a,
\qquad z_j=\frac{u_j/u_i-v_j/v_i}{u_j/u_i+v_j/v_i}.
$$

The weighted harmonic mean of $f,f'$ equals $Q_i(c)/c_i^a$. [Mix.lean](Mix.lean) therefore gives $\mathbb E_E H_\alpha(f,f')=c_i/(c_i^a\sum_j c_j)$. After combining these identities,

$$
\mathbb E_E\left[\frac{f+f'}2-K(f,f')\right]\ \ge\
c_a\sum_j\frac{u_j+v_j}{2}z_j^2.
$$

Here $c_a=331/1000$ for $3\le a<4$ and $c_a=373/1000$ for $a\ge4$. The following calculation explains how [Power.lean](Power.lean) obtains a uniform comparison. Take $r=3$ or $4$ respectively and set $x=(u_i-v_i)/(u_i+v_i)$, $z=z_j$, $b=2\alpha-1$, $\xi=(x+b)/(1+bx)$ and

$$
D_b=(1+bx)\left(\frac{(1+\xi)(1+z)^r+(1-\xi)(1-z)^r}2\right)^{1/r},
\qquad A_b=\frac{(1-x^2)(1+bz/2)}{1-bx/2}.
$$

With weights $w_j=(u_i+v_i)(u_j/u_i+v_j/v_i)/4$, both $\sum_j w_j A_b$ and $\sum_j w_j(1+xz_j)$ equal one. The power mean inequality and Cauchy–Schwarz bound the expected harmonic mean by $\sum_j w_j A_b^2/D_b$. The three fractions $A_b^2/D_b$, combined with the coefficients of $K$, are bounded by

$$
(1-c_a)(1-x^2)+c_a(1+xz)(1-z^2)-d_a x(1-x^2)(x+z).
$$

Here the right side includes a correction with coefficient $d_a=135/1000$ or $97/1000$ respectively. It vanishes after summing with weights $w_j$, since $x(x+z_j)=(1+xz_j)-(1-x^2)$. This lets us raise both values of $c_a$ used at the earlier bound of $5.744646$.

For each fraction the proof adjusts this common bound by a polynomial. The adjustments cancel in the weighted sum. Raising to power $r$ reduces each comparison to polynomial inequalities. [PolynomialBox.lean](PolynomialBox.lean) covers the square by triangles, maps subregions to nonnegative coordinates and proves the required coefficient signs. [Radix.lean](Radix.lean) and [Digits.lean](Digits.lean) justify checking many coefficients at once by integer arithmetic in the Lean kernel. A bit reserved in each digit detects borrowing, and the proof checks the degree and coefficient limits. Boundary values follow by continuity of the polynomial inequalities.

### Changing the conditioning of the labels

Interchange $x,x'$ and then $i,j$ in the sum. This first gives two labels sampled independently given $X=x$. For the second observation, write $T=(P_X-R_X)/(P_X+R_X)$ evaluated under the midpoint law $(P_X+R_X)/2$. It has mean zero and second moment $V=V(P_X,R_X)$. For each $|y|<1$, [Projection.lean](Projection.lean) shows

$$
\mathbb E\left(\frac{T-y}{1-Ty}\right)^2\ge\frac{V}{1+V}.
$$

The proof uses $|\mathbb E T^3|\le V(1-V)$ and a tangent to the inverse square. Set $y$ to the ratio at the first observation to bound the average of $z_j^2$.

Finally $1-\Psi$ is positive semidefinite by a geometric series in the harmonic kernel. Conditional covariance in [Channel.lean](Channel.lean) then allows the labels drawn given $X$ to be replaced by labels drawn given $Z$. Multiplying $239/500$ by $c_a$ gives $h_a$. [Account.lean](Account.lean) and [Source.lean](Source.lean) sum the inequalities under the original law and account for unused coordinate symbols.

## Information in a pair of draws

[PairCharge.lean](PairCharge.lean) proves, for every distinct pair of contacts and every $t$ absolutely continuous with respect to both, that

$$
\frac{I_P(X;Y)+I_R(X;Y)}2+\beta(\mathcal J(P,R;t)+U_{ij} G_{s_0}(P,R;t))+\kappa S_{ij}
\ \ge\ g,\qquad
\mathcal J(P,R;t)=\frac{D_{\rm KL}(t\Vert P)+D_{\rm KL}(t\Vert R)}2+I_t(X;Y).
$$

The two terms in the average of $\mathcal J$ are $I(L_2;Z\mid L_1)$ and $I(X;Y\mid L_1,L_2)$. By the chain rules in Olson's replica calculation their sum is

$$
M+B-I(L_1;L_2\mid X)-I(L_1;L_2\mid Y)\le M+B.
$$

[Replica.lean](Olson/Replica.lean) proves the inequality with both terms retained. [Payment.lean](Olson/Payment.lean) identifies it with the weighted sum including the diagonal. The sum of the first term in the pair charge over distinct labels is exactly $M-M_\Delta$. Keeping this subtraction provides the budget for the larger coefficient of $G_s$.

### The singular value of an overlap

Put $m=\sqrt{PR}$ entrywise, $h=\sum m$, and $A=\sqrt m$. Let $\sigma$ be the largest singular value of $A$. The logarithm bound in [JointPrice.lean](JointPrice.lean) gives

$$
\mathcal J\ge -2\log \sum_{x,y}A_{xy}\sqrt{t_X(x)t_Y(y)}
\ge -2\log\sigma \ge -\log h+(1+q)e-\frac{q^2}{2},
\qquad e=\frac{h-\sigma^2}{h}.
$$

Here $q\ge0$ can be chosen separately on each interval. The earlier $6.76$ proof on this branch used a sum over rectangles. Here [Leading.lean](Leading.lean) extracts maximizing unit vectors $f_0,g_0$ and decomposes $A=\sigma f_0g_0^\top+R_0$. For arbitrary marginal tests $F,G$, write

$$
x=\sum mFG,\qquad d_0=\sum m(F+G)/2,\qquad
n=\sum m(F^2+G^2)/2,\qquad J'=\sum mF^2G^2.
$$

[Singular.lean](Singular.lean) proves for all $b\ge 0$ that

$$
e \ge 2b(x-d_0^2/h)-2b^2(n^2+hJ').
$$

The key is to split $x$ at $y=\sigma\sum AFG f_0g_0$. Projecting $AFG$ off the leading direction gives $(x-y)^2\le e(hJ'-y^2)$. The marginal identities from $R_0g_0=0$ and $R_0^\top f_0=0$ give $(y-d_0^2/h)_+^2\le e(n^2+y^2)$. The terms in $y^2$ cancel in the final bound.

### A common measure for the two contacts

Write $\rho=m/n$. For a marginal likelihood ratio $R_X/P_X=z^{2(m+n)}$ put $k=(z^n-1)/(z^n+1)$ and $s=(z^{2m}-1)/(z^{2m}+1)$. Define $\ell,u$ similarly on the other coordinate. [Ratios.lean](Ratios.lean) gives finite measures $N,A,B'$ satisfying

$$
P=N(1-k)^2(1-\ell)^2,\quad P_X=A(1-k)^2(1-s),\quad P_Y=B'(1-\ell)^2(1-u).
$$

The equations for $R$ have plus signs throughout. This makes several averages polynomial. Define $H(f)=(\int f(k,s)dA+\int f(\ell,u)dB')/2$ and $w=H(k^2)$. The contacts are distinct, so $w>0$. [Width.lean](Width.lean) uses moments scaled to stay bounded near zero, including

$$
K=H(k^4)/w^2,\quad J=\int k^2\ell^2\,dN/w^2,\quad
d_0=(\rho w-\int k\ell\,dN)/w^2.
$$

* [Covariance.lean](Covariance.lean) applies the correlation tests to $k(1-\sigma\eta k)/(1+\sigma k)$, and similarly for $\ell$. The denominators cancel. Averaging over the two contact signs $\sigma$ leaves even total degrees.
* [OverlapTest.lean](OverlapTest.lean) uses the bounded coordinates as spectral tests. [Discrimination.lean](Discrimination.lean) gives affine bounds for separation in terms of the fourth moment.
* [Information.lean](Information.lean) compares $N$ to $A\otimes B'$ through a scalar density ratio. Two univariate logarithmic terms account for the difference from the mean contact information. [LogCorrection.lean](LogCorrection.lean) controls these terms. [Panel.lean](Panel.lean) interpolates polynomial inequalities for the density ratio. The coefficient tests at the three quadratic Bernstein indices suffice because the inequalities are linear in the test polynomials.

### A lower bound for each component

For $w\le0.11$, [Individual.lean](Individual.lean) bounds $I_P$ and $I_R$ separately. For each law use the inequality

$
p\log(p/q)+q-p\ge 2v(p-q)-v^2(2p+4q)/3
$

with $p$ the joint mass, $q$ the product of the marginal masses, and $v=(3a_0/w)k\ell/((1+\sigma k)(1+\sigma\ell))$ for the corresponding sign $\sigma$. The three choices of $(W,a_0)$ are $(0.045,0.045)$, $(0.085,0.04)$ and $(0.11,0.02)$. Each provides a lower bound on both components' information whenever $w\le W$.

Put $x=wd_0$, $c=1+2\rho$, and let $t$ be the signed third moment $\sigma H(sk^2)/w$ with $|t|\le2x$. The expression

$$
t-w(c-2x+t)^2-2a_0(1+t)^2
$$

is smallest at $t=-2x$. There it is at least $-wc^2-2a_0-(2-5.6a_0)x+16wx$, using $x\le0.3$ and $c-2x\ge2$. After substitution the information is at least

$$
6a_0\big(\rho-2a_0-wc^2+(w-a_0)(J-d_0)
          -(a_0+(2-5.6a_0)w-16w^2)d_0\big).
$$

Take a tangent to the positive quadratic term at $w=W$. At zero use the upper bound $J-d_0\le(1-\rho)c^2$. At $W$ use the lower bound $J-d_0\ge\mathrm{floor}\,K$ from the profile. Interpolation gives the threshold in `Pair.threshold`. At widths above 0.11 the proof uses only the base coefficient.

### Charging the change in the race

On each interval [TiltPrice.lean](TiltPrice.lean) assigns a fraction $\theta$ of the joint price to a different estimate. For $D\ge 0$ and $\theta D\le U_{ij}$, a logarithm tangent at $r>0$ gives

$$
\mathcal J+D G_{s_0}(P,R;t) \ge
1+\log r-r\sum_z \sqrt{P(z)R(z)}
  \exp\left(-D\phi(s_0(\log P(z)-\log R(z)))\right).
$$

With $u=|k+\ell|$, [Tilt.lean](Tilt.lean) gives $|\log R-\log P|\ge4u(1+u^2/12)$ on the support. This follows by subtracting the linear and cubic terms from $2\log((1+k)/(1-k))$ and using monotonicity and oddness of the remainder. The inequality $\phi(x)\ge 18x^2/(6+|x|)^2$ follows by a derivative test. For $y\ge0$ set $P(y)=60+36y+9y^2+y^3$ and $Q(y)=60-24y+3y^2$. We use

$$
 e^y\ge P(y)/Q(y),\qquad
 \frac{d}{dy}\frac{e^y Q(y)}{P(y)}=\frac{3y^5 e^y}{P(y)^2}\ge0.
$$

Here $Q(y)=12+3(y-4)^2>0$. The resulting rational function $f(u)$ makes $u^2 f(u)$ a lower bound for $\theta$ times one minus the exponential in the sum.

Set $x=k\ell$. The relations

$$
u-1\le x\le u^2/4,\qquad
(1-k^2)(1-\ell^2)=(1+x)^2-u^2
$$

let us use the quadratic term in the overlap. At each $u$, put $L=u-1$, $H=u^2/4$ and define the symmetric expression

$$
Q(v,w)=((1+v)(1+w)-u^2) f(u)-a_0-c_0(v+w)+b_0u^2.
$$

It is affine in each argument. Nonnegativity at $(L,L),(L,H),(H,H)$ implies $Q(x,x)\ge0$ by two linear interpolations. The first test follows by completing the square from $a_0\le2c_0$ and $c_0^2\le b_0(2c_0-a_0)$. [Band.lean](Band.lean) checks the other two univariate polynomial inequalities after clearing denominators, with independent subdivision points. The saving in the overlap sum is at least

$$
\int u^2\big(a_0+2c_0 k\ell-b_0 u^2\big)\,dN.
$$

The last expression uses only moments already controlled in the pair estimate. The fraction $1-\theta$ of the price still supplies the singular-value correction.

### Bounding the entropy integrand

[LogFit.lean](LogFit.lean) uses a degree-five numerator and a degree-four denominator to bound $q \log q-q$ from below for every density ratio $q\ge0$. The approximation was chosen near $0.03$, $0.365$, $1$, $2$ and $23$. The proof checks the rational coefficients directly. It differentiates the remainder of a Gauss–Radau lower bound on $\log x$ and applies that bound at $x=q/2^s$ for a suitable integer $s$ on each of twelve intervals. For an interval $[a/l,b/m)$, substitute

$$
q=\frac{a+bz}{l+mz},\qquad z\ge0.
$$

The last interval uses $m=0$. After clearing positive factors, the difference to be checked is a polynomial of degree at most nine with nonnegative coefficients. The proof treats $q=0$ separately. The logarithm at each overlap tangent can also be rescaled by a power of two.

### Checking a continuum of widths

[Domain.lean](Domain.lean) makes the combined inequality affine in $J$ and checks the sign of its coefficient. After substituting the lower bound on $J$, we keep the exact quadratic terms in the expectation under the product law. For the three remaining variables the interpolation identity has the form

$$
F((1-t)x+ty)=(1-t)F(x)+tF(y)+t(1-t)R(x-y).
$$

Here $R$ is a sum of nonnegative multiples of $(\Delta d_0)^2$, $(\Delta K)^2$ and $\Delta d_0\Delta K$. In each interpolation either one difference vanishes or $d_0$ is held at a fixed nonnegative multiple of $K$. This proves that eight corner tests suffice for each rectangle in $(w,K)$, where $K=H(k^4)/w^2$.

[Coverage.lean](Coverage.lean) joins rectangles along either axis. The bound $wK\le1$ allows the last rectangle in a column to finish at a smaller upper limit on $K$. The certificates cover $0\le w<15/64$ and all possible $1\le K\le8$.

For $w\ge15/64$ [Coverage.lean](Coverage.lean) uses the logarithm tangent at 16 and $S_{ij}\ge4w$. Within each interval [Checks.lean](Checks.lean) maps the interval to the nonnegative half-line and certifies coefficient signs after clearing denominators. [CurveChecks.lean](CurveChecks.lean) also checks bounds on the marginal curve, reducing by inversion to $z\ge1$.

The interval data in [Verified](Verified/) were found by numerical optimization and rounded to integers. Lean checks the polynomial identities, the sums of squares and the signs with exact arithmetic. The proof does not need to execute the search or trust its output.

## The lower endpoint

[Satya Benson](https://github.com/satchlj/stoch-to-det-lower/tree/15ae7daefa1e82da6c0048abe0307fbb484451e5) reports a stronger numerical endpoint of $1.960073002187$ on a $12\times12$ alphabet. Benson's proof uses compiler-backed evaluation for some of the large finite checks. This challenge restricts the permitted axioms. The proof here uses a smaller witness, with all integer inequalities evaluated in the kernel. It follows Benson's ideas of pricing cells, using separate row and column inequalities, and taking tangents to the mass term.

The search started by aggregating consecutive rows and columns of Benson's data into blocks of sizes $1,2,3,3,2,1$. We then optimized the six-symbol law, mixture components and prices together, adding constraints for masks found by linear programming. [LowerData.lean](LowerData.lean) contains the resulting integer counts with denominator $10^9$, cell prices, and all dual solutions needed to check the result. The proof is independent of the optimizer.

Write $E(q)=-\sum_z q_z\log q_z$ for a possibly unnormalized array of masses. Each label of a deterministic function selects a subset of cells. For its restriction $q$ of the law $p$, put $m=\sum_z q_z$. That label contributes

$$
2E(q_X)+2E(q_Y)+m\log m.
$$

[LowerScore.lean](LowerScore.lean) shows that summing these contributions and subtracting $E(p)+E(p_X)+E(p_Y)$ gives exactly the deterministic score in nats. It also evaluates the measurable stochastic latent formed from two equally likely components.

[LowerMasks.lean](LowerMasks.lean) shows how to bound every label contribution below by the sum of its selected cell prices.

* For $m\le 1/4$, nonnegativity of mutual information gives the lower bound $2E(q)+m\log 4$, which can be checked cell by cell.
* For $m\ge 1/4$, use $m\log m\ge (1+\log t)m-t$ for an appropriate $t>0$, or $m\log m\ge -m\log 4$. Split the linear coefficients between the rows and columns. A proposed budget for each row or column is checked on every six-bit pattern compatible with the case. The sum of budgets must pay the intercept.
* The decision tree branches on membership of specific cells, beginning with the two opposite diagonal corners. Reversing both coordinates lets the two one-corner branches use the same 13 certificates. The other two branches take one certificate each.

[LowerLog.lean](LowerLog.lean) proves the bounds from an odd power series through degree 21 after extracting a power of two. [LowerUnits.lean](LowerUnits.lean) accounts for integer scaling and rounding. [LowerFinal.lean](LowerFinal.lean) compares the scores. In nats, the deterministic score is at least $0.4282017357997014080$ and the stochastic score is at most $0.2190789347417934022$. The strict comparison rules out $39091/20000$ in the challenge's units as well.

## Scope of the numerical evidence

A December 2026 research note from Fable 5.2 supplied by the requester studied the earlier $20/3$ proof. It estimated a limit near $6.41$ for the calculation that discards the entropy gaps. The $S$ and $G_s$ terms above change that calculation. The note also highlighted the contact identity for log ratios. The Gibbs argument here uses its weighted version to change the probabilities in the race. The estimate from the note is numerical and plays no role in the proof. The note pointed out the contribution of equal label draws. This proof uses its component information term to increase the gain from changing the winning probabilities. The note also proposed merging labels by a shared race on the conditional distribution of the second draw given the first. Experiments with that proposal are separate from this theorem. Controlling the cost of merging and the probability of splitting a pair simultaneously remains an obstacle.

The [continuation notes](Research.md) describe the marginal-information accounting, the additional entropy term, and the numerical tests toward $C\le5$.

The optional [numerical search](Search/README.md) reconstructs the integer tables for the 92 width groups in the last four steps. All data needed for verification is already in the Lean files.

Run `scripts/check.sh` to build the solution, check the statement and axioms, and replay the declarations in a fresh kernel.
