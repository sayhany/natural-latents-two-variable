# A quantitative bound on the random seed

This note gives a shorter second proof of the grid theorem in
[Sparsity.md](Sparsity.md) and an explicit convergence rate.
The proof is outside Lean. It uses the Poisson process behind
[the shared-race predictor](weighted/README.md), retaining a
distribution on the points. We write $\sigma_K$ for the minimum
original score when the posterior at each cell is on the grid of
denominator $K$. The grid is the same as a hidden uniform seed
on $K$ symbols and $K$ deterministic functions.

For any finite latent with original score $M+B$ and posterior
disagreement $d=\mathbb E_Z[1-\sum_i r_i(Z)^2]$, for
$1<a\le 2$ and $3\le N\le K$ we have
$$
 \boxed{\displaystyle
 \sigma_K\le M+\frac{3a-1}{2}B
       +3d\left[-\ln(1-(2/N)^{a-1})+\frac{N-1}{K}\right].}    \tag{1}
$$
When $K$ tends to infinity this yields, uniformly over all finite
sources with $\tau>0$,
$$
       \frac{\sigma_K}{\tau}\le
             1+\left(\frac32+o(1)\right)\frac{\ln\ln K}{\ln K}.
                                                               \tag{2}
$$
The only structural input needed for this conclusion is $d\le C_0\tau$
for a suitable optimizer. See Section 3 for the constants.

## 1. From weighted Poisson points to a latent

At a fixed posterior $r$ rescale the independent unit Poisson
processes for the labels by dividing times by $r_i$ and superpose.
Write $T_1<T_2<\cdots$ for the resulting unit-rate times and
$L_j$ for their independent marks of law $r$. As in
[EntropyPath.md](EntropyPath.md) take
$$
                W_j=\frac{T_j^{-a}}{\sum_l T_l^{-a}} .
$$
Their total by label is the predictor $Q_i(r)=\sum_{L_j=i} W_j
=r_i^a C_i/\sum_l r_l^a C_l$ for iid positive $1/a$-stable
variables $C_i$ shared among all the posterior vectors.

Choose any probability vector $A$ on the points with entries in
the grid of denominator $K$, using just the times and any extra
independent randomness. In particular $A$ can be chosen independently
of the marks conditional on the times. Use the latent channel
$\widehat r_i=\sum_{L_j=i}A_j$. All the processes and extra
randomness are part of one seed $E$ independent of $Z$. After
averaging out $E$ the channel is $r$. After fixing $E$ it is
a grid channel.

For any predictor vector $u$ with $r\ll u$ we have
$$
 \mathbb E_E D(\widehat r\Vert Q(u))
     = aD(r\Vert u)+\mathbb E_E D(\widehat r\Vert Q(r))
     \le aD(r\Vert u)+\left(1-\sum_i r_i^2\right)
                                        \mathbb E D(A\Vert W). \tag{3}
$$
The equality follows by subtracting the two divergences.
The stable multipliers cancel, the log normalizers have equal
finite expectations, and $\mathbb E\widehat r=r$.

For the inequality, a random map sending point $j$ independently
to label $L_j$ contracts the expected divergence of two fixed
probability vectors by at least the collision factor $\sum r_i^2$.
Here is a proof valid also on countably many points. For
$P_t=(1-t)W+tA$, $0<t<1$, and $f_j=(A_j-W_j)/(P_t)_j$,
the loss of squared norm under the map is
$$
 \frac12\sum_{j,k}(P_t)_j(P_t)_k(f_j-f_k)^2
       \frac{\mathbf1_{L_j=L_k}}{\sum_{l:L_l=L_j}(P_t)_l}.
$$
This is the within-label variance decomposition. The denominator
is at most one. Take expectation over the marks, using the
collision probability for each distinct pair. The original squared
norm equals the double sum without the final fraction since
$\mathbb E_{P_t}f=0$. Multiply by $1-t$ and integrate from zero
to one to recover the KL divergences by the scalar second-derivative
identity for $x\ln x$. All these integrals of nonnegative terms
are valid by Tonelli. Conditioning on $A,W$ proves (3).

Now write $U$ for the label generated using $\widehat r$ and
$E$. The averaged score at fixed seeds is
$$
 I(X;Y)-H(U|E)+2H(U|X,E)+2H(U|Y,E)-3H(U|Z,E).
$$
By $E\perp Z$, $I(U;E)\le I(U;E|X)$ and likewise for $Y$.
Thus this score exceeds the original by at most
$$
 \tfrac32[I(U;Z|X,E)+I(U;Z|Y,E)-B].
$$
Bound the conditional informations by the average divergences
in (3) with $u$ the original row and column predictors. It follows
that
$$
         \sigma_K\le M+\frac{3a-1}{2}B+3d\,\mathbb E D(A\Vert W).
                                                               \tag{4}
$$
This averaging needs no measurability of a minimizing choice of seed,
since the grid optimum is bounded by every fixed-seed score.
Taking $A$ concentrated on point one gives $j(a)$ in the last term,
exactly the original shared-race price for $K=1$. For a general
grid the smallest pointwise price in this scheme is obtained by
minimizing $D(A\Vert W)$ among grid distributions on the first
$K$ points. Indeed exchanging an occupied later point for an
unoccupied earlier one only reduces divergence.

## 2. An explicit point approximation

Restrict $W$ to the first $N$ points, normalize to $\bar W$, and
take $A$ to be empirical frequencies of $K$ independent draws
from $\bar W$. Then
$$
  \mathbb E[D(A\Vert W)\mid W]\le
              -\ln\sum_{j\le N}W_j+\frac{N-1}{K},
$$
since the divergence to $\bar W$ is bounded by the chi-squared
divergence, whose expectation follows from the binomial variances.

Given $T_N=t$, the ratios $U_j=T_j/t$ for $j<N$ are uniform
order statistics on $[0,1]$, independent of $t$, and $U_N=1$.
The expected sum of the later powers given the first $N$ points
is $t^{1-a}/(a-1)$. Jensen's inequality and $\mathbb E T_N=N$
give
$$
 \mathbb E[-\ln\sum_{j\le N}W_j]
       \le\ln\left(1+\frac{N}{a-1}
                       \mathbb E\frac{1}{\sum_{j\le N}U_j^{-a}}\right).
$$
For positive entries $z_j$,
$1/\sum_j z_j^{-1}=\min_{\sum v_j=1}\sum_j v_j^2 z_j$
by Cauchy–Schwarz. This is concave, hence
$$
 \mathbb E\frac1{\sum_{j\le N} U_j^{-a}}
 \le\frac{1}{\sum_{j\le N}(\mathbb E U_j^a)^{-1}}
 \le\frac{N^{-a}}{\sum_{j=1}^N(j+1)^{-a}} .
$$
In fact $\|U_j\|_a\le\|U_j\|_2=\sqrt{j(j+1)/(N(N+1))}$
for $1<a\le2$, also true for $j=N$.
Use the integral from $2$ to $N+2$ in the denominator and replace
$(N+2)^{1-a}$ by $N^{1-a}$ to get the logarithmic term in
(1). This proves the bound.

## 3. Consequence for a fair random seed

Choose a finite optimizer with distinct contacts on each connected
component. Its posterior disagreement is at most $C_0\tau$ by
[the isolation argument](Sparsity.md). Alternatively the explicit
pair calculation in [weighted/](weighted/README.md) at the first
schedule row gives
$$
  0.106583\, d\le1.084 M+0.084 B+0.014\,d ,
$$
since the separation $S\le1$ and is zero on the diagonal. This gives
the concrete choice $C_0=12$ with that computer-assisted input.
The isolation proof of existence does not need this calculation.

For large $K$ take
$$
 N=\lfloor K/\ln K\rfloor,\qquad a-1=\ln\ln K/\ln(N/2).
$$
Then $(2/N)^{a-1}=1/\ln K$ and the bracket of (1) is
$O(1/\ln K)$. This proves (2), using $B\le\tau$.
It follows that $O(\varepsilon^{-1}\ln(1/\varepsilon))$ fair
bits suffice for relative error $\varepsilon$ as $\varepsilon$
decreases to zero. The cost of finding the fixed seed $E$ in
the proof is separate from the random bits used by the final
latent. The estimates do not establish the optimal rate in (2).

