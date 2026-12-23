# A smaller logarithmic cost on sparse supports

This paper proof complements the [fixed-rate theorem](Rate.md) and
[dimension-free tensor stability](Stability.md). The cycle test
distinguishes two regimes, even at the level of the **unrestricted**
deterministic optimum. In the absence of a cycle obstruction, there
is a construction that saves a positive multiple of $\ln n$ over the
one-dimensional codebook. The precise coefficient in this regime
remains open.

Fix a connected finite law $p$ with strict gap $T>\tau$. Use the
notation of [Rate](Rate.md). For $R>0$ take the corresponding
stochastic optimizer of rate $r=\min(R,R_*)>0$, and put
$\lambda=-D'(R)$, $k=3+\lambda$, $b=k/2$. Write
$\pi_i,P_i$ for its positive priors and conditional laws. The
support is $S$, and $P_i=w(P_{iX}P_{iY})^{1/b}$ on $S$. All
ratios below are on the used cells.

**Theorem.** If every alternating cycle sum of $\ln(w/p)$ vanishes,
then
$$
       U_n(R)\le T_n(R)
       \ \le\ nD(R)+(1+\lambda)\ln n+O_{p,R}(1).              \tag{1}
$$
Otherwise the sharp coefficient for both constraints is
$(3+\lambda)/2$ by [Rate](Rate.md). Since $\lambda<1$ the two
ranges are disjoint. In particular for the unweighted problem,
$$
 \begin{array}{ll}
  T(p^n)-n\tau=\tfrac32\ln n+O_p(1)
         &\text{if the cycle test succeeds},\\
  T(p^n)-n\tau\le\ln n+O_p(1)
         &\text{if all the cycle sums vanish}.
 \end{array}                                                  \tag{2}
$$
The lower bound of order $\ln n$ in either regime, including
for fractional partitions, follows from [Stability](Stability.md).
The distinction in (2) therefore detects exactly whether any
optimal kernel passes the cycle test. It also shows that different
choices of a weighted optimal kernel cannot change this dichotomy.

For a small illustration use the three cells $(0,1),(1,1),(1,0)$
with masses $2/5,1/5,2/5$. The absolute correlation of the bits
is $2/3>1/2$, so the constant latent is suboptimal by the
second variation of the hypercontractivity test. The support is
connected, hence $T>\tau$ by [the equality criterion](Equality.lean).
It has no cycles. In contrast any full-support connected strict-gap
instance lies in the first case.

## 1. Unrestricted number of hard labels

On a connected graph a field with zero alternating cycle sums has
the form of a row potential plus a column potential, as one sees
by assigning potentials along a spanning tree. Hence
$$
  \ln(P_i(x,y)/p(x,y))=a_i(x)+b_i(y),                           \tag{3}
$$
with $a_i=(1/b)\ln P_{iX}+A(x)$ and
$b_i=(1/b)\ln P_{iY}+B(y)$ for common potentials $A,B$.
In this section use $\lambda=0$ and any optimal latent.

There is a direct proof of the upper bound in (2). Take independent
copies of the mixture. Given the latent word $i^n$ and the input,
release the two scalars
$$
  C_X=\sum_j a_{i_j}(X_j)-E_X,\qquad
  C_Y=\sum_j b_{i_j}(Y_j)-E_Y
$$
using independent unit exponentials independent of everything
else. Conditional on the word and these scalars, the input is the
original product law restricted to the two separate superlevel
sets. Indeed the likelihood ratio (3) cancels against the two
conditional densities. There are finitely many different restrictions,
which gives a fractional partition. Write $V$ for the word
and $C=(C_X,C_Y)$. The score increases by
$$
 3I(Z^n;C|V)-2I(X^n;C|V)-2I(Y^n;C|V)
 \ \le\ I(X^n;C_X|V)+I(Y^n;C_Y|V).
$$
Use the conditional independence of the two releases given input
and word. Each term is at most $\frac12\ln n+O_p(1)$ by the scalar
entropy bound used in [IndependentCopies](IndependentCopies.md):
the noise has differential entropy one and the variance of each
release conditional on any word is $O(n)$. Rounding a fractional
partition costs at most three nats. This proves the second line
of (2).

## 2. A two-dimensional codebook

For (1) use (3) at the specified weight. Define the vector
$\ell(i,z)=(a_i(x),b_i(y))$ and its joint mean $\mu=(\mu_X,\mu_Y)$.
Then $\mu_X+\mu_Y=r$. We need two nondegeneracy facts.

* On **each** side there is a letter $i$ for which its potential
  is nonconstant on that endpoint alphabet. If, for example,
  every $a_i$ were constant, their common row potential in (3)
  would force all $P_{iX}$ to be identical by normalization.
  The norming equation then forces identical $P_{iY}$ and identical
  components, contradicting $r>0$.
* The differences $\ell(i,z)-\ell(j,z)$ over all $z,i,j$ span
  $\mathbb R^2$. Otherwise there is a fixed nonzero linear
  combination of the two marginal log ratios that vanishes on
  every edge for every pair $i,j$. If its first coefficient is
  nonzero, connectivity makes the row log ratio constant, hence zero
  by normalization. The other case treats columns. This is the
  same contradiction.

Call a word good if on each side it has at least $\gamma n$
occurrences of letters with nonconstant potential there, for a
small fixed $\gamma>0$. Take $m=\lfloor e^{nr}\rfloor$ independent
prior words. For each input $z^n$ choose the index of a good
word minimizing
$$
 \left\|\sum_j\ell(i_j,z_j)-\theta\right\|_\infty,\qquad
 \theta=n\mu-\tfrac12(\ln n)(1,1),                            \tag{4}
$$
breaking ties by the least index. If there is no good word choose
the first. We prove that the expectation of (4) over inputs and
books stays bounded.

Condition on a string $z^n$ and first draw one word with product
posterior probabilities $r_i(z)=\pi_i P_i(z)/p(z)$. Write
$D=\sum_j \ell(i_j,z_j)$ and $d=\mathbb E_{\rm post}D$. Restrict
to input types sufficiently close to the source law. Then all used
cells have at least a fixed positive frequency and
$\|d-n\mu\|\le\epsilon n$ for any specified small $\epsilon$.
Exceptions have exponentially small probability, and
$\mathbb E\|d-n\mu\|^2=O(n)$ without restriction.

There are constants $c,C,H,\eta>0$ such that uniformly here
$$
 \Pr_{\rm post}(\text{good},\ \|D-s\|_\infty\le H)
       \ge \frac c n\exp[-C\|s-d\|^2/n],\qquad
                \|s-d\|\le\eta n.                             \tag{5}
$$
For an elementary proof, choose two independent differences from
the second nondegeneracy fact. Select two disjoint sets of positions
of linear size having the corresponding cells, leaving a linear
number of positions outside both sets. On each set expose whether
the chosen letter is in the corresponding pair, and reveal all
letters not in that pair. Reveal all letters off the two sets.
With probability tending to one there are linearly many unexposed
positions in each set, and the fully exposed outside portion already
guarantees goodness for small enough $\gamma$, by positivity of all
the posterior probabilities. The conditional mean of $D$ after these
exposures differs from $d$ by at most $C_0\sqrt n$ with probability
at least $3/4$ for suitably large $C_0$, by total variance. On the
intersection the remaining randomness consists of two independent
binomial counts in the two independent directions, with parameters
bounded away from zero and one. Solve for real counts giving $s$
and round each to an integer. For small $\eta$ these are a fixed
fraction away from the endpoints and differ from their means by
$O(\sqrt n+\|s-d\|)$. Rounding causes bounded error. Stirling's
inequalities give probability at least
$c' n^{-1/2}\exp[-C'\|s-d\|^2/n]$ per count since the Bernoulli
divergence is bounded above by a constant times squared displacement
of the success fraction on this compact interval. This proves (5).

Now use $s=\theta-t(1,1)$. Converting to the prior in (5)
multiplies the lower bound by at least
$\exp[-nr+\ln n+2t-2H]$. The $1/n$ is exactly canceled.
The chance that (4) exceeds $t+H$ is therefore at most
$$
       \exp[-c''\exp(2t-C\|\theta-t(1,1)-d\|^2/n)]
$$
for $0\le t\le\eta'n$ with small fixed $\eta',\epsilon$.
As in [the one-dimensional calculation](Rate.md), the inner
exponent is at least $t-C_1(1+\|d-n\mu\|^2/n)$.
Integration gives the asserted bounded expectation, using the
exponentially small exceptional probability and the trivial linear
bound. The probability that the book contains no good word is
exponentially small as well, directly by the positive prior.


## 3. Using the two likelihood windows separately

For each good word $i^n$ use as a prediction of $X^n$ given
the index the probability law proportional to
$$
     \prod_j P_{i_jX}(x_j)
        \left(1+\left|\sum_j a_{i_j}(x_j)-\theta_X\right|\right)^{-2}.
$$
The normalizer is at most $C/\sqrt n$ uniformly over good words.
Indeed the sum under the product marginal has variance at least
$c n$ by goodness, with bounded summands, so Berry–Esseen bounds
the mass of each unit interval by $C'/\sqrt n$. Sum the inverse
square weights on these intervals. Use the symmetric prediction
on the other side and unmodified product marginals for bad words.

Consequently, in the Gibbs calculation of [Rate, (5)](Rate.md)
each endpoint information gains $\frac12\ln n-O(1)$ in its lower
bound compared with the unmodified prediction, on average over
the book. Here the log loss for the window itself is bounded by
twice the expectation of (4). The chosen log likelihood ratio
has expected value $nr-\ln n+O(1)$ by the same estimate. Thus
$$
 \mathbb E_{\rm book} S_n(G)-nD(R)
    \ \le\ 3(\ln m-nr)+ k\ln n-2\ln n+O(1)
    \ \le\ (1+\lambda)\ln n+O(1).
$$
Fix a book of at most the mean score. Its number of indices is
at most $e^{nR}$, proving (1). This proof uses a separate log loss
prediction on each side, which is what makes the simultaneous
control of both coordinates in (4) useful.

