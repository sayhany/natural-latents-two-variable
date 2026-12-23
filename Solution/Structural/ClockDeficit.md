# A uniform obstruction to equality with arbitrarily many labels

The [fixed-prior simulation theorem](FirstClock.md) gives the sharp
one-sided cost, even when all output probabilities are specified.
Here is a quantitative distinction between that problem and the
natural latent problem. The proof of positivity is by compactness.
The numerical size of the deficit is unknown.

Use the weighted contacts of [Geometry](weighted/Geometry.md).
Fix $1/2\le\rho<1$, $b=1+\rho$ and $a>1$. In particular $\rho=1/2$
is the original score. Write $Z=(X,Y)$, $U=P(V=\cdot|X)$,
$W=P(V=\cdot|Y)$, $r=P(V=\cdot|Z)$,
$M=I(X;Y|V)$ and $B=I(V;Y|X)+I(V;X|Y)$. Let $A$ be the exponential
race with weights $r$ and independent standard Gumbel clocks $L$.
Set
$$
 \Delta_X=a I(V;Y|X)+\mathbb E B_a(U)-H(A|X,L).
$$
All results here are mathematical proofs, outside Lean.

**Theorem.** Given $D<\infty$ and $\epsilon>0$, there is
$\eta>0$ depending only on $\rho,a,D,\epsilon$ such that
$$
 M+B\le D,\qquad
 \mathbb E(1-\textstyle\sum_i U_i^2)\ge\epsilon
     \quad\Longrightarrow\quad \Delta_X\ge\eta .              \tag{1}
$$
This holds for every finite weighted optimum, including on
disconnected supports, with no bound on **any** alphabet and
no lower bound on prior weights. One can allow repeated contacts.
There is a corresponding bound for $Y$.

This is a loss in a relaxation. By itself it supplies no new
numerical constant for the original comparison.

## 1. What small prediction loss would imply

Suppose along a sequence violating (1) that $\Delta_X\to0$.
Delete null labels. In a row $x$ write $u=U(x)$,
$p_x=P(Y\in\cdot|X=x)$ and take the predictor with fitted vector
$v=v(x)$ of [FirstClock, (6)](FirstClock.md). On the support of $u$,
$$
 u_i=\mathbb E\frac{v_i e^{G_i/a}}{\sum_j v_j e^{G_j/a}},
 \quad Q_i(L)=\frac{(v_i e^{L_i})^a}{\sum_j(v_j e^{L_j})^a},
 \qquad C^{-1}u_i\le v_i\le C u_i .                            \tag{2}
$$
Use zeros on the complement. The last estimate follows by
Jensen on the reciprocal of $\sum v_j e^{(G_j-G_i)/a}$ for one
direction and $1/\sum v_j e^{G_j/a}\le\sum v_j e^{-G_j/a}$ for
the other. The moments are finite since $a>1$.
Define $e_x$ as the total variation distance between the two laws
of $(L,A)$ in this row, one true and one predicting by $Q$.
By (4) of that note and Pinsker, $\mathbb E e_X\to0$.

**Pair tests.** There are constants $\delta,c>0$ depending only
on $a$ with the following property. Write $P_i^x=P(Y\in\cdot|i,x)$.
Then
$$
 \sum_{\substack{i\ne j\\
              {\rm TV}(P_i^x,P_j^x)\le\delta}}u_i u_j
                          \le e_x/c .                        \tag{3}
$$
Omit unused labels. Put $T_i=e^{-L_i}/u_i$,
independent exponentials of rates $u_i$. Consider the event that
$T_j\in[1,2]$, $T_i\in[4,5]$, all others exceed 5, and $A=i$.
The events for different ordered pairs are disjoint. In the
predicted law its probability is at least $c_0 u_i u_j$.
Indeed the clock conditions have probability at least
$e^{-5}u_i u_j$. Conditional on them the numerator for $i$ in
(2) is bounded below, and the expected denominator bounded above
using $\sum_{k\ne i,j}u_k\int_5^\infty t^{-a}dt$ for the others
up to the fixed factor $C^a$. Apply Jensen.

In the true law, write $R_i=r_i/u_i$ and fix $Y$. That event
requires $R_i\ge 2 R_j$ and $R_i>0$. At $T_i=t$ in the stated
interval, omit the restriction of 5 on the other clocks but require
that $i$ win. Integrating their probabilities and using the length
of the $j$ interval gives at most
$$
 u_i u_j e^{-t(1-r_j)/R_i}dt
          \le u_i u_j e^{5/2-4/R_i}dt \le C' u_i u_j R_i\,dt .
$$
Here $r_j\le R_i/2$. On the required event $R_i\le 2(R_i-R_j)_+$.
Averaging over $Y$ gives at most
$2 C' u_i u_j{\rm TV}(P_i^x,P_j^x)$. Choosing $\delta$ small and
summing proves (3).

Also, for any $s>0$, there exists $c_s>0$ independent of the
alphabet such that
$$
       u_i,u_j\ge s,\ i\ne j,\ e_x\le c_s
            \quad\Longrightarrow\quad
            \mathbb E[r_i r_j\mid x]\ge c_s.                  \tag{4}
$$
Use the original unit exponentials $E_i=e^{-L_i}$. Look for
$E_j\in[\lambda,2\lambda]$, $E_i\in[1,2]$, $A=i$.
The predicted probability is at most
$\lambda(2 C^2\lambda/s)^a$. In the true channel
$r_i\ge s/2$ with probability at least $s/2$. The part where
also $r_j\ge\lambda s/8$ has probability at most
$16\mathbb E[r_i r_j|x]/(\lambda s^2)$. On the remainder $i$
beats $j$ on the clock windows and the conditional probability
to beat all others is at least $e^{-4/s}$. For a fixed sufficiently
small $\lambda\in(0,1)$ the true probability exceeds the predicted
one by a fixed positive amount if the product expectation is small
enough. This proves (4).

## 2. Tightness of the posteriors and the transition rows

For a sequence of random probability vectors $q$ on possibly
increasing sets call their ranked masses tight if
$$
           \lim_{s\downarrow0}\limsup \mathbb E
                   \sum_{i:q_i<s} q_i=0 .
$$
This is equivalent to tightness of the decreasing rearrangements in
$\ell^1$, by truncation and the compactness criterion of uniformly
small tails. We first prove this property for $U$.

Fix any desired error $\xi>0$ and distance $d>0$. Cluster the
components in each connected part around a maximal $d'$-separated
list in Hellinger distance $\sqrt{1-\sum\sqrt{PQ}}$, as in
[LocalSize, Section 5](LocalSize.md). Choose $d'$ sufficiently small
below $d$. Write $C(i)$ for the cluster of $i$. With labels $i,j$
drawn independently from $r$ given $Z$, the mean of
$-\ln h(P_i,P_j)$ for joint affinity $h$ is at most $M+B$
by the [replica bound](weighted/README.md). The chance that
$I_{P_j}>K$ or that $h(P_i,P_j)<e^{-K}$ is at most $2D/K$.
For large fixed $K$ take $d'<e^{-K}/(2\sqrt2)$. In the remaining
event there are at most $N$ possible centers for $i$ at each $j$,
by [LocalSize](LocalSize.md), with parameters $K,e^{-K}/2,d',\rho$.
The probability of landing in such a cluster with $r(C)<\theta'$
is at most $N\theta'$.

Transfer to cluster tails at $U$ using
$\mathbb E D(r\Vert U)\le D$ also after clustering. We use repeatedly
the elementary transfer
$$
 P_{i\sim q}(q_i>e^h q_i')\le D(q\Vert q')/(h-1)
                         \qquad(h>1),                         \tag{5}
$$
by summing the nonnegative terms
$q_i\ln(q_i/q_i')+q_i'-q_i$.
Taking $2D/K$, $N\theta'$ and $D/(h-1)$ below $\xi/3$, we have
clusters of radius at most $d$ and $\theta=\theta'e^{-h}>0$ with
$\mathbb E\sum_{C:U(C)<\theta}U(C)<\xi$ uniformly.

To uncluster, write $P_C$ for a cluster mixture. The mass in
$(x,i)$ under $P_{X,V}$ of labels for which
$\operatorname{TV}(P_i^x,P_C^x)>\delta/2$ is at most a constant
times $d/\delta$. Indeed the conditional variation averaged under
$P_{iX}$ is at most twice the joint variation between $P_i$ and $P_C$,
itself at most $2\sqrt2 d$ by convexity and cluster diameter.
In each row label the rest good. If $U(C)\ge\theta$ but its good
mass is below $\theta/2$, the entire cluster is paid by twice
its bad mass. Otherwise a good label of mass $<\theta/4$ in it
has at least $\theta/4$ of **other** good mass in its cluster.
By (3) the total such small-label mass is at most $4 e_x/(c\theta)$.
First choose $d$ small, then $K$ large and the radius and $\theta$
as above, then let the sequence advance. This proves tightness
of $U$. By (5) and $\mathbb E D(r\Vert U)\le D$, $r$ is tight
as well.

Define reversible transitions by
$$
 K^X_{ij}=\mathbb E[U_j|V=i],\qquad K^Z_{ij}=\mathbb E[r_j|V=i].
$$
Their stationary law is $\pi$, the prior. The rows $K^Z_{i,\cdot}$
for $i\sim\pi$ have tight ranked masses. Indeed
$\mathbb E D(r\Vert K^Z_{V,\cdot})=I(V';Z|V)\le M+B$ where $V'$
is the second posterior draw, by the same replica identity.
Use (5) again. It follows that the $K^X$ rows are tight too.
To see this, any sets of ordered pairs of $o(1)$ mass under
$\pi_i K^Z_{ij}$ also have $o(1)$ mass under $\pi_i K^X_{ij}$.
On the diagonal this follows from conditional Jensen. For the
remaining pairs, the mass involving $u_i<s$ or $u_j<s$ at the row
is negligible as $s\downarrow0$, and rows with $e_x>c_s$ are
negligible at fixed $s$. Apply (4) on the rest.
If tightness failed for $K^X$, take sets of pairs with $K^X_{ij}$
below a threshold tending to zero, with mass bounded below.
Intersect them with the pairs of $K^Z_{ij}\ge s$ at fixed $s$.
The intersection has at most $1/s$ entries in each row, hence
vanishing $K^X$ mass. The complement can be made to have vanishing
$K^Z$ mass by taking $s$ to zero sufficiently slowly. This contradicts
the transfer just proved.

Finally the prior ratios $\pi_j/\pi_i$ are tight in $(0,\infty)$
under $\pi_i K^X_{ij}$. Indeed a ratio greater than $R$ forces
$K^X_{ji}<1/R$ by reversibility, and the inverse case follows
by symmetry.

## 3. A limit as viewed from one component

We can choose a reference label in each problem, calling it 0.
Write $P_0$ for its component law, and order the other labels by
decreasing $K^X_{0j}$. We can arrange all of the following along a
subsequence.

* $I_{P_0}(X;Y)$ is bounded, $\mathbb E_{P_0} e_X\to0$ and
  $1-K^X_{00}\ge\epsilon/2$.
* $U_0$ under $P_0$ is bounded away from zero in probability,
  in the sense of uniformly vanishing lower tails at zero.
* The rows $K^X_{0,\cdot}$ have uniformly small tails in this
  ordering, and the ratios $\pi_j/\pi_0$ for $j$ sampled from these
  rows have uniformly small tails outside compact subsets of
  $(0,\infty)$.

Indeed under a prior draw of the reference the event in the first
bullet on $K^X_{00}$ has probability at least $\epsilon/2$.
Use Markov's inequality on component information and
$\mathbb E_{P_0}e_X$. For each of the three tightness statements
choose thresholds so that the average tail is below
$2^{-2k}\epsilon/100$ for $k=1,2,\ldots$. This is possible uniformly,
including finite prefixes by finiteness. The probability of violating
any of the tail bounds $2^{-k}$ can be made small enough by the
union bound. This proves the simultaneous selection. We can restrict
the other indices to labels with positive $K^X_{0j}$, which all
belong to the same connected part as 0.

Take a further subsequence with the ordered transition row converging
in $\ell^1$. Denote by $J$ the finite or countable set of indices
with positive limiting mass, including 0. It contains some $j\ne0$.
For these indices, take limits $c_j=\lim\pi_j/\pi_0\in(0,\infty)$
by the last bullet. In particular $c_0=1$. In the following argument
the fields are considered only at the indices of $J$, which exist
eventually for every fixed finite list.

First draw $X$ under $P_{0X}$ and $Y$ under its **original**
conditional law $p_x$. In this experiment the laws of $(U,v,r)$
are tight on the product of three countable $\ell^1$ simplexes.
Indeed the mean of $U$ and of $r$ is the ordered transition row,
and (2) bounds the tails of $v$. Use zero padding. In a weak limit
all three are supported on $J$, $U_0>0$ almost surely,
$\mathbb E[r|U,v]=U$ and (2) holds by continuity. For the expectation
in (2), convergence in $\ell^1$ of the weights gives convergence in
$L^1$ of the random denominator by the finite moment.

Under this limit the conditional law of $r$ given $U,v$ is exactly
$$
               r_j=\frac{v_j e^{G_j/a}}{\sum_k v_k e^{G_k/a}}
       \quad\text{in distribution},                           \tag{6}
$$
with independent standard Gumbels on the right. Here is the detail
needed for a countable alphabet. The true law of $(U,v,L,A)$
and that using predictor $Q$ agree in the limit by the vanishing
mean of $e_X$ under $P_0$. Both laws are continuous in the
underlying weights for weak convergence, with the seed independent.
For the winner this follows by restriction to finite lists, since
the chance of a win in the tail is its $r$ mass. For the predictor,
the probability of a tail clock $e^{-L_j}/v_j<1$ is at most the tail
mass of $v$, and the expected sum of inverse powers of the remaining
tail clocks is at most that mass divided by $a-1$. The denominator
is positive almost surely. These estimates justify passage to the
limit, using finite-dimensional continuity off ties.

Fix a finite list with positive $v_j$. Shift every $L_j$ on this list
by the same positive integer, a change absolutely continuous with
respect to the seed law. The equality of conditional probabilities
given $U,v,L$ continues to hold almost surely for all these shifts.
As the integer tends to infinity the predicted mass on the list
tends to one. Thus the true $r$ puts positive mass on it almost surely.
Apply this first to singletons, then to arbitrary finite lists. The
equality in the limit of the shifted identities is exactly the
finite-list identity in the converse of [FirstClock](FirstClock.md),
for the renormalized restriction of $r$. It determines all finite
log odds as in (6), which determine the whole vector. This proves (6)
also with a random support, by the countability of the tests.

Now use $P_0$ for the joint law instead. This multiplies the preceding
law by $r_0/U_0$, also in the limit. Indeed the mean of the multiplier
on $U_0<\lambda$ is just the probability of that event in the first
experiment. Use a continuous cutoff and the second bullet to pass to
the limit. In particular $r_0>0$ almost surely in both laws, by (6).
Call the limiting component law $P$. For each $j\in J$ retain the
fields
$$
 f_j=(P_{jX}/P_{0X})^{1/b},\qquad
 g_j=(P_{jY}/P_{0Y})^{1/b}.
$$
Their $b$-moments under the reference component are one before
passing to the limit. This gives tightness and uniform integrability
of the first powers. Take joint weak limits, using the same symbols.
The first fields are row variables and the second column variables.
Under $P$ the rectangle and maximal correlation bounds for these
two collections (including $U,v$ on the row side) still hold, by
testing the bilinear hypercontractive inequality on bounded continuous
functions and approximation. The contact equations give
$$
 \begin{split}
 f_j^b&=U_j/(c_j U_0),\qquad c_j f_j g_j=r_j/r_0,\\
 \mathbb E_P[g_j|U,v]&=f_j^\rho,\qquad
 \mathbb E_P[f_j|(g_k)_k]=g_j^\rho .                          \tag{7}
 \end{split}
$$
For the second line pass the conditional identities against bounded
continuous tests using the moment bounds. For the first line use
the positive reference coordinates. In particular $f_j,g_j$ vanish
on the same event almost surely. The event is common to both sides,
so it has probability zero or one by the rectangle bound. Since
$\mathbb E_P U_j>0$, both fields are strictly positive almost surely.
Thus $U$ has full support on $J$.

## 4. The equality noise forces all these neighbors to be close

We show that the **original** joint affinities with the reference
have a positive limiting lower bound uniform in the surviving
indices. The first step is to control the spread of the two fields
independently of the prior ratios.

Fix $j\ne0$ and write $F=\ln f_j$, $H=\ln g_j$. Equations (6)–(7)
give under $P$
$$
       H=\rho F+N,\qquad
       N=\ln\frac{v_j/U_j}{v_0/U_0}+(G_j-G_0)/a,              \tag{8}
$$
where the conditional Gumbel law given $U,v$ has been multiplied
by $r_0/U_0$ as above. Write $m=\mathbb E_P F$ once integrability
is established. The first term of $N$ is uniformly bounded. The
tilt satisfies
$$
       r_0/U_0\le C e^{G_0/a}\sum_k v_k e^{-G_k/a}.
$$
Consequently, for every $0<h<a$,
$\mathbb E_P[e^{hN}|U,v]$ is uniformly bounded. Indeed the positive
Gumbel exponents in each summand are at most
$\max(h,1)/a<1$ and all negative moments exist. A sufficiently
small fixed negative $h$ works too, since $a>1$.
In particular the conditional second moment of $N$ is uniformly
bounded. All uniformities in this section refer to $j$.

Clip $H$ at $\pm R$. Its conditional variance given $U,v$ is uniformly
bounded by comparison with the clipped $\rho F$. Maximal correlation
at most $\rho$ gives a bound on its unconditional variance by
dividing by $1-\rho^2$. Let $R$ increase, using Fatou on squared
differences of independent copies. This proves finite, uniformly
bounded variance of $H$, and then of $F$ by (8). In particular $m$
exists and both $F-m$ and $H-\rho m$ have uniformly bounded second
moments.

We need uniform **positive** exponential moments of these centered
fields up to each rate below $a$. Write $s(t),v_*(t)$ for the two
upper tails, in that order. For a fixed $C_0$ large enough, (8) gives
conditional probability at least $1/2$ for $N\ge-C_0$. By the
rectangle inequality applied to the two tails,
$$
 s(t)\le C_1 v_*(\rho t-C_0)^{1/\rho}.
$$
Also
$v_*(t+t')\le s(t/\rho)+C_h e^{-h t'}$ for $t'>0$ and $0<h<a$.
These imply a first uniform exponential rate as in
[FirstClock, Section 5](FirstClock.md). Explicitly substitute
$t=u+C_0$, $t'= (d-1)u-C_0$ with $1<d<1/\rho$.
The resulting recurrence at $du$ has right side bounded by
$C_1 v_*(u)^{1/\rho}+C'_h e^{-h(d-1)u}$ for large $u$. The initial
tail threshold in the induction there can be chosen uniformly by
the second moments. If $v_*$ has rate $\lambda$, the first tail
inequality gives the same rate for $s$. By the conditional moment
bound in (8) we can then use any rate below
$\min(a,\lambda/\rho)$ for $v_*$. Iteration proves the assertion.

In particular both centered fields have uniformly bounded exponential
moments at rate one. Their means are bounded after centering, so the
moments at rates one and $\rho$ are also bounded below away from
zero by Jensen. But $\mathbb E_P e^F=\mathbb E_P e^{\rho H}$ by
(7). Thus $\exp[(1-\rho^2)m]$ is bounded above and below, so $m$
itself is uniformly bounded. Hence $F,H$ have uniformly bounded
second moments **without centering**. There is a fixed $R$ for which
$P(|F|,|H|\le R)\ge 1/2$ for every $j$. This bounds
$\mathbb E_P\sqrt{f_j g_j}$ below by $e^{-R}/2$. By weak convergence
and nonnegativity, the same lower bound holds on the liminf of
the original affinities with the reference.

## 5. Separation, finiteness and the contradiction

The same representation gives the opposite restriction on two
distinct indices $j,k$ of $J$. Under $P$,
$$
       \ln\frac{f_jg_j}{f_kg_k}
          =\ln\frac{v_j c_k}{v_k c_j}+(G_j-G_k)/a .
$$
The conditional tilt $r_0/U_0$ in (8) is bounded in $L^p$ under
the unweighted Gumbel law for every fixed $1<p<a$, by Jensen on
the sum in its upper bound. The unweighted difference $G_j-G_k$
has bounded logistic density. By Hölder the conditional probability
that the displayed log ratio lies in any interval of length $t$ is
at most $C_p t^{1-1/p}$. This applies also when one index is 0.
Taking $t$ small, and using the second moments from Section 4 for
both indices, there is probability at least $1/2$ on which the two
log likelihoods are bounded by a uniform constant in absolute value
and differ by at least $t/2$. Therefore
$$
           \mathbb E_P\left(\sqrt{f_j g_j}
                        -\sqrt{f_k g_k}\right)^2\ge c_*>0
$$
uniformly. By nonnegativity this is also a lower bound on the
liminf of the corresponding squared distances of the original
square roots. If $J$ were infinite, any prescribed number of labels
would eventually appear within a fixed positive affinity of the
reference and pairwise separated at a fixed positive Hellinger
distance. This contradicts the packing theorem in [LocalSize](LocalSize.md),
since the original reference component informations were bounded
in Section 3. Thus $2\le |J|<\infty$.

For clarity we finish the passage from the selected reference law
to a probability ensemble. For each of the remaining finitely many
labels, the original densities $P_j/P_0$ are uniformly integrable
under $P_0$. Indeed the positive lower bound on affinity in Section 4
gives a uniform bound on $D(P_j\Vert P_0)$ by Section 1 of
[LocalSize](LocalSize.md). Thus $P_j^*=f_jg_j P$ is a probability
measure on the limiting row and column variables
$(U,v)$ and $(g_j)_{j\in J}$. Its rectangle inequality follows by
passing the original component bilinear inequality to bounded
continuous tests on these variables, by truncating the likelihood
ratios, and then by regularity. Its marginal densities relative to
the two marginals of $P$ are $f_j^b,g_j^b$ by (7).

Mix these components in the proportions $c_j$, writing
$C_*=\sum_{j\in J}c_j$. The new law is $P/(C_* r_0)$ by (7),
and its row marginal is $P_X/(C_* U_0)$ where $P_X$ now denotes
the row marginal of $P$. Its posterior is $r$, which is determined
by the fields in (7), and the posterior given the row is $U$.
The row conditional law of $r$ has reverted exactly to (6):
the change of law undoes the tilt $r_0/U_0$ and $r_0>0$ almost
surely even before that tilt. By the equality case of
[FirstClock](FirstClock.md) the prediction slack vanishes in every
row up to null sets. The finite equivalent components obey (7) of
that note. Its strict obstruction contradicts this equality.
This proves (1).

## 6. Consequence for normalized examples

For the original weight, [Core](Core.md) permits a prescribed
small loss of ratio while forcing $m\le\tau\le D$ with $m>0$.
If $T/\tau\ge1+\epsilon'$ in that range, [Groups](Groups.md)
with the individual labels and any slope satisfying
$3(a'-1)/2<\epsilon'$ gives
$$
       \mathbb E(1-\textstyle\sum r_i^2)\ \ge\
       \frac{(\epsilon'-3(a'-1)/2)m}{3 j(a')}>0.
$$
By conditional Jensen this gives at least as much disagreement
on either observation. Hence (1) applies to both sides, at every
fixed $a>1$, including to sequences whose latent sizes diverge.
It shows that the fixed-prior one-sided comparison cannot be sharp
along this normalized class. It leaves open the best joint cost,
and does not by itself replace the sharper numerical estimates
obtained by [tilting](tilt/README.md).
