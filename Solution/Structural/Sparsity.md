# A uniform limit of sparse latent problems

Define $\tau_k(p)$ to minimize the original score over finite latents
using at most $k$ positive posterior probabilities **at each cell**
of the support. The set of labels used at different cells can differ.
Only $k|\operatorname{supp}p|$ labels are needed, so the minimum
exists by compactness. In particular $\tau_1=T$.

**Theorem (uniform relative approximation).** For every
$\varepsilon>0$ there is a finite $k=k(\varepsilon)$, independent
of both alphabets, such that for every finite joint law
$$
              \tau\le\tau_k\le (1+\varepsilon)\tau .          \tag{1}
$$
In particular if $C_k$ is the supremum of $T/\tau_k$ over the laws
with $\tau>0$, then $C_k$ increases to $C^*$, with
$$
                C_k\le C^*\le(1+\varepsilon) C_k
                   \qquad(k\ge k(\varepsilon)).
$$
This is a statement about the universal multiplicative constant,
stronger than pointwise convergence on each fixed alphabet.
The degenerate cases have $\tau=T=0$ by [Zero.lean](Zero.lean).
At the opposite extreme there is **no** such bound on the support
size of the posterior given just one coordinate, even at arbitrarily
large fixed approximation factors.

This is a paper proof, building on
[the posterior list theorem](LocalSize.md) and the shared race of
[Benson](https://github.com/DLorell/stoch_to_det/pull/5),
[Gillen](https://github.com/DLorell/stoch_to_det/pull/6) and
[Olson](https://github.com/AlexisOlson/natural-latents).
The issue is that the exceptional mass in a list can have arbitrary
entropy. We will round that mass as its own conditional problem.

## 1. Two elementary estimates

Use $Z=(X,Y)$, $S=M+B$ for the score and natural logarithms.
Take the latent $U$ of the list construction with parameter
$\delta\in(0,1]$, with posteriors $r_i(Z),u_i(X),v_i(Y)$.
Thus $S(U)\le(1+\delta)\tau$ and $B(U)\le\tau$.
We also have a numerical constant $C_0$ independent of $\delta$ with
$$
   \mathbb E(1-r_U),\quad\mathbb E(1-u_U),\quad
   \mathbb E(1-v_U)\ \le\ C_0\tau .                           \tag{2}
$$
Indeed before merging, for two independent posterior draws,
the chance of affinity below $e^{-1}$ is at most $\tau$ by the
replica inequality. Distinct labels of higher affinity have
component mutual information at least $\kappa(e^{-1},1/2)>0$
by Section 4 of [LocalSize.md](LocalSize.md), hence probability
at most $\tau/\kappa$. Merging only decreases disagreement.
Passing from $Z$ to $X$ increases it by
$\mathbb E\|r(Z)-u(X)\|_2^2\le2I(U;Y|X)$ by total variance
and Pinsker, and likewise for $Y$. We can work separately on
connected components throughout.

The second estimate holds for an arbitrary finite latent, without
any optimality or positivity assumptions. For any $a>1$ it has
a deterministic replacement of score at most
$$
              S+\tfrac32(a-1)B+3j(a),\qquad
       j(a)=a\ln\Gamma(1-1/a)-\gamma_{\rm Euler}.             \tag{3}
$$
Here is the short argument. Use the shared race winner $A$,
including the extra clocks in the independent seed $E$. Its joint
law with $Z$ after averaging out the seed equals the original one.
Since $I(A;E)\le I(A;E|X)$ and likewise for $Y$, we have
$$
 \begin{split}
 I(X;Y)-H(A|E)+2H(A|X,E)+2H(A|Y,E)
 \ \le\ & I(X;Y)-H(A)+\tfrac12[H(A|X)+H(A|Y)]\\
        &+\tfrac32[H(A|X,E)+H(A|Y,E)].
 \end{split}
$$
By [the Poisson loss bound](weighted/README.md), the final bracket
is at most $aB+2j(a)$. That calculation through the chord bound
uses only $a>1$, ensuring finiteness of the sum at infinity.
For a cell with zero probabilities, superpose only the active
processes at its posterior. The normalizer for a coordinate
predictor still has the same expected logarithm since its
weights sum to one, and a winning label has positive predictor
weight. Thus zeros pose no problem. The stochastic score is
$I(X;Y)-H(A)+[H(A|X)+H(A|Y)]/2+3B/2$.
This gives (3) by averaging. No harmonic refund is used here.

## 2. The entropy price of a tail flag

Let $0<\theta\le1/16$ be small enough that
$\Pr(u_U\le\sqrt\theta),\Pr(v_U\le\sqrt\theta),
\Pr(r_U\le\theta)\le\delta\tau$ by the list theorem.
Use the flag $J=\mathbf1_{\{r_U(Z)\le\theta\}}$.
We claim that
$$
 H(J|X,U)+H(J|Y,U)
       \le (2\delta\ln2+o_{\theta\downarrow0}(1))\tau,        \tag{4}
$$
where the little-oh is uniform. For the $X$ term the cases
$u_i\le\sqrt\theta$ cost at most $\delta\tau\ln2$.
On $\sqrt\theta<u_i\le1/2$ the conditional probability of the
flag given $x,i$ is at most $\theta/u_i\le\sqrt\theta$, since
it equals
$\mathbb E[r_i(Z)\mathbf1_{r_i(Z)\le\theta}\mid X=x]/u_i$.
By (2) these cases cost at most $2C_0\tau h_2(\sqrt\theta)$,
where $h_2$ is binary entropy.

For $u_i>1/2$ predict the flag with probability $\theta(1-u_i)$
and bound its entropy by cross-entropy. When $u_i=1$ the true flag
is zero. The cost of zeros is at most $2\theta C_0\tau$ by
$-\ln(1-t)\le2t$ for $0\le t\le1/2$. At each $z$ there is at
most one candidate $i$ of this kind. If also $r_i\le\theta$, put
$D_z=D(r(z)\Vert u(x))$. Pinsker and the binary divergence give
$$
       D_z\ge1/8,\qquad (1-r_i)\ln(1/(1-u_i))\le D_z+\ln2 .
$$
Hence the cost of ones is at most
$$
 \theta[8\ln(1/\theta)+2(1+8\ln2)]\ \mathbb E D_z
 \le \theta[8\ln(1/\theta)+2(1+8\ln2)]\tau.
$$
Repeat for $Y$ to obtain (4).

## 3. Replace just the flagged part

Adjoining $J$ to the latent changes its score by
$$
 -H(J|U)+2H(J|X,U)+2H(J|Y,U),
$$
because $H(J|Z,U)=0$. The new $B$ is bounded by $B(U)$ plus the
left side of (4). By the chain rule the score of a latent
$(J,U)$ is the sum of the two conditional informations involving
$J$ alone, plus the average of the conditional scores of $U$ given
$J$. Thus we can leave the law of $J,Z$ fixed and replace the
latent on $J=1$ by the deterministic code from (3), keeping all
other labels on $J=0$. If this event has zero mass skip the step.

The increase from this last step is at most
$$
 \left[\tfrac32(a-1)(1+2\delta\ln 2+o(1))
                             +3j(a)\delta\right]\tau .
$$
First take $a>1$ sufficiently close to one, then $\delta>0$
sufficiently small, then $\theta$ sufficiently small. Combining
the last three estimates gives final score at most
$(1+\varepsilon)\tau$. At each cell there are at most
$\lfloor1/\theta\rfloor$ retained labels and just one possible
flagged label. This proves (1).

## 4. A limitation on the one-coordinate analogue

Fix a proposed row bound $L\ge1$, let $k=2L$, take $X$ uniform on
the $k$-element subsets of $[n]$, and let $Y$ be a uniform element
of $X$. The code $Y$ has score $\ln k$. Nevertheless the infimum
over latents with at most $L$ possible labels given each $X$ tends
to infinity as $n\to\infty$.

Indeed if such a latent had score at most $D$ then
$$
 H(V|Y)\le D+\ln L,\qquad H(Y|V)\le D+\ln k.
$$
Use $H(V|X,Y)\le\ln L$, $I(V;X|Y)\le D$ for the first and
$H(Y|X,V)\le\ln k$, $I(X;Y|V)\le D$ for the second.
Take $K=\exp(16(D+\ln k))$. With probability at least $7/8$
the realized pair $(V,Y)$ has both conditional probabilities
at least $1/K$ by Markov's inequality for the two surprisals.
In the bipartite graph of such pairs, each vertex on each side
has degree at most $K$. Each possible $y$ therefore shares a good
label with at most $K^2$ other symbols. A uniform random $X$
contains two symbols sharing a good label with probability at most
$\binom k2 K^2/(n-1)$. Otherwise the at most $L$ labels possible
in the row cover at most $L$ of its $k$ equally likely symbols
by good pairs. The total good probability is at most
$1/2+\binom k2 K^2/(n-1)$, a contradiction for large $n$.

The same obstruction applies on exchanging the coordinates.
Thus a uniform list bound with rare exceptions and an actual
posterior support bound have very different meanings on a row.


## 5. One universal denominator

There is a stronger version of (1). Given $\varepsilon>0$ one may
require **all posterior probabilities** to be integer multiples
of $1/K$, for any $K$ above a threshold depending only on
$\varepsilon$. Equivalently the stochastic latent can be produced
by choosing uniformly among $K$ deterministic maps into the same
finite label set, with the random choice forgotten.

Here is a useful way to avoid absolute entropy-continuity estimates.
For any finite latent with channel $r$ and score $S$, fit the prior
and the two conditional marginals to it. Put
$$
    q_i(x,y)\ \propto\ \pi_i P_{iX}(x)^{2/3} P_{iY}(y)^{2/3}.
$$
The normalizer is positive on every used cell, and $q_i>0$
wherever $r_i>0$. The log-sum calculation in
[Interpolation.md](Interpolation.md) gives, for every channel $r'$
supported on $r$,
$$
 3\mathbb E D(r\Vert q)\le S-\tau,\qquad
 S(r')\le S+3\mathbb E[D(r'\Vert q)-D(r\Vert q)].             \tag{5}
$$
Indeed the fitted dictionary is a trial dictionary for $r'$ and
its loss is exactly its soft minimum plus three times the divergence.
That soft minimum is at least $\tau$.

For a distribution $r$, round down each probability except a largest
one to a multiple of $1/K$, adding the total loss $l$ to the largest.
Assume the added mass is at most the original largest probability.
Then
$$
            D(r'\Vert q)\le 3D(r\Vert q)+6l .                \tag{6}
$$
In fact $D(r'\Vert r)\le 2l$ by omitting the nonpositive terms
and using $\ln(1+x)\le x$. For $x,y>0$,
$$
       x|\ln(x/y)|\le 2[x\ln(x/y)+y-x]+2x.
$$
For $x\ge y$ this is immediate. For $x<y$ use
$3\ln(y/x)\le2y/x$, since $\sup_{t>0}\ln(t)/t=1/e$.
Apply this inequality to the absolute change times the old log
ratio, using $|r'_i-r_i|\le r_i$ and $\sum|r'_i-r_i|=2l$.
Expansion of the divergence proves (6).

Take the latent of Section 3, with final error at most
$(1+\varepsilon_0)\tau$, at most $k_0$ labels per cell and
posterior probabilities either zero, at least $\theta$, or
belonging to the one flagged label at that cell. One may make
$\delta$ arbitrarily small given $\varepsilon_0$ before fixing
$\theta$. The expected flagged mass is at most $\delta\tau$.
The unflagged probabilities are unchanged from the merged latent
of Section 1. On cells with two or more such positive probabilities
the original posterior disagreement is at least $\theta$,
so their total probability is at most $C_0\tau/\theta$.
On cells with just one such probability the amount lost by rounding
is at most the flagged mass, whether or not the latter was largest.
With no unflagged label there is no rounding change. Therefore
$$
           \mathbb E l\le
                    \left(\delta+\frac{C_0 k_0}{K\theta}\right)\tau .
$$
Take $K\ge k_0^2$ to ensure the largest probability can absorb $l$
under the hypothesis of (6). Equations (5)–(6) give
$$
 S(r')\le \left(1+3\varepsilon_0+
                  18\delta+\frac{18 C_0 k_0}{K\theta}\right)\tau .
$$
Choosing the parameters in this order proves the claim.
On each cell split $K$ equally likely seeds according to the
integer counts, defining the $K$ maps simultaneously. The map
index must be hidden from the outputs. If it were revealed, the
score would be the average deterministic score.

In particular let $\sigma_K$ denote the minimum with this grid
restriction and $R_K$ the supremum of $T/\sigma_K$ for $\tau>0$.
Then $R_K\to C^*$ and one may take $K=2^n$ to get monotone
convergence. The family still permits arbitrarily large observation
alphabets and arbitrarily many labels in total.

