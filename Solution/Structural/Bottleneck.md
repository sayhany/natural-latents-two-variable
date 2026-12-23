# From posterior replication to deterministic information bottlenecks

This note proves a dimension-free stability theorem for **an arbitrary
finite channel**. It gives a structural reduction of Lorell's problem.
The numerical constants here are quite loose. For the stronger numerical
upper bound see [tilted rounding](tilt/README.md).

Let $Z,V$ be any finite pair. Sample $V'$ independently of $V$ with
the same conditional law given $Z$. Set
$$
 \alpha=I(V';Z|V)=I(V;Z)-I(V;V').
$$
Thus $\alpha$ measures how much information about $Z$ a second
posterior draw adds to the first. For $a\ge0$ put
$$
 D_a=\min_{G=g(Z)}[I(V;Z|G)+aH(G|V)],\qquad
 R_a=\min_{U-Z-V}[I(V;Z|U)+aI(U;Z|V)].
$$
Here $U-Z-V$ denotes a Markov chain and the minimum allows finite
randomized channels from $Z$. At $a=1$ these are the deterministic
and ordinary information bottleneck objectives at multiplier two,
with $I(V;Z)$ added. For example
$R_1=I(V;Z)+\min[I(U;Z)-2I(U;V)]$.
The two terms we want small have different meanings. The deterministic
label should preserve the information in $Z$ about $V$, and it
should itself be predictable from $V$.

**Theorem.** For every such channel,
$$
 \boxed{\quad
 \alpha\le R_1\le2\alpha,\qquad R_1\le D_1\le245\alpha,
 \qquad D_3\le457\alpha .\quad}                              \tag{1}
$$
More generally $D_a\le [40a+\max(147+58a,1+112a)]\alpha$.
The bound holds even for very small $\alpha$, without a log of
the alphabet size or of the reciprocal error. The proof rounds the
posterior distributions themselves and uses a second, randomized
option for exceptional inputs. All claims in this note are paper
proofs.

The lower bound on $R_1$ follows by appending $U$ to $Z$ in
$I(V';Z|V)$. In the common extension make $V,V',U$ conditionally
independent given $Z$. Then $I(V';U|V)\le I(Z;U|V)$, while
$I(V';Z|V,U)\le I(V';Z|U)=I(V;Z|U)$. The upper bound uses $U=V'$.
Of course $R_1\le D_1$. We prove the remaining inequalities below.

## 1. Application to the original error

For **any** finite latent $V$ of the original pair put $Z=(X,Y)$,
$S=\mathcal E_{XY}(V)=M+B$ in [the weighted notation](weighted/README.md).
The replica identity of [Olson](../Olson/Replica.lean) gives
$$
 \alpha=S-I(X;Y|V,V')-I(V;V'|X)-I(V;V'|Y)\le S .              \tag{2}
$$
For $G=g(Z)$ the exact difference is
$$
 \begin{aligned}
 \mathcal E_{XY}(G)-S
 &= I(V;Z|G)+3H(G|V)\\
 &\quad-2[I(G;X|V)+I(G;Y|V)]\\
 &\quad-2[I(V;X|Y,G)+I(V;Y|X,G)] .
 \end{aligned}                                                \tag{3}
$$
Indeed adjoin $G$ to $V$, then remove $V$, expanding
$I(X;Y)+3I(V;Z)-2I(V;X)-2I(V;Y)$ at both steps.
This proves $T\le S+D_3$ and gives another proof of a universal
finite constant, here $458$, without any contact or optimality
hypothesis. It also gives deterministic approximation **of the
original channel** in the two information quantities in (1).
When $\alpha=0$ one may achieve both losses zero, even if $S>0$.
In that case the posterior $P(V|Z)$ equals $P(V'|V)$ almost surely.
Labeling each $z$ by its posterior gives the desired common variable.
Conversely either $R_1=0$ or $D_1=0$ implies $\alpha=0$.

There is a useful variant of (3). If $G=g(X)$ then
$$
    \mathcal E_{XY}(G)-S
    \le I(V;X|G)+H(G|V)-I(V;Y|X).
$$
This follows from (3) using $I(G;X|V)=H(G|V)$,
$I(V;Y|X,G)=I(V;Y|X)$ and the chain rule.
Here one should take care with the new replication cost computed
at $X$ alone. It need not be bounded by a multiple of $S$.
For example take $X$ uniform on the two-element subsets of $[n]$,
$Y$ uniform in $X$, $V=Y$. Then $S=\ln2$, but another independent
draw $V'$ from $X$ has $H(V'|V)=\ln2+\tfrac12\ln(n-1)$ and
$H(V'|X)=\ln2$.

## 2. A local measure of uncertainty and a dictionary

Write $r_z=P(V|Z=z)$, $K_i=P(V'|V=i)$, dropping unused letters.
Use the shorthand $r=r_z$ and set
$$
 d_i(r)=D_{\rm KL}(r\Vert K_i),\qquad
 L(r)=\sum_i r_i d_i(r),\qquad
 b_i=\mathbb E[L(r_Z)+d_i(r_Z)\mid V=i].
$$
Only positive summands matter. In particular $d_i(r)$ is finite
if $r_i>0$, since $K_i$ averages the posteriors of all inputs
possible given $i$. We have
$$
      \mathbb E L(r_Z)=\alpha,\qquad \mathbb E b_V=2\alpha,
 \qquad \sum_j K_i(j)\|\sqrt{K_j}-\sqrt{K_i}\|_2^2\le 2b_i. \tag{4}
$$
For the last inequality sample first $Z$ given $V=i$, then $j$
from $r_Z$. Insert $\sqrt{r_Z}$ and use
$\|\sqrt p-\sqrt q\|_2^2\le D_{\rm KL}(p\Vert q)$.

Take the posteriors with $L\le1/40$ in increasing order of $L$,
retaining a center $\lambda$ if it is at total variation distance
greater than $0.86$ from all previously retained centers. For each
center put
$$
    C_\lambda=\{i:\operatorname{TV}(K_i,\lambda)\le0.43\},
       \qquad q_\lambda=\sum_i\lambda_i K_i .
$$
The sets $C_\lambda$ are pairwise disjoint. The center entry of
our dictionary will predict $V$ by $q_\lambda$. The other entries
are indexed by $i$ and predict $V$ by $K_i$.

For coding in the opposite direction, given $V=i$, reserve
probability $f_i=1-e^{-20 b_i}$ for these other entries and use
$e^{-20 b_i} K_i(C_\lambda)$ for each center. Any leftover probability
can be added anywhere. The predictor for the reserved part is
specified in Section 5. In each case we bound two log losses. If
a finite label $G$ is chosen using $Z$ and an independent seed $E$,
then
$$
 \begin{aligned}
 I(V;Z|G,E)&\le\mathbb E D_{\rm KL}(r_Z\Vert q_G),\\
 H(G|V,E)&\le\mathbb E[-\ln p_{V,E}(G)]
 \end{aligned}                                                 \tag{5}
$$
for any choices of predictive distributions $q_G,p_{V,E}$.
This is the log-loss variational principle since $V$ still has
law $r_Z$ given $Z,G,E$. The left sides average the two
deterministic costs over the seed.

For a center, write $C=C_\lambda$, $p=r(C)$. Two general bounds
we will use are
$$
 \begin{aligned}
 D_{\rm KL}(r\Vert q_\lambda)&\le -\ln\sum_i\lambda_i e^{-d_i(r)},\\
 -\sum_i r_i\ln K_i(C)&\le 2L(r)+4(\ln2)(1-p)
                  \qquad(p\ge1/2).
 \end{aligned}                                                 \tag{6}
$$
The first is the log-sum inequality, using weights proportional
to $\lambda_i e^{-d_i(r)}$ (a zero sum gives a trivial bound).
For the second use binary data processing and
$-\ln x-2D_{\rm KL}(\operatorname{Bern}(p)\Vert\operatorname{Bern}(x))
\le 2h_2(p)-h_2(2p-1)\le4(\ln2)(1-p)$.
The maximum over $x$ is at $2p-1$ with endpoint limits.
The last entropy expression is convex on $[1/2,1]$ by differentiation,
so lies below its chord. Here $h_2$ is binary entropy in nats.

## 3. A center for every input with small $L$

Write $\ell=L(r)\le1/40$. There is a center $\lambda$ with
$L(\lambda)\le\ell$ and $\delta=\operatorname{TV}(r,\lambda)\le0.86$.
Then
$$
 \delta\le0.26,\quad
 \|\sqrt{r}-\sqrt\lambda\|_2^2\le4\ell/0.74,\quad
 r(C_\lambda^c)\le\ell/[2(0.17)^2].                           \tag{7}
$$
Indeed insert $K_i$ in the triangle inequality for total variation,
take the $L^2$ norm in $i$ with weights $\min(r_i,\lambda_i)$ of
total mass $1-\delta$ and use Pinsker on both terms. Thus
$\delta^2(1-\delta)\le2\ell\le0.05$. On $[0.26,0.86]$ the left
side is strictly larger than $0.05$, as checked at both endpoints.
The same argument for the distance of square roots gives the second
bound. For $i\notin C_\lambda$ the distance in total variation from
$r$ to $K_i$ exceeds $0.17$, proving the last bound by Pinsker.

We select this center. The last inequality gives $p>1/2$, and
the second line of (6) is bounded by $51\ell$. The full reverse
log cost given this input is thus at most
$51\ell+20\sum_i r_i b_i$. For the first line,
$$
 \left(\sum_i\lambda_i(1-e^{-d_i(r)})\right)^{1/2}
    \le\sqrt{\ell}+\|\sqrt r-\sqrt\lambda\|_2 .
$$
Use the triangle inequality after multiplying each coordinate by
$\sqrt{1-e^{-d_i(r)}}$. The sum is at most $11.1\ell$ by (7).
Consequently $D_{\rm KL}(r\Vert q_\lambda)\le16\ell$ by
$-\ln(1-x)\le x/(1-x)$.

## 4. The exceptional case with a very small reserve

Now $\ell=L(r)>1/40$. First suppose some $j$ with $r_j>0$ has
$$
              b_j\le e^{-2d_j(r)-4.5\ell}/128 .              \tag{8}
$$
We will still use a center. This case handles the possibility that
an input of large $L$ occurs with extremely small probability at
some $V=j$. Merely reserving extra symbols for every such input
could have a large entropy cost.

By definition of $b_j$ some posterior $r^0$ has
$L(r^0)+d_j(r^0)\le b_j$. Therefore Section 3 supplies a center
$\lambda$ with $L(\lambda)\le b_j$ and
$$
 \|\sqrt\lambda-\sqrt{K_j}\|_2^2
 \le (\sqrt{4L(r^0)/0.74}+\sqrt{d_j(r^0)})^2\le6.41 b_j .
$$
For its set $C$ we have $\lambda(C^c)\le b_j/[2(0.43)^2]$ by
Pinsker, so $K_j(C^c)\le18 b_j$ by the triangle inequality for
square roots on $C^c$. Since
$$
 d_j(r)\ge r(C^c)\ln(1/K_j(C^c))-\ln 2 ,
$$
(8) implies $p=r(C)\ge1/2$, including the case $K_j(C^c)=0$.
Thus the second line of (6) is at most $2\ell+\ln4\le58\ell$.

The important issue in the other direction is that $d_j(r)$
itself can be much larger than $\ell$. Define $A=\{i:d_i(r)\le3\ell\}$.
Then $r(A)\ge2/3$ and for every $k$,
$$
  K_k(A)\ \ge\ \tfrac{2}{3\sqrt3}\, e^{-1.5d_k(r)}
             \ >\ 0.38\,e^{-1.5d_k(r)}
$$
when $d_k(r)$ is finite. Indeed use binary data processing and
$h_2(r(A))\le h_2(2/3)$. By (4) some $i\in A$ satisfies
$\|\sqrt{K_i}-\sqrt{K_j}\|_2^2\le2 b_j/K_j(A)$. Therefore
$$
 \begin{aligned}
 \|\sqrt{K_i}-\sqrt\lambda\|_2^2
 &\le (\sqrt{2/0.38}+\sqrt{6.41})^2 b_j e^{1.5d_j(r)}
   \le (24/128)e^{-4.5\ell},\\
 \lambda(A)&\ge(\sqrt{0.38}-\sqrt{24/128})^2 e^{-4.5\ell}
                     \ge e^{-4.5\ell}/32 .
 \end{aligned}
$$
Use $K_i(A)\ge0.38 e^{-4.5\ell}$ for the second line.
Finally the first line of (6) gives
$D_{\rm KL}(r\Vert q_\lambda)\le7.5\ell+\ln32\le147\ell$.
This use of $A$ eliminates the potentially large $d_j(r)$.

## 5. The remaining inputs

Suppose $\ell>1/40$ and (8) fails for every $j$ of positive
posterior mass. Use an exponential race of law $r$ with a single
common seed on all such inputs. Its output $k$ uses the second
part of the dictionary. In the first line of (5) the expected
log cost at this input is $\sum_k r_k d_k(r)=\ell$.

For the second line, given $V=i$, use the inverse-square Poisson
predictor at $K_i$ with this same seed, multiplied by the reserve
$f_i$. By [the one-sided race bound](Functional.md) and its
[pointwise proof](weighted/README.md), the mean log loss before
multiplication, at this input given $i$, is at most
$2d_i(r)+\ln\pi-\gamma_{\rm Euler}$. This argument compares the
race with a fixed distribution and does not require $K_i$ to be
the average posterior on the inputs that use the reserve.
For $r_i>0$ we have
$$
   -\ln f_i\le\ln(1+1/(20b_i))
      \le\ln(1+128/20)+2d_i(r)+4.5\ell .
$$
The total at this input, averaged over $i\sim r$ and the seed,
is at most
$$
    8.5\ell+\ln(7.4)+\ln\pi-\gamma_{\rm Euler}\le112\ell .
$$
For instance $\ln(7.4)<2.002$ and $\ln\pi-\gamma_{\rm Euler}<0.57$;
the latter follows already by the harmonic sum through $1000$
minus $\ln1001$ as a lower bound for $\gamma_{\rm Euler}$.

In the two center cases the combined cost from (5) is at most
$(147+58a)\ell+20a\sum_i r_i b_i$. In the last case it is at most
$(1+112a)\ell$. Use (4) and select a seed of at most the mean
cost. This proves (1). The map is constructible with finite
search if needed, since the possible outputs of the shared race
induce finitely many deterministic assignments. $\square$

