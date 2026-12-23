# Which clocks can reverse order?

This is a refinement of [the one-sided representation estimate](Functional.md),
and a structural identity for its deficit. It uses the same winner as in
the Poisson representation of [the weighted proof](weighted/README.md).
All results here are paper proofs. The additional saving is most useful
for labels with highly similar conditional distributions.

For an arbitrary finite channel from $Y$ to a label $A$, write
$r_i(y)=P(A=i|Y=y)$ and $u_i=P(A=i)$, keeping just the positive
$u_i$. Write $P_i=P(Y|A=i)$ and
$R_i(y)=r_i(y)/u_i=P_i(y)/P_Y(y)$. Use $a>1$ and the same
$j(a)$ as in the representation estimate. Let $E$ consist of
independent rate-one Poisson processes for the labels. Equivalently
divide each time in process $i$ by $u_i$, and merge into a single
rate-one process of ordered times $T_1,T_2,\ldots$ with iid marks
$J_n$ of law $u$ independent of the times. Both descriptions give
the same seed information, independent of $Y$.

Choose the point of least $T_n/R_{J_n}(Y)$, ignoring zero scores.
Write $N$ for its rank on the original time list and $A=J_N$.
The label has law $r(Y)$ given $Y$, and the winning point must
be the first occurrence of its mark almost surely. Thus
$H(A|E)=H(N|E)$. The Poisson power predictor at the point level is
$$
                 W_n=T_n^{-a}/\sum_k T_k^{-a}.
$$

## 1. Exact identities

One has
$$
 aI(Y;A)+j(a)-H(A|E)
  =\mathbb E D_{\rm KL}(P(N\mid E)\Vert W)
  = I(N;(J_n)_n\mid(T_n)_n)
       +\mathbb E D_{\rm KL}(P(N\mid(T_n)_n)\Vert W).        \tag{1}
$$
Indeed the rescaled winning time $S=T_N/R_A(Y)$ is rate-one
exponential, independent of $(Y,A)$. Hence the expectation of
$-\ln W_N$ equals $a\mathbb E\ln R_A(Y)$ plus the expectation
of $-\ln W_1$, which is $j(a)$ by the Poisson computation. The
second equality is the divergence chain rule.

Conditional on $Y=y,A=i$, one also has
$$
       P(N=n\mid y,i)=\frac{B^{n-1}}{(1+B)^n},
       \qquad B=\sum_j u_j(R_i-R_j)_+ .
$$
Indeed given $S$ the number of preceding points is Poisson of
mean $SB$, since mark $j$ is then allowed from time $SR_j$ until
$SR_i$ for such points. Average over $S$.

The relevant data for the next estimate are the label of the
earliest point and the log gap of the winner. For $i\ne j$,
the joint law of $A=i,J_1=j,\ln(T_N/T_1)\in ds$, $s>0$, has
density $u_i u_j L_{ij}(s)$ with
$$
 L_{ij}(s)=\mathbb E_{Y}
 \left[\mathbf1_{\{R_i>e^sR_j\}}
 \frac{e^{-s} R_i^2}
      {(\sum_k u_k\max(R_k,e^{-s}R_i))^2}\right].              \tag{2}
$$
In fact given $Y=y,A=i,S=t$, the earliest point of mark $j$
can occur at time $tq$ for $R_j<q<R_i$ with overall earliest
point density $tu_j\exp(-t\sum_k u_k(q-R_k)_+)\,dq$.
Taking $q=R_i e^{-s}$ and integrating $t$ gives (2).
Since the denominator before squaring is at least both $1$ and
$e^{-s}R_i$, the integrand is at most $R_i$ on its nonzero
set. There
$(\sqrt{R_i}-\sqrt{R_j})^2\ge R_i(1-e^{-s/2})^2$.
The reverse event is disjoint. Thus
$$
       \tfrac12(L_{ij}+L_{ji})(s)
          \le (1-h_{ij})/(1-e^{-s/2})^2,\qquad
                  h_{ij}=\sum_y\sqrt{P_i(y)P_j(y)} .          \tag{3}
$$

## 2. A quantitative refinement

Define
$$
 \begin{aligned}
 b_v(s)&=1+v(e^s-1),\\
 w_v(s)&=\frac{e^{-(a-1)s}}
  {b_v(s)^2(1+e^{-as}+2/[(a-1)b_v(s)])},\\
 G(w,l)&=\begin{cases}w-l+l\ln(l/w)&0\le l<w,\\
                       0&l\ge w,\end{cases}
 \end{aligned}
$$
using zero for $0\ln0$. The parameter $a$ is suppressed.
Then, writing $d(r)=1-\sum r_i^2$,
$$
 \boxed{\displaystyle
 H(A|E)\le aI(Y;A)+j(a)\mathbb E d(r)
       -\sum_{i\ne j}u_i u_j
                 \int_0^\infty G(w_{u_i}(s),L_{ij}(s))\,ds .} \tag{4}
$$
For a bound in terms of affinities alone one can use
$w_{\max(u_i,u_j)}$ and the right side of (3) instead of
the two arguments of $G$. Indeed $w_v$ decreases in $v$ and
$G$ is increasing in $w$, decreasing and convex in $l$, as it
is the supremum over $c\ge0$ of $(1-e^{-c})w-cl$.

To prove (4) start with label probabilities $Q_i=\sum_{n:J_n=i}W_n$.
Their mean log loss is at most
$aI+j(a)\mathbb E d(r)$ by the chord argument for the shared race.
When $J_1=j$ and $i\ne j$ multiply $Q_i$ by $e^{-c_{ij}(s)}$,
where $s$ is the log ratio of the **first** time of mark $i$
to $T_1$. Leave the earliest mark unchanged and renormalize.
Use nonnegative bounded measurable functions $c_{ij}$.
The extra cost for the true winner is precisely the sum of the
integrals against (2). The gain from normalization is at least
the mean mass removed, by $-\ln(1-t)\ge t$.

It suffices to count the power weight of the first point of
each attenuated label. Given $T_1=t,J_1=j$, the density for the
first $i$ point at $te^s$ in $ds$ is
$u_i te^s\exp[-u_it(e^s-1)]$. Conditional on this event, the
mean inverse-power sum, divided by $t^{-a}$, is at most
$1+e^{-as}+t/(a-1)$, since other points after the first
contribute at most the integral with rate one on $(t,\infty)$.
Jensen on the reciprocal, followed by averaging over $t$, gives
a lower density of first-point weight divided by $u_i u_j$ of
$$
 \int_0^\infty
  \frac{t e^{-b_{u_i}(s)t} e^{-(a-1)s}}
       {1+e^{-as}+t/(a-1)}\,dt
       \ \ge\ w_{u_i}(s).
$$
Use Jensen again with the normalized gamma density in the numerator.
Now maximize the saving pointwise in $c_{ij}$, first bounded
by an integer and then taking the increasing limit. This proves (4).

As an example, if $P_i=P_j$, a reversal is impossible and the
integral in (4) for that ordered pair equals $\int w_{u_i}(s)ds>0$.
More generally if the ratio $P_i/P_j$ is bounded by $e^b$, all
$s>b$ contribute the full weight. The estimate also applies
conditional on a row $X=x$ or a column $Y=y$ in the original
problem, using the very same label processes. For a latent of
score $S=M+B$ let $G_X,G_Y$ denote the mean savings from (4)
in the two applications. By the elementary ledger in
[Sparsity, Section 1](Sparsity.md) this gives
$$
      T\le S+\tfrac32(a-1)B+3j(a)\mathbb E d(r)
                          -\tfrac32(G_X+G_Y).
$$
Here $r=P(V|X,Y)$. This final estimate spends the entire
conditional-entropy slack. Adding a second refund using that same
slack would require a joint argument. In particular we have not
used this extra saving in [the numerical upper bound](tilt/README.md).

