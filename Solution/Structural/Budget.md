# The hierarchy with a budget on the stochastic witness

For each $k\ge1$ define
$$
 \tau_{[k]}(p)=\min_{|\operatorname{supp}V|\le k}\mathcal E_p(V),
 \qquad A_k=\sup_{\tau_{[k]}>0} T/\tau_{[k]}
$$
on finite alphabets. Here $T$ is the **unrestricted** deterministic
optimum and $\mathcal E$ is exactly the original stochastic score.
Equivalently take the supremum of $T/\mathcal E(V)$ over all
positive-score witnesses on at most $k$ letters. The zero case in
this equivalence follows from the [zero theorem](Zero.lean). This
differs from $B_k$ of [Compact](Compact.md), which requires a
$k$-letter witness to be optimal even among unlimited alphabets.

**Theorem.** The numbers $A_k$ are computable reals,
$1=A_1\le A_2\le\cdots$, $B_k\le A_k$ and $\sup_k A_k=C^*$.
For $k\ge2$, each $A_k$ is attained when one allows standard Borel observations
on two copies of the simplex of dimension $k-1$. In particular
the search at fixed $k$ can use arbitrary finite witnesses for
lower bounds and has convergent, finite upper bounds.

The main point is the following estimate. For $k\ge2$ and any
$0<\epsilon\le1$, there is an effective $s(k,\epsilon)>0$
independent of the input alphabets such that
$$
         0<\tau_{[k]}\le s(k,\epsilon)
       \quad\Longrightarrow\quad
         T\le (A_{k-1}+\epsilon)\tau_{[k]}.                  \tag{1}
$$
For example for **any binary latent** with $\mathcal E(V)\to0$
we have $T\le(1+o(1))\mathcal E(V)$. The same conclusion holds
when one of its priors tends to zero, since
$I(X;Y)\le\mathcal E(V)+H(V)$ and the constant code is available.
These assertions need no symmetry or optimality of the proposed
binary witness. The deterministic approximation can use a binary
or constant code in the small-error assertion for $k=2$.

These are paper proofs. No feasible kernel for an unrestricted
optimum is presumed. In particular, a conditional component of a
budgeted optimum need not satisfy the hypercontractivity test in the
[Lean equality theorem](Equality.lean).

## 1. What survives of contact geometry

Fix an optimum with at most $k$ labels, delete unused labels and
write $S$ for its score, $p$ for the source and $Z=(X,Y)$. Write
$P_i$ for the law of $Z$ given label $i$, $I_i=I_{P_i}(X;Y)$,
$\pi_i$ for the prior, $r_i,u_i,v_i$ for the label posterior given
$Z,X,Y$ respectively. Put
$$
 B_X=I(V;Y|X),\quad B_Y=I(V;X|Y),\quad
 S=B_X+B_Y+\sum_i\pi_i I_i.
$$
If a label occurs at either endpoint of a used cell, it occurs on
that cell. Otherwise adding $\delta$ conditional mass to the label
there, from an active label, gains $3\delta\ln(1/\delta)+O(\delta)$
from the joint posterior entropy and costs at most
$2\delta\ln(1/\delta)+O(\delta)$ from the two marginal conditional
entropies, per unit cell mass. No new label is used. Thus each
$P_i$ occupies a union of components of the support graph, and
on its support
$$
       r_i\propto (u_i v_i)^{2/3}\pi_i^{-1/3},\qquad
       P_i=w(P_{iX}P_{iY})^{2/3}.                            \tag{2}
$$
Here the normalization in the first equation is across labels
and $w$ is common on each cell. This follows by differentiation,
or directly by the fitted log-sum identity of
[Interpolation](Interpolation.md), which keeps the budget fixed.
One consequence for **any** new assignment with conditional laws
$Q_i\ll P_i$ and probabilities $l_i$ is
$$
 \mathcal E(\text{new})-S
 =\sum_i l_i[3D(Q_i\Vert P_i)-2D(Q_{iX}\Vert P_{iX})
                                -2D(Q_{iY}\Vert P_{iY})].     \tag{3}
$$
Indeed $3\ln P_i-2\ln P_{iX}-2\ln P_{iY}=3\ln w$. Its expectation
after averaging the components is unchanged. Now expand
$\mathcal E=\Psi(p)-\sum_i\pi_i F(P_i)$ as in the question,
where $\Psi=H(X|Y)+H(Y|X)$.

For two active labels with laws $P,R$, write $h=\sum\sqrt{PR}$
and $I=I_P(X;Y)$. We need a dichotomy uniform also in the **other**
component and its prior. Under $P$ put
$$
 A=(R_X/P_X)^{1/3},\qquad B=(R_Y/P_Y)^{1/3}.
$$
As in [Core](Core.md), $\mathbb E[B^2|X]=A$ and
$\mathbb E[A^2|Y]=B$ by (2). These relations still hold on a
component exclusive to $P$, by setting both variables to zero
there. Each third moment is at most one and
$\mathbb E_P A^2B^2\le1$. With $a=\mathbb E A=\mathbb E B^2$,
$b=\mathbb E B=\mathbb E A^2$, we have
$$
       |h-ab|\le2\sqrt I,\qquad a(1-a)+b(1-b)\le4 I^{1/6}.
                                                               \tag{4}
$$
For clarity, for $1<d\le2$ and $f$ with absolute $d$th moment
at most one under $P$ and $P_XP_Y$, the two expectations differ
by at most $2 I^{1-1/d}$. Use the density of the difference
relative to the sum, bounded by one, with squared integral at
most $2I$ by Hellinger, and apply Hölder. Test $AB$ at $d=2$.
For $AB^2$ at $d=6/5$, use
$\mathbb E[A^{6/5}|Y]\le B^{3/5}$ under $P$. The difference
is $b-a^2$, and the opposite test gives $a-b^2$.
In particular if $\min(a,b)\le1/2$ then $h\le 10 I^{1/6}$
for $I\le1$. Otherwise $1-h\le10 I^{1/6}$. Thus at very low
$I$ another component is nearly identical or nearly disjoint.
There is no conclusion here that the first option forces equality.

The following elementary replica estimate will also be used. For
two posterior draws with flow $\mu$ in [Groups](Groups.md),
$$
                     \sum_{ij}\mu_{ij}(-\ln h_{ij})\le S.     \tag{5}
$$
Terms of mass zero are omitted. Conditional on $i,j$ the average
of the two divergences of $Z$ to $P_i,P_j$ is at least
$-\ln h_{ij}$ by comparison with their normalized geometric mean.
The expectation of that average is $I(V';Z|V)$, at most $S$ by
[Olson's replica identity](../Olson/Replica.lean). This estimate
does not require optimality.

## 2. Combining two similar labels with appreciable priors

Here is an estimate for a bit with both priors at least $\eta>0$.
Write $u,v$ for the label-one posteriors, $\lambda$ for its prior,
$A=\operatorname{Var}u$, $B=\operatorname{Var}v$. Let
$n\ge2$ be an integer. If $A,B\le \eta^n/(4n^2)$ its gain
$I(X;Y)-\mathcal E(V)$ is at most $\mathcal E(V)/(n-1)$.

In fact put
$$
 W=(u-\lambda)(v-\lambda)/(\lambda(1-\lambda)),\qquad L=1+W.
$$
For the fitted soft score $H_s$ of [TwoMeasures](TwoMeasures.md),
Hölder and Cauchy–Schwarz give
$$
 H_s\le L[\sqrt{uv}+\sqrt{(1-u)(1-v)}]^2
              \le L(1-(u-v)^2).
$$
Under the product of the two observation marginals, $u,v$ are
independent. Use $0\le L\le1/\eta$ for the Taylor bound on $L^n$
and $L^n\ge1+nW$ in the subtraction. Then
$$
 \begin{aligned}
 \mathbb E H_s^n
 &\le 1+\tfrac12 n(n-1)\eta^{2-n}\mathbb E W^2
                         -\mathbb E(1+nW)(u-v)^2\\
 &\le 1-(A+B)+[2n(n-1)\eta^{-n}+4n/\eta]AB
 \le 1 .
 \end{aligned}
$$
This uses $\lambda(1-\lambda)\ge\eta/2$. The variational
inequality for relative entropy and the fitted soft score
give $I(X;Y)\ge n\mathbb E_p\ln H_s\ge
n(I(X;Y)-\mathcal E(V))$, proving the claim.
Both variances are at most the total variation between the two
component laws, since $\mathbb E|u-\lambda|$ equals
$2\lambda(1-\lambda)$ times the total variation on that side.

For a pair within a larger witness, use this estimate conditionally
on membership in the pair. The cost of merging that pair is its mass
times its conditional gain. The mass times its conditional score
is at most $S$ by (1) of [Groups](Groups.md). So if the hypothesis
holds with the conditional priors and laws, one can remove a label
at a cost at most $S/(n-1)$.

## 3. One large label and several rare similar labels

This is the delicate case. A small prior is insufficient reason to
discard a label. A very rare event could be much more informative
than the whole error budget. We construct an explicit hard code
and use both negative marginal divergences in (3).

In this section take the source to have full support, so (2) gives
positive posteriors everywhere. We will remove this restriction by
continuity. Relabel the large component as 0. Fix parameters $L,H$ with
$$
 L\ge\max(128,4(\ln(2k)+1),H+\ln(8k)),\qquad H>0 .
$$
Assume
$$
 \pi=1-\pi_0\le e^{-L},\qquad
 \operatorname{TV}(P_0,P_j)\le e^{-H}/(4k)
                                 \quad(j\ne0).                \tag{6}
$$
Let $r=1-r_0,\ u=1-u_0,\ v=1-v_0$, and $F_0=\{r>1/2\}$,
$q=p(F_0)$. On $F_0$ choose a largest rare posterior $r_j$,
breaking ties consistently, so $r_j\ge1/(2k)$. Use label $j$
**only if**
$$
                   u_j\ge\pi_j^{3/4},\qquad v_j\ge\pi_j^{3/4}.
                                                               \tag{7}
$$
Call the assignment sets $A_j$, with masses $q_j$. Let $E$
be the remainder of $F_0$, of mass $b$. Use label 0 on $E$
and on $F_0^c$. All assignments have positive original posterior.

### 3a. Moment bounds on the large component

Use the expectation $\mathbb E_0$ under $P_0$. For the aggregate
rare event or any single rare label, use temporarily $r,u,v$
for the three corresponding posteriors. Then
$$
 \mathbb E_0[(\sqrt r-\sqrt u)^2+(\sqrt r-\sqrt v)^2]\le 2S,
 \qquad I_0\le2S.
$$
This follows by $P_0\le2p$, binary data processing on the
conditional divergences and Hellinger. In particular under $P_0$
the expectation of $(\sqrt u-\sqrt v)^2$ is at most $4S$.
Under $P_{0X}P_{0Y}$ it is at most $12S$. To check this, compare
the product and joint square-root densities multiplied by
$\sqrt u-\sqrt v$, which has absolute value at most one.
Use the squared triangle inequality with factor two and the
Hellinger bound by $I_0$. Thus
$$
 \operatorname{Var}_0\sqrt u,\operatorname{Var}_0\sqrt v\le12S,
             \qquad \operatorname{Var}_0\sqrt r\le28S.
$$
For any of these coordinate posteriors of prior $w$, whenever
$t\ge 8 w$,
$$
     P_0(u\ge t)\le 48 S/t,\qquad
     \mathbb E_0[u\,\mathbf1_{u\ge t}]\le48S.                 \tag{8}
$$
Indeed $\mathbb E_0\sqrt u\le\sqrt{2w}\le\sqrt t/2$.

For the aggregate $r$ we need the improvement
$$
       P_0(F_0)\le144 S/L,\qquad
       \operatorname{Var}_0 r\le 400 S/L.                    \tag{9}
$$
Set $\lambda=e^{-L/8}$ and let $D=\{u,v\ge\lambda\}$.
Its product probability under $P_{0X}P_{0Y}$ is at most
$96 e^{-3L/4}S$, using (8) on one side and
$\mathbb E_0 v\le2\pi$ on the other. The relative entropy
test with function $(L/2)\mathbf1_D$ gives $P_0(D)\le6S/L$.
On $r\ge\sqrt\lambda$ but $u<\lambda$, the binary divergence
from $r$ to $u$ is at least $r(\ln(r/u)-1)\ge Lr/32$.
Include the analogous column case to get
$\mathbb E_0[r\mathbf1_{r\ge\sqrt\lambda}]\le72 S/L$.
This proves the first part of (9). For the second split $r$ at
$\sqrt\lambda$. The clipped part is a $2\lambda^{1/4}$-Lipschitz
function of $\sqrt r$, and the squared excess is bounded by
$r\mathbf1_{r\ge\sqrt\lambda}$. Thus the variance is at most
$(224\sqrt\lambda+144/L)S\le400 S/L$.

On $E$ the divergence of the chosen coordinate from $r_j$ to
its small predictor is at least $L/(4k)$ by the same binary
bound. Hence
$$
                  b\le 4k S/L.                               \tag{10}
$$
Also, for a row or column, we have
$$
 \begin{aligned}
        p(u_0<1/2)&\le 200(S+q),\\
        P_{jX}(u_j\ge\pi_j^{3/4})&\le 200(S+q)/\pi_j.        \tag{11}
 \end{aligned}
$$
On $F_0^c$ use $p\le 2P_0$ and (8) with the respective thresholds.
For the second bound use $\pi_j\,dP_{jX}=u_j\,dp_X$.
The contribution from $F_0$ is at most $q$ before dividing by
the prior.

### 3b. Cost at the large label

Write $Q_0=p(\cdot|\text{assigned 0})$ and $q_0=1-q+b$.
The unnormalized assigned measure has density
$w=\pi_0\mathbf1_{\text{assigned 0}}/(1-r)$ relative to $P_0$.
For $c=\pi_0/(1-\mathbb E_0 r)\in[1/2,2]$,
$$
 q_0D(Q_0\Vert P_0)
 \le\mathbb E_0[w\ln(w/c)-w+c].
$$
This uses nonnegativity of the scalar divergence between $q_0$
and $c$. On $F_0^c$ the integrand is at most
$(w-c)^2/c\le32(r-\mathbb E_0 r)^2$. On $F_0$ keep the term
$c$ and, on $E$ only, the upper bound $w\ln(1/(1-r))$
for the other terms. By (9),
$$
 3q_0D(Q_0\Vert P_0)
       \le 40000 S/L+3\int_E \ln(1/r_0)\,dp.
$$
On $E$, using the selected $j$ before the test (7), equation
(2) gives
$$
 3\ln(1/r_0)=3\ln(1/r_j)+2\ln(u_jv_j)-\ln\pi_j+
                    \ln\pi_0-2\ln(u_0 v_0)
        \le 3\ln(2k)-2\ln(u_0 v_0).
$$
Here $2\ln(u_jv_j)\le(3/2)\ln\pi_j$ by the failed test.
The negative terms in (3) pay for the last two logarithms.
Indeed for $b>0$ set $\sigma=b/[400(S+q)]$. The test
$f(x)=\ln_+(\sigma/u_0(x))$ has
$\int e^f dP_{0X}\le 1+\sigma p(u_0<1/2)/\pi_0\le 1+b$
by (11). The variational inequality gives
$$
 q_0 D(Q_{0X}\Vert P_{0X})\ge
           \int_E\ln(1/u_0)\,dp - b(1+\ln(1/\sigma)).
$$
The left side is also nonnegative when $b=0$.
Using the column estimate, the label-zero contribution to (3)
is therefore at most
$$
  40000 S/L+b[3\ln(2k)+4+4\ln(400(S+q)/b)] .                \tag{12}
$$
A term with zero multiplier here and below is omitted.

### 3c. Cost at the rare labels and conclusion

For each assigned $j\ne0$ of positive mass let $Q_j=p(\cdot|A_j)$.
Then
$$
  D(Q_j\Vert P_j)\le\ln(2k\pi_j/q_j),\qquad
  D(Q_{jX}\Vert P_{jX})\ge\ln(\pi_j/[200(S+q)]).
$$
The first follows from $r_j\ge1/(2k)$ everywhere on $A_j$.
The second follows by data processing to (7) and (11).
The two marginal savings yield the upper bound
$$
 q_j[3\ln(2k)+4\ln(400(S+q)/q_j)+\ln(q_j/\pi_j)]
$$
on this label in (3). But
$$
 q_j/\pi_j\le 2k P_j(F_0)\le 2k(2\pi+e^{-H}/(4k))\le e^{-H}.
$$
For the middle bound use (6) and $P_0(F_0)\le2\pi$,
since $P_0(F_0)\le p(F_0)/(2\pi_0)\le\pi/\pi_0$.
Add (12) and bound the entropy of the at most $k$ pieces
of $F_0$ by $\ln k$. Including (10), the hard code has score
at most
$$
   S+\frac{40000+4kH}{L}S
    +q[-H+3\ln(2k)+4+4\ln(400k(S+q)/q)].                    \tag{13}
$$
In particular it suffices for a factor of $1+\epsilon$ to choose
$$
 \begin{aligned}
 H&\ge 3\ln(2k)+4+4\ln(800k)+4\ln(8/\epsilon),\\
 L&\ge (80000+8kH)/\epsilon
 \end{aligned}
$$
in addition to the earlier requirements. For $q\ge S$ the bracket
in (13) is nonpositive. For $0<q<S$ use
$4q\ln(\epsilon S/(8q))\le\epsilon S/(2e)$.

## 4. Proof of the small-score theorem

Fix $k,\epsilon$ and take $H,L$ as specified above,
$\eta=e^{-L}/k$, and $n=1+\lceil16/\epsilon\rceil$. Choose a
positive $\delta$ with
$$
        \delta\le \min\{e^{-H}/(4k),\ \eta^n/(4n^2)\}.
$$
Use $a=1+\epsilon/6$ and take $D>0$ so large that
$3j(a)/D\le\epsilon/4$. This is effective, for instance use
$\Gamma(v)\le1/v+1$ on $0<v<1$ from the integral.
We may decrease $\delta$ to ensure $\delta\le e^{-D}/2$.

First take $p$ of full support and designate a largest prior
as label 0. If fewer than $k$ labels are used the claim is
immediate. By (4) with $I_0\le kS$, for all sufficiently small
$S$ every label $j$ satisfies
$$
 \operatorname{TV}(P_0,P_j)\le\delta\qquad\text{or}\qquad
                         h(P_0,P_j)\le e^{-D}/2 .
$$
In choosing the threshold insist in the first case also on
$\|\sqrt{P_0}-\sqrt{P_j}\|_2\le\delta$, which implies the
total variation estimate. For example it suffices to take
$kS\le1$ and $10(kS)^{1/6}\le\min(\delta^2/2,e^{-D}/2)$.
Split off the first group, containing label 0. Every cross
affinity is then at most $e^{-D}$ by Cauchy–Schwarz.

* If both groups occur, (5) gives $d_G\le S/D$. Both conditional
  scores are witnessed with at most $k-1$ labels. By (2) of
  [Groups](Groups.md), with $(3a-1)/2=1+\epsilon/4$,
  $T\le (A_{k-1}+\epsilon/2) S$. For $k=2$ this uses just the
  two conditional constant codes and the hard group decision.
* Otherwise all labels are in the first group. If a second prior
  is at least $\eta$, the conditional priors on its pair with 0
  are both at least $\eta$. Section 2 permits merging and gives
  $T\le A_{k-1}(1+1/(n-1))S\le(A_{k-1}+\epsilon)S$
  using $A_{k-1}<7$ from [the Lean bound](../../Solution.lean).
  For $k=2$ the merged latent is constant.
* If all other priors are smaller than $\eta$, their sum is at
  most $e^{-L}$, and Section 3 proves the stronger direct
  hard-code bound $T\le(1+\epsilon)S$.

This proves (1) for full support. To pass to any specified finite
support, take $s(k,\epsilon)$ to be **half** a positive threshold
allowed above. Approximate by full-support laws. Both optima are
continuous on each finite simplex by compactness of the channel
set and finite enumeration. The same is true for the hard
minimum restricted to constant and binary codes. This proves
(1) and the strengthened binary conclusion. In particular (1)
holds against *any* witness with at most $k$ labels and score
at most $s(k,\epsilon)$ by first optimizing with this budget.

## 5. Attainment and effective convergence

The monotonicity assertions follow from the definitions and the
finite reduction in [Challenge](Challenge.lean), with $A_1=1$
for example by [Compact, Section 1](Compact.md).
We give details on the computational content as the treatment of
small errors is essential. Work first with standard Borel inputs of
finite mutual information, and finite output codes as in Compact.
For any $k$-letter channel, the induced channel on finite observation
partitions still has $k$ letters. Both its score and the optimal hard
score on generating finite partitions converge to the indicated
scores, by Compact, Section 1. Thus the bounds with $A_k$ apply
also to these inputs.

Given a sequence of finite witnesses with ratio tending to
$A_k>A_{k-1}$, (1) gives a uniform positive lower bound on the
scores. They are also bounded above since $T\le I(X;Y)\le S+\ln k$.
Replace both observations by their posteriors over the given label
set. This cannot decrease $T-cS$ for any $c>1$, by
[Core, Section 4](Core.md), without assuming unrestricted optimality.
The joint laws of the two posterior vectors and the label are now
in the compact calibrated space $\mathcal P_k$ of
[Compact, Section 3](Compact.md). Pass to a weak limit and take
also a subsequential limit $t>0$ of the **original** scores.
The function $T-cS=cG_s-D-(c-1)I$ is upper semicontinuous
on this space, taking value $-\infty$ at infinite mutual
information. Here $G_s$ is the given witness gain and $D$ is
the maximal hard gain. Thus at the limit
$$
                  T-cS\ge(A_k-c)t\quad(c>1).
$$
Taking $1<c<A_k$ gives finite mutual information and positive
score by the general zero case, then $c=A_k$ gives attainment.
Inductively, if $A_k=A_{k-1}$ pad a previous maximizer with an
unused label. The one-label case needs care in this description.
The posterior simplex with just one label is a single point and
has **no** positive-error maximizer. At $k=1$ use the binary
source of Compact directly. At $k=2$ one has $A_2>1$, for example
by [the binary examples](binary/README.md). Thus the claimed
positive-score attainment on posterior simplexes starts at $k=2$.

For rational $c>1$ let $F_k(c)=\sup(T-cS)$ over finite inputs
and $k$-letter witnesses, allowing zero scores. This nonnegative
number is computable. Indeed for $\eta\downarrow0$, $\eta<1/2$,
let $N=(1+\lceil k/\eta\rceil)^k$ and maximize $T-cS$ over a
single simplex of joint probabilities on $[N]\times[N]\times[k]$.
Its maximum $f_\eta$ satisfies
$$
    f_\eta\le F_k(c)\le f_\eta+4c[h_2(\eta)+\eta\ln k] .       \tag{14}
$$
Use the posterior quantization inequality (11) of Core, whose
proof applies to the given channel. The displayed entropy is
binary in nats. Finite probability grids and the entropy
continuity bound stated in Compact approximate $f_\eta$ to any
accuracy. No approximation of an unrestricted optimum is needed.

To see that this computes $A_k$, suppose an upper bound $U$ on
$A_{k-1}$ is in hand. For $c\ge U+\epsilon$, $c>1$, (1) implies
$$
       A_k>c+\epsilon\quad\Longrightarrow\quad
                       F_k(c)\ge s(k,\epsilon)\epsilon.
$$
The implication follows by selecting a violating witness.
By (14) we can bound $F_k(c)$ from above, so for each $c>A_k$
choose a sufficiently accurate $U$ by induction and interleave
the tests for rational $\epsilon>0$ as small as desired.
Whenever the upper estimate is strictly below the displayed
threshold, $c+\epsilon$ is a certified upper bound. Retain the
best running bound, starting with 7. The lower bounds come from
enumerating rational laws on finite observation and witness
alphabets with positive scores and taking the best certified
ratios. Density and continuity give convergence. This proves
computability. The thresholds above are very small and this is
not intended as a practical algorithm.

A uniform truncation rule for $k$ would now make the full real
$C^*$ computable. Neither this theorem nor [the graph reduction](Groups.md)
supplies such a rule.
