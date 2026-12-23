# Localization by cuts of the posterior transition graph

This note gives an inequality for gluing deterministic codes on
submixtures. Its penalty for separating the pieces depends on
**disagreement about the group**, even when the latent within each
group has very high entropy. The consequence for large examples is
a quantitative obstruction in terms of small-set expansion.

The main bound (2) is also proved in Lean. The localization
consequences are paper proofs. The input on functional representation
uses the race of [Benson](https://github.com/DLorell/stoch_to_det/pull/5),
[Gillen](https://github.com/DLorell/stoch_to_det/pull/6) and
[Olson](https://github.com/AlexisOlson/natural-latents).
Use natural logs and finite alphabets. Write $Z=(X,Y)$ and let $V$
be any candidate latent with original score $S$. Let $T$ be the
deterministic optimum and $\tau$ the stochastic one. We keep
$B(U)=I(U;Y|X)+I(U;X|Y)$ for any variable $U$. For a partition
$G=g(V)$, write $\lambda_g=\Pr(G=g)$, $p_g$ for the conditional
source and $S_g$ for the conditional score of $V$ there. Omit null
terms. The exact chain rule is
$$
                  S=B(G)+\sum_g\lambda_g S_g.                \tag{1}
$$

## 1. Gluing

Put $r_i(z)=\Pr(V=i|Z=z)$ and
$$
 \mu_{ij}=\sum_z p_z r_i(z)r_j(z),\qquad
 d_G=\sum_{g(i)\ne g(j)}\mu_{ij}.
$$
Thus $\mu$ is symmetric, with marginal the prior $\pi$. It gives
the stationary flows of the reversible chain from $V$ to $Z$
and back to a fresh copy of $V$. In particular
$d_G=1-\mathbb E\sum_g\Pr(G=g|Z)^2$.

**Theorem.** For every $a>1$, with
$j(a)=a\ln\Gamma(1-1/a)-\gamma_{\rm Euler}$,
$$
 \boxed{\displaystyle
 T(p)\le \sum_g\lambda_g T(p_g)+\frac{3a-1}{2}B(G)
                                         +3j(a)d_G .}        \tag{2}
$$
The same bound holds for a stochastic grouping $G\leftarrow V$
conditionally independent of $Z$ given $V$, using its actual
conditional disagreement given $Z$. In (1) condition also the
witness on $G$. All bounds hold on disconnected supports.

**Proof.** Fix optimal deterministic codes $h_g$ for the sources
$p_g$. Use an exponential race to sample just $G$ at its true
posterior given $Z$, with independent seed $E$. At fixed seed
use the deterministic concatenation $W=(G,h_G(Z))$. Its unconditional
score before fixing the seed, by the chain rule, is
$B(G)+\sum_g\lambda_g T(p_g)$. For any such variable $U$ generated
by a channel from $Z,E$, put
$$
 D_X(U)=I(E;Z|U,X),\quad D_Y(U)=I(E;Z|U,Y),\qquad D_0(U)=I(E;Z|U).
$$
The average increase in the score on fixing the seed equals
$2D_X(U)+2D_Y(U)-D_0(U)$. Indeed expand
$I(X;Y)+3I(U;Z)-2I(U;X)-2I(U;Y)$, using $E\perp Z$.
Thus the increase is at most $3[D_X(U)+D_Y(U)]/2$.
But
$$
       D_X(W)=D_X(G)-I(E;h_G(Z)|G,X)\le D_X(G)
$$
and likewise for $Y$. It is here that the conditional codes being
deterministic matters. By the [race log-loss estimate](weighted/README.md)
applied to the grouped posterior,
$$
 \begin{aligned}
 D_X(G)&=I(G;Y|X,E)-I(G;Y|X)\\
       &=H(G|X,E)-I(G;Y|X)
          \le (a-1)I(G;Y|X)+j(a)d_G.
 \end{aligned}
$$
That estimate up to the chord bound holds for every $a>1$ including
with zeros, as explained in [Sparsity](Sparsity.md). Adding the
two bounds and choosing a seed of at most average cost proves (2).
For a stochastic grouping include the extra random label alongside
$V$ first. Its presence does not change the original score, and
the same proof applies.

**Formal proof.** [Groups.lean](Groups.lean) proves the linear
inequality before invoking any race, for every calibrated seed law.
Its lemma `refinement_bound` uses nonnegative conditional mutual
information to bound the expected increment in entropy on refining
a label. For each of $x=X,Y$ apply this to the refinements
$(G,x)\to(W,x)$ and $W\to(W,x)$ with weights $3/2$ and $1/2$.
Expanding the terms gives `glue_ledger`.
[Boundary.lean](Boundary.lean) then proves
`Solution.Structural.Groups.glue_closed` for arbitrary finite
group latents in the challenge definitions. To pass from Olson's
positive rows to arbitrary rows, mix the **joint** law with a
vanishing proportion of the product of the source and a uniform
label. In the probability simplex on complete maps, take a convergent
subsequence of the calibrated seed laws. Calibration passes to the
limit, and the expected conditional entropies at fixed seeds are
linear in the seed law. The redundancy is continuous in the joint
law. The mismatch is continuous with the source fixed, since only
nonzero source masses enter it. This proves the unrestricted
`exists_race_closed` estimate, also giving the direct rounding
bound `rounding` with $I_{p_g}(X;Y)$ in place of $T(p_g)$.
The Lean grouping input is itself the latent $G$ in (2), so the
conditional score decomposition (1) is unnecessary for its proof.

There is also the option of a charge $3H(G|Z)$ in place of
$3(a-1)B(G)/2+3j(a)d_G$, by using any deterministic simulation with
an independent seed, since $D_X(G),D_Y(G)\le H(G|Z)$.
The use of $d_G$ avoids an alphabet-dependent fee for very diffuse
exceptions. In particular, with $c>1$ and
$b_c=3j((2c+1)/3)$, (2) reads
$$
             T-cS\le \sum_g\lambda_g[T(p_g)-c S_g]+b_c d_G.   \tag{3}
$$
If $V$ is an unrestricted optimizer then so are the conditional
witnesses, since any improvement could be substituted in (1).
For a $k$-label optimum the conditional witnesses for a **partition**
are optimal with their respective label budgets, by the same
substitution.

## 2. A quantitative obstruction to small examples

For the rest of this note use
$$
 A_k=\sup_{p,V:\ |\operatorname{supp}V|\le k,\ S>0} T(p)/S
$$
over finite sources. The [budget theorem](Budget.md) treats these
constants separately. They increase to $C^*$ and are at most $C^*$.
They differ in definition from requiring an unrestricted optimum
of size at most $k$. Suppose a list of groups has conditional
witnesses of score at most $(1+\eta) S_g$ using at most $k$ labels
each. It follows from (3) that, if this holds for **all** groups,
$$
       T/S\le c + b_c\,d_G/S
               \quad(c>1,\ c\ge (1+\eta) A_k,\ S>0).          \tag{4}
$$
For some applications one wants a conclusion about just the small
groups, allowing an unrestricted complement. Take $c=C^*$ and set
$\Delta=c-(1+\eta)A_k>0$. If $T/S\ge c-\zeta$ then
$$
         \Delta\sum_{g\ \mathrm{small}}\lambda_g S_g
                     \le \zeta S + b_c d_G ,                 \tag{5}
$$
where small means precisely the assumed conditional approximation.
These statements use $T=0$ for zero scores. In (4), when all the
witnesses are conditional restrictions of $V$ using at most $k$
labels, $\eta=0$. The inequality has no dependence on the total
number of groups.

Here is the implication for expansion. Suppose each label $i$ has
component information $I_i=I(X;Y|V=i)\ge m>0$. This can be imposed
on approximate extremizers with a loss in ratio by the
[normalization theorem](Core.md). Allow elementary clusters of
labels, assuming any union of up to $k$ clusters is small in (5).
Use the graph on clusters, with masses $\pi$ and flows $\mu$ summed
on them. There is a set of clusters of total mass at most
$2\zeta S/(\Delta m)$ whose deletion leaves the following property.
For every set $U$ of at most $k$ remaining vertices,
$$
          \mu(U,\ \mathrm{remaining}\setminus U)
                    \ge \frac{\Delta m}{4b_c}\pi(U).         \tag{6}
$$
Indeed remove a nonempty violating set while possible. Form a
partition with each removed set a separate group and all the rest
one group. The total $d_G$ is twice the sum of the successive
outgoing flows at removal. If $w$ is the removed mass, it is at
most $\Delta m w/(2 b_c)$. Inequality (5) and $S_g\ge m$
give the claim. No bound on the individual priors is involved.

## 3. Bounded degree and the role of growth

For clarity one can make the degree in the last conclusion bounded
as well. Here take $V$ unrestricted optimal on a connected source
with $m\le I_i\le D$ for distinct active contacts. Use the Hellinger
metric $d(P,R)=\sqrt{1-h(P,R)}$ with $h=\sum\sqrt{PR}$ on joint
component laws. Fix $0<u<1$. For a small $s>0$ take a maximal
$s$-separated list of contacts from the ensemble, and assign each
contact to a nearest center. Take $s$ small enough that
$$
  2\sqrt2 s\le u/2,\qquad (1-4s^2)^2\ge 2/(2+\eta)
$$
for a chosen $\eta>0$. In any conditional union of clusters, each
cluster can be merged at weight $1+\eta$ by
[the merging inequality](Merging.md). Thus the original score
after merging is at most $(1+\eta) S_g$. Further, if a pair of
original labels has affinity at least $u$, their centers have
affinity at least $u/2$ by the triangle inequality for the
square-root vectors in $L^2$. Keep only graph edges between centers
of affinity at least $u/2$, omitting loops. The maximum degree is
at most $N(D,u/2,s,1/2)$ of [LocalSize](LocalSize.md). The omitted
off-diagonal flow is at most $S/\ln(1/u)$, since the replica bound
gives $\sum\mu_{ij}(-\ln h_{ij})\le S$.

Consequently (4) holds with
$$
      d_G\le \text{retained flow crossing the groups}
                                     + S/\ln(1/u).            \tag{7}
$$
In (6) one can use just the retained flows, with the same expansion
constant, if the deleted mass allowance is increased to
$2(\zeta+b_c/\ln(1/u))S/(\Delta m)$. This follows by the very same
removal argument. The parameters need not give a nonempty
remainder. In particular a very small $m$ obtained by demanding a
small loss in normalization can make this specific estimate vacuous.

There is a version using **information mass** instead. Give a set
weight $v(U)=\sum_{i\in U}\pi_i I_i$. The same deletion proves
(6) with $\Delta v(U)/(4b_c)$ on the right, at a deletion cost of at
most $2(\zeta+b_c/\ln(1/u))S/\Delta$ in information mass.
Also (3) for the singleton partition gives
$$
 (T/S-1)\le \tfrac32(a-1)+3j(a)\,d_V/S
$$
directly from (2) for any $a>1$. Hence for $T/S\ge 1+\epsilon$
one has $d_V/S$ bounded below by a positive function of $\epsilon$.
By [Core](Core.md), each distinct pair of affinity at least $u$
has $I_i>2^{-120}u^3$. Applying the replica bound at a fixed
sufficiently small $u$ shows that $v(\mathrm{all})/S$ is bounded
below by a positive constant depending only on $\epsilon$.
Thus the information-mass version can be nonvacuous uniformly
even as the requested loss in normalization decreases.

Finally, suppose a graph on clusters of this kind has balls of
radius $r$ of size at most $K_r$. Group the centers by a shared
exponential race, at each vertex using the uniform distribution
on its ball of radius $t$, with the **same** $t$ taken uniformly
from $0,\ldots,r-1$. Each group lies in a radius-$r$ ball. For
adjacent vertices $i,j$, the probability of getting the same
winner is at least
$|B_t(i)\cap B_t(j)|/|B_t(i)\cup B_t(j)|$, in fact equality by
using the first clock in the union. For $t\ge1$ this fraction
is at least $|B_{t-1}(i)|/|B_{t+1}(i)|$. The bound on expected
disagreement is at most
$$
               \frac{1+2\ln K_r}{r}                          \tag{8}
$$
by $1-x\le-\ln x$ and telescoping. For each original input graph
the average is over partitions, so we may fix a good one.
In (7) the retained flow crossing the groups is now at most
$d_V(1+2\ln K_r)/r$ with $k=K_r$. Since $d_V\le C_0 S$
by [Sparsity](Sparsity.md), this is effective for a class with
a uniform subexponential bound on the ball sizes. It also works
with flow-averaged log ball sizes by the same proof. The growth
hypothesis is substantive. Bounded degree alone only gives an
exponential bound. Nothing in this note establishes that the
unrestricted sharp ratio is exhausted by a class with slow growth.
