# Cut and merge: where the deterministic excess sits at the extremal example

This note records one exact identity and a floating-point study of the
[34-symbol cyclic example](packing34/README.md). The identity (1), the
label-merging identity and the merge inequality (3) are checked by the
Lean kernel in [CutMerge.lean](CutMerge.lean). **Every number below is a floating-point calculation, not a
proof**, unless it is quoted from the certified receipt. The study tests
the rounding routes of [Operators](Operators.md) and
[Bottleneck](Bottleneck.md) against the best known obstruction.
Logs are natural. Run [lab/study34.py](lab/study34.py) to reproduce.

**Later corrections.** Section 3 was revised after the composition
question was settled in [compose](compose/README.md). Section 4 is
superseded by [Screens](Screens.md), which also corrects its table.
Sections 6 and 7 are new.

## 1. The identity

Let $Z=(X,Y)$, let $V$ be any finite latent and $G=g(Z)$ any
deterministic code. For a variable $U$ and a conditioning variable $W$
put
$$
 \Gamma(U|W)=2I(U;X|W)+2I(U;Y|W)-3I(U;Z|W).
$$
Every latent has score $\mathcal E(U)=I(X;Y)+3I(U;Z)-2I(U;X)-2I(U;Y)$.
Apply this to the pair $(V,G)$ and expand by the chain rule in both
orders. Then
$$
 \mathcal E(V)-\Gamma(G|V)=\mathcal E(V,G)=\mathcal E(G)-\Gamma(V|G).
$$
Since $H(G|V,Z)=0$ this reads
$$
 \boxed{\;\mathcal E(G)-\mathcal E(V)
   =\underbrace{\sum_i\pi_i\,[2H_{P_i}(G|X)+2H_{P_i}(G|Y)-H_{P_i}(G)]}_{\text{Cut}}
   +\underbrace{2I(V;X|G)+2I(V;Y|G)-3I(V;Z|G)}_{\text{Merge}}\;}  \tag{1}
$$
where $P_i$ is the law of $Z$ given $V=i$. This is equation (3) of
[Bottleneck](Bottleneck.md) regrouped. The first term is the loss of
$F=3H(Z)-2H(X)-2H(Y)$ when each component is cut by the code, averaged
over components. It is nonnegative when $V$ is a stochastic optimum,
because no refinement of an optimum gains. The second term is the cost
of merging the components inside each block. It can have either sign.
Consequently
$$
 T-\tau=\min_{g}\,[\mathrm{Cut}_g+\mathrm{Merge}_g]             \tag{2}
$$
for any optimal $V$. Equivalently, with the common kernel $w$ of the
optimum, $T-\tau$ is the least average of the tensor defect
$G_w$ of [Stability](Stability.md) over the blocks of a partition.

**Lean.** [CutMerge.lean](CutMerge.lean) proves (1) as `cut_merge`
for every finite latent and every code, with the pinned definitions
of the score and of the deterministic expression, and the consequence
$T\le S(V)+\mathrm{Cut}_g+\mathrm{Merge}_g$ as `T_le_cut_merge`.
The equality (2) and the sign of the cut term at an optimum are not
formalized.

## 2. The 34-symbol example

Use the source and the rational witness of [the grid](packing34/grid.txt).
The witness has score $0.4319663947$ and is a fixed point of the fitted
alternating iteration to all displayed digits. Its posterior entropy is
$H(V|Z)=2.2919$, its replication increment is
$\alpha=I(V';Z|V)=0.3466$ and its collision deficit is
$d_V=0.8820$. Midpoint bands with $k$ arcs give

| $k$ | score | score$/\tau$ | Cut | Merge | $I(V;Z|G)+3H(G|V)$ |
|---|---|---|---|---|---|
| 2 | 0.98289 | 2.2754 | 0.2515 | +0.2994 | 1.557 |
| 3 | 0.87017 | 2.0144 | 0.3772 | +0.0610 | 1.660 |
| 4 | 0.87480 | 2.0252 | 0.5038 | −0.0610 | 1.877 |
| 5 | 0.94473 | 2.1870 | 0.6336 | −0.1209 | 2.146 |

A search with restarts found a code of score $0.8701723$, within
$6.3\cdot10^{-4}$ of the certified lower bound $0.8695459$ for $T$.
The annealing search of [Screens](Screens.md) later found $0.8697674$.
Three observations follow.

* **Cutting carries the excess.** At the best code $86\%$ of $T-\tau$
  is the cut term. The merge term is $0.14\,\tau$ and changes sign
  between three and four arcs.
* **The positive part alone is far too large.** The two nonnegative
  terms kept by $T\le S+D_3$ sum to $1.66=3.84\,\tau$ at the best
  band code, against a true excess of $1.014\,\tau$. The two savings
  in (3) of Bottleneck remove $1.22$. An analysis that discards them
  starts from a loss of this size on this code. This is a statement
  about the band code. The minimum defining $D_3$ was not computed.
* **The bounds below lose even on the right code.**

## 3. Three relaxations on the same code

With the same three arcs of labels as groups, the value of each
upper bound is

| Bound | value$/\tau$ |
|---|---|
| Exact score of the code (fitted block marginals) | 2.0144 |
| Composed centres $\mathbb E\ln(P/D(LA,LB))$, local search over $L$ | 2.5850 |
| Merged centres $\pi_C(\bar a_C\bar b_C)^{2/3}$ | 2.5982 |
| $\tau+J_3$ of [Operators, Section 4](Operators.md), group rows with fitted $q_C$ | 3.2706 |
| $\tau+J_3$, local search over positive contractions with three rows | 3.2713 |

The local searches used smoothed maxima and L-BFGS from perturbed arc
starts and random starts. They returned hard arcs. With four rows the
values were $3.346$ and $2.808$.

**What is now known about the composed centres.** For a fixed
assignment of cells to rows the composed bound is a concave program
([compose, Theorem 1](compose/README.md)). So $2.5850$ is the global
optimum for the three-arc assignment, up to floating point. It is
not the minimum over contractions: a contraction with one row
reproduces the constant code, whose value on this source is
$I(X;Y)=2.5256\,\tau$. The earlier statement that composition
cannot reach below about $2.58$ here is withdrawn. Only band
assignments were examined, and no lower bound on this source is
claimed.

The obstruction is instead proved on a binary law.
**For the rational chord law of [compose, Theorem 2](compose/README.md),
every nonnegative contraction gives
$\mathbb E\ln(P/D(LA,LB))\ge I(X;Y)\ge2.37285\,\tau$, while
$T\approx1.6233\,\tau$.** This is computer-assisted with integer
intervals. Since $\tau+J_3\ge\min_L\mathbb E\ln(P/D(LA,LB))$ by the
Cauchy–Schwarz step, the bound $\tau+J_3$ is at least
$2.37285\,\tau$ on that law as well.

**The values $3.2706$ and $3.2713$ for $\tau+J_3$ remain local
optima. No lower bound on that minimum over contractions was proved
on the 34-symbol source.** With these caveats:

* On the three-arc assignment the Cauchy–Schwarz step in (10) of
  Operators costs about $0.69\,\tau$.
* On the same assignment, replacing the fitted block marginals by
  positive combinations of the contact vectors costs $0.57\,\tau$.
  The hard block marginal is the arc smeared by half the difference
  $X-Y$. A merged contact marginal is smeared also by the latent
  noise. For $X=W+N_1$, $Y=W+N_2$ with flat $W$ and unit Gaussian
  noises, the optimal Gaussian latent is the midpoint plus noise of
  variance $3/2$, and the two variances are $1/2$ and $2$.
* A proof that composes the optimal contacts with one common positive
  contraction cannot give a universal constant below $2.37285$. A
  sharper starting latent than the optimum is needed. The entropy
  path of [EntropyPath](EntropyPath.md) supplies one, and so does
  tempering the posterior. For a fitted optimum and any other
  channel $r'$,
  $\mathcal E(r')\le\tau+3\,\mathbb E\,D(r'_Z\Vert r_Z)$ by
  [Budget, equation (3)](Budget.md).

## 4. A test for expansion that is not yet decisive

**Superseded.** The test was run through 30 vertices in
[Screens](Screens.md). No cubic distance-regular graph came near
the cycle of the same size. Several quotients in the table below
were search artifacts: with a reliable hard search the values are
$1.809$ for Petersen and $1.927$, $1.968$ for $C_{10}$, $C_{14}$.
The original text follows.

[Groups](Groups.md) leaves open whether a high-ratio family can have
an expanding posterior graph. A canonical way to realize a prescribed
overlap geometry is a distance kernel on a vertex-transitive graph,
$p(x,y)\propto w_{d(x,y)}$. The cyclic examples are the case of a
cycle. [lab/graphs.py](lab/graphs.py) optimizes the weights for the
quotient of a heuristic hard score and a soft score from the fitted
iteration. Both are upper bounds for their optima, so the quotient
bounds nothing. With a small Nelder–Mead budget the best quotients
were

| Graph | vertices | quotient |
|---|---|---|
| $K_3$, $K_4$ | 3, 4 | 1.781, 1.757 |
| cube $Q_3$ | 8 | 1.791 |
| Petersen | 10 | 1.843 |
| cycles $C_6$, $C_{10}$, $C_{14}$ | 6, 10, 14 | 1.796, 1.773, 1.760 |

These came from earlier versions of the script with other starting
weights and random starts, so a rerun can differ.
Many starts ended on the plateau where the quotient is one. The
Heawood run found nothing else. At ten vertices the cubic cage is
not worse than the cycle, but the cycles need thirty symbols to pass
two, and the cages of that size were not run. **This test is open.**
The Tutte–Coxeter graph with 30 vertices and girth 8 is the natural
comparison with the 30-symbol cycle. A quotient above the cycle's
would need certification by block prices before it means anything.

## 5. Formulations checked against the notes

The following were derived independently in this session and then found
in the existing notes, which is a consistency check and no new result:
the exactness $T=\min_V[\mathcal E(V)+3H(V|Z)]$ and the concave path
of [EntropyPath](EntropyPath.md), the group penalty
$-3\ln r_z(C)+D_{3/4}$ of Operators, and the Gaussian strip value
$\tau=\tfrac32\ln\tfrac43$ at latent variance $3/2$.

One reformulation of the label-reduction question may be useful.
Put $\Phi(s)=\sup_p f_p(s)/\tau(p)$ for the path function $f_p$ of
EntropyPath. Concavity of each $f_p$ gives
$$
 1+\tfrac s3(C^*-1)\le\Phi(s)\le C^*,\qquad
 C^*\le1+\tfrac3s(\Phi(s)-1)\quad(0<s\le3).
$$
So a universal bound on the entropy-penalized problem at **any**
single $s$ bounds $C^*$. Whether $\Phi(0+)=1$ is exactly the question
of a dimension-free near-optimal latent with posterior entropy
$O_\varepsilon(\tau)$. It is open. In a one-dimensional continuum the
heuristic balance of a merge cost of order $\delta^4$ against
$s\ln(1/\delta)$ gives $H(V_s|Z)\approx\tfrac14\ln(1/s)$, which is
integrable at zero.

## 6. Rounding from a sharper latent: numbers and two limits

**Floating point.** Run `uv run paths.py path binary six C14 C34`
and `uv run paths.py race binary six C14 C34` in [lab](lab/README.md).
The sources are the sharp binary law, the symmetrized six-symbol law,
the cyclic optimum at 14 symbols from [Screens](Screens.md) and the
certified 34-symbol source.

**The path.** $f(s)=\min_V[\mathcal E(V)+sH(V|Z)]$ is estimated from
above by the lower envelope of the lines of about 700 channels:
continuation in $s$ upward from the soft optimum and downward from
the best code, and random starts at fixed $s$ that are then cooled.
Every line is a true upper bound for $f$, and the envelope is concave
by construction. The single continuation of the last session stalls
on a six-arc branch for $s\ge0.6$ and is $0.3\,\tau$ too high there.

| source | $T/\tau$ | $f(0.1)/\tau$ | $f(0.5)/\tau$ | $f(1)/\tau$ | $f(2)/\tau$ | $f(2.5)/\tau$ |
|---|---|---|---|---|---|---|
| binary | 1.8184 | 1.1253 | 1.5015 | 1.7452 | 1.8179 | 1.8184 |
| six symbols | 1.9521 | 1.0839 | 1.3477 | 1.5872 | 1.8827 | 1.9521 |
| cycle, 14 | 1.9685 | 1.1234 | 1.4462 | 1.6702 | 1.9349 | 1.9677 |
| cycle, 34 | 2.0138 | 1.1238 | 1.4335 | 1.6679 | 1.9514 | 2.0068 |

The last row uses the lighter hard search of the path script, whose
best code is $2.0138\,\tau$ and not $2.0135\,\tau$.

| source | $H(V_s|Z)$ at $s=0.01$ | at $0.1$ | at $1$ | at $2$ | $\kappa=H/\mathcal E$ at $0.01$ | at $1$ |
|---|---|---|---|---|---|---|
| binary | 0.251 | 0.224 | 0.040 | 0.001 | 1.32 | 0.14 |
| six symbols | 0.192 | 0.173 | 0.084 | 0.043 | 0.88 | 0.32 |
| cycle, 14 | 0.794 | 0.414 | 0.164 | 0.063 | 1.84 | 0.29 |
| cycle, 34 | 0.707 | 0.403 | 0.172 | 0.077 | 1.64 | 0.31 |

**First limit: one universal $\kappa$.** For each source
$(\ln f)'=\kappa/(1+s\kappa)$ exactly, so
$\int_0^3\kappa_p/(1+s\kappa_p)\,ds=\ln(T/\tau)$. A universal
$\kappa(s)$ with $H(V_s|Z)\le\kappa(s)\mathcal E(V_s)$ must dominate
every $\kappa_p$. The pointwise largest of the four computed curves
integrates over $[0.01,3]$ to $\ln2.18$. The curves are read from
the envelopes, so this figure has the accuracy of the search. The binary and the
six-symbol laws leave the optimum early and reach their codes by
$s\approx2$, while the cyclic laws keep posterior entropy until
$s\approx2.5$. So **the best this route can give on these four
examples is about $2.18$, against a largest ratio of $2.0135$.**
This is a numerical obstruction to the sharp constant by that route,
and it is no obstruction to an improved upper bound: any integrable
universal $\kappa$ would be new. Whether
$\sup_p H(V_{0+}|Z)/\tau(p)$ is finite is not known.

**Second limit: one value of $s$.** Section 5 gives
$C^*\le1+\tfrac3s(\Phi(s)-1)$ with $\Phi(s)=\sup_pf_p(s)/\tau(p)$.
The envelopes are upper estimates of the paths. If they are close
to the true paths, the table bounds $\Phi$ from below and the right
side is at least
$4.76$ at $s=0.1$, $4.01$ at $s=0.5$, $3.24$ at $s=1$ (all from the
binary law), $2.43$ at $s=2$ and $2.21$ at $s=2.5$ (from the
34-symbol cycle). A bound at one fixed $s\le2.5$ cannot prove more
than these.

**The race from a path latent.** Let $r$ be the best channel found
at $s$. Draw one exponential seed $E_i$ per label, give every cell
the label minimizing $E_i/r_i(z)$, and score the code. Mean over
400 seeds, in units of $\tau$:

| source | from the optimum | $s=0.1$ | $s=0.6$ | $s=1$ | $s=2$ | best code |
|---|---|---|---|---|---|---|
| binary | 1.845 | 1.842 | 1.836 | 1.818 | 1.818 | 1.8184 |
| six symbols | 2.054 | 2.034 | 1.992 | 1.976 | 1.964 | 1.9521 |
| cycle, 14 | 2.97 | 2.289 | 2.020 | 2.007 | 1.982 | 1.9685 |
| cycle, 34 | 3.13 | 2.336 | 2.107 | 2.056 | 2.032 | 2.0135 |

The first column depends on which optimal channel the iteration
found, because duplicate labels are raced separately. On the cyclic
sources the race from the optimum loses half of the value, and the
race from $V_1$ loses two percent. So on the extremal examples the
loss of the known upper bounds is in the starting latent and not in
the race. At $s=1$ the latent costs $1.27\,\tau$ on the 34-symbol
source and the race adds $0.79\,\tau$.

The race loss per nat of posterior entropy,
$(\mathbb E\,\mathcal E(G)-\mathcal E(V_s))/H(V_s|Z)$, is between
$0.7$ and $2.7$ in these runs and increases with $s$. No universal
constant below three can replace the three in
$T\le\mathcal E(V)+3H(V|Z)$, since
$T=\min_V[\mathcal E(V)+3H(V|Z)]$ exactly and $f$ still increases
at $s=2.5$ on the 34-symbol source. A useful statement about the
race from $V_s$ must therefore use more than the posterior entropy.

This is the status of the cut-cost question. The race from a path
latent is a dimension-free random partition whose average cut plus
merge is small on every example tried. No bound by a multiple of
$\tau$ was proved.

## 7. Few labels, a merge condition and a dead end

The first and third items are floating point. The second is a paper
proof. Run `uv run paths.py labels C14 C34 six TutteCoxeter`,
`uv run paths.py merge binary six C14` and
`uv run paths.py temper binary six C14 C34` in [lab](lab/README.md).
The third column of the first table and the experiment with
tempering came from reading the notes of the upper-bound session.
Its race bound for an arbitrary latent has the plain form
$M+4B+3j(3)\,d$ at exponent three, with
$M=I(X;Y|V)$, $B=I(V;Y|X)+I(V;X|Y)$, the collision deficit
$d=1-\mathbb E\sum_ir_i(Z)^2$ and $j(3)=3\ln\Gamma(2/3)-\gamma$.
That formula was not checked here.

**Few labels suffice at the extremal examples.** Best soft score
with at most $k$ labels, from 16 random starts of the fitted
iteration, so an upper estimate:

| source | $k$ | score$/\tau$ | $H(V|Z)$ | $d$ | $(M+4B+3j(3)d)/\tau$ | race mean$/\tau$ |
|---|---|---|---|---|---|---|
| cycle, 34 | 3 | 1.3277 | 0.249 | 0.155 | 2.84 | 2.08 |
| | 4 | 1.1087 | 0.335 | 0.208 | 3.11 | 2.13 |
| | 5 | 1.0263 | 0.441 | 0.272 | 3.46 | 2.35 |
| | 6 | 1.0043 | 0.573 | 0.350 | 3.76 | 2.57 |
| | 8 | 1.0000 | 0.845 | 0.499 | 4.15 | 2.85 |
| | witness, 34 | 1.0000 | 2.292 | 0.882 | 5.03 | 3.12 |
| cycle, 14 | 3 | 1.1354 | 0.321 | 0.199 | 3.05 | 2.09 |
| | 4 | 1.0230 | 0.454 | 0.279 | 3.49 | 2.33 |
| | 6 | 1.0001 | 0.801 | 0.475 | 4.09 | 2.73 |
| six symbols | 2 | 1.0000 | 0.194 | 0.113 | 3.53 | 2.04 |
| | 8 | 1.0000 | 1.266 | 0.647 | 5.97 | 2.08 |
| Tutte–Coxeter | 3 | 1.6261 | 0.451 | 0.251 | 2.73 | 2.14 |
| | 6 | 1.3662 | 0.574 | 0.296 | 3.10 | 2.09 |
| | 8 | 1.2300 | 0.622 | 0.316 | 3.23 | 2.03 |

The last source is the distance kernel on the Tutte–Coxeter graph
at the weights of [Screens](Screens.md), where the best code found
is $1.858\,\tau$. Four things follow, all numerical.

* On the 34-symbol source **eight labels reach $\tau$ to four
  digits and six labels are within half a percent**. The many
  overlapping labels of the certified witness are a property of that
  witness. The stochastic optimum is far from unique, and its
  posterior entropy ranges at least from $0.85$ to $2.29$ nats.
  This is the first evidence here on the label-reduction question of
  [Budget](Budget.md) at the extremal source: the worst known ratio
  is already visible with a handful of labels.
* Any bound that involves the posterior spread depends strongly on
  **which** optimum is used. The race formula falls from $5.03\,\tau$
  at the witness to $4.15\,\tau$ at the eight-label optimum, and on
  the six-symbol law it is $3.53\,\tau$ at the two-label optimum and
  $5.97\,\tau$ when the same optimum is written with duplicated
  labels.
* **Three labels with soft score $1.33\,\tau$ give a race mean of
  $2.08\,\tau$**, against $2.0135\,\tau$ for the best code. A coarse
  latent that is far from optimal rounds almost for free.
* **Obstruction: few labels do not suffice in general.** On the
  Tutte–Coxeter source eight labels still lose $23\%$ and the score
  falls slowly with $k$. An expanding source needs a number of labels
  comparable to its size. So there is no universal rate
  $\tau_k\le(1+\epsilon_k)\tau$. What the table does suggest is
  weaker: across all five sources and all $k$ the race
  mean from the best $k$-label latent stays between $2.0\,\tau$ and
  $2.9\,\tau$, and its least value over $k$ is at most
  $2.09\,\tau$. **This does not hold in general.** Any latent or code
  with $k$ labels satisfies
  $I(X;Y)\le I(V;Y)+I(X;Y|V)\le\ln k+\mathcal E(V)$. Take $m$ equally
  likely copies of one law on disjoint alphabets. The copy is a
  function of $X$ and of $Y$, so neither $\tau$ nor $T$ increases,
  while $I(X;Y)$ grows by $\ln m$. With $m=32$ copies of the sharp
  binary law and $k=8$ the score and the race mean are therefore at
  least $9.10\,\tau$ (numerical value of the bound
  $I(X;Y)-\ln k$). A bound on the number of labels can only hold
  inside one connected piece of the source.

**A merge condition on the path.** Let $V_s$ minimize
$\mathcal E(V)+sH(V|Z)$ and let $G=m(V_s)$ be any coarsening of its
labels. Since $\mathcal E(G)-\mathcal E(V)=2I(V;X|G)+2I(V;Y|G)-3I(V;Z|G)$
and $H(G|Z)=H(V|Z)-H(V|G,Z)$, optimality gives
$$
 s\,H(V_s|G,Z)\le 2I(V_s;X|G)+2I(V_s;Y|G)-3I(V_s;Z|G).      \tag{3}
$$
For two labels with components $q_i,q_j$, marginals $a,b$ and
$\lambda=\pi_i/(\pi_i+\pi_j)$, write $J$ for the Jensen–Shannon
divergence with weights $\lambda,1-\lambda$ and
$h(\lambda)$ for the binary entropy. Then (3) reads
$$
 (3-s)J(q_i,q_j)+s\,h(\lambda)\le2J(a_i,a_j)+2J(b_i,b_j),
 \qquad\text{hence}\qquad J(q_i,q_j)\ge\frac{s}{1+s}\,h(\lambda),
$$
because a marginal has at most the divergence of the joint law. So
**no two labels of a path latent are close**: at $s=1$ the confusion
entropy $h(\lambda)-J$ of every pair is at most half of
$h(\lambda)$. In the runs the least $J/h$ over pairs is $0.68$ to
$0.75$ at $s=0.1$ and $0.87$ to $0.94$ at $s=1$. Merging all labels
in (3) gives only $sH(V_s|Z)\le I(X;Y)-\mathcal E(V_s)$, which is no
bound by $\tau$. A fixed point of the path satisfies
$r_i(z)\propto[\pi_i^3a_i(x)^2b_i(y)^2]^{1/(3-s)}$, a self-consistent
tempering of the Gibbs posterior with exponent $3/(3-s)$.

**Lean.** [CutMerge.lean](CutMerge.lean) constructs the merged latent
(`coarsen`), proves the identity
$S(G)-S(V)=2I(V;X|G)+2I(V;Y|G)-3I(V;Z|G)$ for every latent and every
map of labels (`coarsen_score`), and proves (3) for every minimizer
of $S(V)+sH(V|Z)$ over all finite latents and every real $s$
(`merge_inequality`). The pair form with Jensen–Shannon divergences
is not formalized.

**The same test with a collision penalty.** The upper-bound session
proposed the penalty $s\,d(V)$ in place of $sH(V|Z)$, with weight $b$
on $B$. For a set $C$ of labels of mass $\pi_C$ and the latent $G$
that merges it, with the label informations $I_Z,I_X,I_Y$ taken
inside $C$,
$$
 \Phi(G)-\Phi(V)=\pi_C\big[(1+b)(I_X+I_Y)-(1+2b)I_Z\big]
   -s\,\mathbb E\Big[r_C(Z)^2-\sum_{i\in C}r_i(Z)^2\Big],
 \qquad\Phi=M+bB+s\,d .                                   \tag{4}
$$
This is an identity. The bracket is the merge cost of
[Merging](Merging.md) and the last term is twice the pair products
inside $C$. By [Merging (1)](Merging.md) the bracket is at most
$\pi_CI_Z[1-(1+b)(1-\rho)h^2]_+$ when every component in $C$ has
maximal correlation at most $\rho$ and $h$ is the least marginal
affinity of a pair in $C$. For a pair this combines with

**Lemma.** For all laws $P,Q$ and every weight $\lambda$,
$J_\lambda(P,Q)\le D$ with $D=1-\sum\sqrt{PQ}$. The constant one is
sharp.

*Proof.* Write $J_\lambda=\sum_zK_\lambda(P(z),Q(z))$ with
$K_\lambda(p,q)=\lambda p\ln\frac pm+(1-\lambda)q\ln\frac qm$ and
$m=\lambda p+(1-\lambda)q$. For fixed $p\ne q$ the function
$\lambda\mapsto K_\lambda$ is concave with derivative
$p\ln\frac pm-q\ln\frac qm-(p-q)$. It vanishes when $m$ is the
identric mean $I=e^{-1}(p^p/q^q)^{1/(p-q)}$, and the maximum is
$$
 \max_\lambda K_\lambda(p,q)=I-\frac{G^2}{L},
$$
with $G=\sqrt{pq}$ and $L=(p-q)/(\ln p-\ln q)$ the geometric and
logarithmic means. Alzer's inequality $L+I\le A+G$ for the arithmetic
mean $A$ (H. Alzer, Ungleichungen für Mittelwerte, Arch. Math. 47
(1986), 422–426) gives
$$
 I-\frac{G^2}L\le A-G-\frac{(L-G)^2}{L}\le A-G=\tfrac12(\sqrt p-\sqrt q)^2 .
$$
Summing over the cells gives $J_\lambda\le\sum(A-G)=D$. For
$\lambda=\frac12$ and $Q\to P$ the ratio tends to one. $\square$

The proof cites Alzer's inequality and does not reprove it.
[lab/means.py](lab/means.py) checks the closed form of the maximum
and the cited inequality in 40-digit arithmetic for $p/q$ from
$e^{-20}$ to $e^{20}$: the largest ratio $(I-G^2/L)/(A-G)$ on the grid
is $0.99997$. In 200,000 random pairs of laws the ratio $J_\lambda/D$
never exceeded one. An earlier version of this note had the constant
two, from the bound of relative entropy by $\chi^2$.

For $b=1$ and $\rho\le\frac12$, which holds for contacts at weight
one, a latent that minimizes $\Phi$ therefore satisfies
$$
 s\cdot2\,\mathbb E[r_ir_j]\le(\pi_i+\pi_j)\cdot2D_{ij}D^{\rm m}_{ij}
$$
for every pair, where $D^{\rm m}$ is the larger marginal deficit.
A pair that fills its cells with equal weights is merged once
$s>4D^2$. For a whole cluster the information $I_Z$ carries a
logarithm of the number of labels, as the example
$P_j=(1-\epsilon)U+\epsilon\delta_j$ shows, and a Huffman merge tree
with the lemma gives $I_Z\le D_C(H_2(\lambda)+1)$ for the largest
pair deficit $D_C$ and the entropy $H_2$ in bits of the weights in
$C$. Whether the components of a minimizer at $s>0$ have maximal
correlation at most one half is open, and so is the case of a cell
shared among many labels.

**Splitting one label at positive penalty.** Two finite moves survive
when $s>0$. Let $V$ minimize $\Phi=M+bB+s\,d$ or $M+bB+sH(V|Z)$ and
let $P_i$ be a component.

* *Hard split.* Splitting label $i$ by an event of cells changes
  neither $\sum_ir_i^2$ nor $H(V|Z)$. Hence for every function
  $J=j(Z)$,
  $(1+b)[I(J;X)+I(J;Y)]\le(1+2b)H(J)$ under $P_i$: inside every
  component the best deterministic code for $M+bB$ is the constant
  one. On the path latents of the binary, six-symbol, 14-cycle and
  34-cycle sources at $s=0,\,0.1,\,1,\,2$ the best code found inside
  each of the four heaviest components equals its $I(X;Y)$ to four
  digits (floating point).
* *Soft split.* Replace $r_i$ by $r_i(1\pm f)/2$ with $|f|\le1$ a
  function of the cell. Write $m=\mathbb E_if$,
  $f_X=\mathbb E_i[f|X]$, $f_Y=\mathbb E_i[f|Y]$ and
  $\varphi(u)=\frac12[(1+u)\ln(1+u)+(1-u)\ln(1-u)]$. The deficit $d$
  rises by exactly $\frac{\pi_i}2\mathbb E_i[r_i(1-f^2)]$, and
  optimality for the penalty $s\,d$ gives
  $$
   (1+b)\big[\mathbb E\varphi(f_X)+\mathbb E\varphi(f_Y)-2\varphi(m)\big]
   -(1+2b)\big[\mathbb E\varphi(f)-\varphi(m)\big]
   \le\frac s2\,\mathbb E_i\big[r_i(1-f^2)\big].
  $$

As a bound on the maximal correlation both are weak. The hard split
gives $1-h_2(\delta)\le b/(1+b)$ for a binary symmetric component
with flip probability $\delta$, so $\rho\le0.78$ at $b=1$, and the
sharp binary law attains it. The soft split gives a loss of order
$\sqrt s$ in $\rho$ with a constant that puts the merge threshold at
$26D^2$ or more. The upper-bound session applied both conditions
exactly to its sampled $2\times2$ pairs at $s>0$ and reports that
they exclude at most 5 of 450 to 970 pairs per table. So **a split of
a single component does not exclude the pairs that are expensive in
its model**, and the correlation bound at $s>0$ needs another idea.

One exact relation does couple the shape of a pair to its share of
the posterior. Stationarity for the penalty $s\,d$ reads, on every
cell where both labels are present,
$$
 \big(1+2b-2sL(z)\big)\ln\frac{P_i}{P_j}
   =(1+b)\ln\frac{P_{iX}P_{iY}}{P_{jX}P_{jY}}+2sL(z)\ln\frac{\pi_i}{\pi_j},
$$
where $L(z)$ is the logarithmic mean of $r_i(z)$ and $r_j(z)$, at
most half of the pair's share $r_i+r_j$. For equal weights the pair
is a pair of contacts with a cell-dependent exponent between
$(1+b)/(1+2b)$ and $(1+b)/(1+2b-s)$, and it is an ordinary pair of
contacts wherever its share is small. The gain from merging the pair
is $2s\,\mathbb E[r_ir_j]$, which is large exactly where the share is
large. The relation holds to $3\cdot10^{-5}$, the
tolerance of the optimizer, on three random $3\times3$ laws with two
live labels at $(b,s)=(1,0.3),(1,0.8),(1.5,0.2)$ (floating point).

**Tempering without merging fails.** Section 3 suggested tempering
the optimal posterior. Take $r_\beta\propto r^\beta$ from the
optimum, without refitting. On the 34-symbol witness the score, the
race formula and the race mean are

| $\beta$ | 1 | 1.5 | 2 | 4 | 8 |
|---|---|---|---|---|---|
| score$/\tau$ | 1.00 | 1.08 | 1.24 | 2.00 | 3.30 |
| $(M+4B+3j(3)d)/\tau$ | 5.03 | 5.88 | 6.72 | 9.68 | 13.9 |
| race mean$/\tau$ | 3.12 | 3.45 | 3.94 | 4.99 | 6.51 |

Every column gets worse. Tempering sharpens towards one block per
label, and the cycle needs about eleven witness labels in a block.
On the two-label optima of the binary and six-symbol laws the race
mean improves slightly and the race formula still gets worse. A
sharper latent has to merge labels, as the path does.
