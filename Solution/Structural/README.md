# Structural theory of Lorell's optimal constant

[Current proofs and measurements](NEXT_AGENT.md) ·
[Frozen statements](../../Challenge/Structure.lean) ·
[Challenge definition](../../Challenge/A1.lean.in) ·
[Lean submission](../../Solution.lean) ·
[Declared bounds](../../answer.json)

**The exact universal constant remains open.** The principal
structural result is that the denominator is exactly the
asymptotic deterministic cost per copy. The separation in a single
copy is real even after optimizing over every deterministic map.
In fact the conjecture that the universal constant is two is false.

## Bounds on the original branches

As of 19 December 2026. Only the first two blocks count as results (see `GOAL.md`).

**Kernel-checked, with the statement audited by the checker**

| Result | Where |
|---|---|
| $1.95205226<C^*\le6.4318$ on `structural/v2` | [Upper theorem](https://github.com/sayhany/a1-natural-latent-constant/blob/c43cc2a3e720b468a6b10c3e02df83ee50b4ca02/Solution.lean), [lower theorem](Six.lean) |
| $1.95455<C^*\le5.486599815$ on `solution/affinity-bound` | [Original submission](https://github.com/sayhany/a1-natural-latent-constant/blob/bb88df441ff7ba7310d375a046b9ec67953570b1/Solution.lean) |
| Six frozen statements: `tau_additive`, `regularization`, `deterministic_form`, `additive_log`, `no_loss`, `zero_together` | [Statements](../../Challenge/Structure.lean), [proofs](../Frozen.lean) |

**Kernel-checked, statement not audited** (read the statement before relying on it):
the other theorems of the Lean files in this folder, for example
[CutMerge.lean](CutMerge.lean), [Cardinality.lean](Cardinality.lean), [Stars.lean](Stars.lean),
[Boundary.lean](Boundary.lean) and [RedrawStability.lean](RedrawStability.lean).

**Computer-assisted, outside Lean**

| Scope | Result | Where to check |
|---|---|---|
| Universal lower bound | $C^*>2.0129943377379210$ | [34-symbol split](packing34/README.md), one complete run |
| Universal lower bound | $C^*>2.0100154820963647$ | [30-symbol split](packing/README.md), two complete replays |
| Both observations binary | $1.8183762015524457718490741800938021$ within $10^{-34}$ | [Exact characterization and interval proof](binary/README.md) |
| One binary observation, arbitrary other alphabet | Between $1.8187821830137466874415$ and $1.8187821830137466874417$ | [Global comparison](binary_rows/comparison.md), [limiting optimizer](binary_rows/README.md) |
| An optimal binary latent with equal priors | $T/E<2.0099971$ for positive error | [Skew case](balanced/Skew.md), [stronger symmetric result](balanced/README.md) |
| Universal upper bound | $C^*<5.9221045396$, superseded by the Lean bound above | [tilted race](tilt/README.md) |

**Paper proofs and floating-point studies:** everything else in the notes below. Each note
says which it is. Decimal endpoints for strict inequalities are rounded outward. All quotients
are unchanged between the challenge's bits and the nats used below.

## 1. What the two infima optimize

Let $Z=(X,Y)$ and use exactly
$$
 S(V)=I(X;Y|V)+I(V;Y|X)+I(V;X|Y),\qquad
 \tau(p)=\min_V S(V),\quad T(p)=\min_{g} S(g(Z)).
$$
Lorell's reduction produces a finite decomposition from a general
joint-law latent. [Challenge.lean](Challenge.lean) constructs the
converse in the frozen definitions. Let
$$
 \Psi=2H(X,Y)-H(X)-H(Y),\qquad
 F=3H(X,Y)-2H(X)-2H(Y).
$$
For a mixture $p=\sum_i\pi_i q_i$, let $V$ select component $i$.
Expanding the three conditional mutual informations gives
$S(V)=\Psi(p)-\sum_i\pi_iF(q_i)$. Therefore
$$
 \boxed{\tau(p)=\Psi(p)-\operatorname{cav}F(p),\qquad
 T(p)=\Psi(p)-\max_{\text{disjoint }q_i}\sum_i\pi_i F(q_i).}
$$
The second maximum uses the same mixture constraint. Disjointness
of the positive supports is equivalent to a deterministic label.
Components are supported on the support of $p$. Convex hull
compactness and elimination of affine dependences give attainment
with at most the number of positive cells. [Cardinality.lean](Cardinality.lean)
also gives an optimum with at most $\binom{n+2}{3}$ labels for
$n$ the size of either observation alphabet. The proof uses the
[cubic representation](Cubic.md).

In the norm dual of Lorell, an optimal mixture consists of contacts
of one nonnegative kernel $w$ satisfying
$$
 \|w\|_{\ell^{3/2}\to\ell^3}\le1,\qquad
 q_i(x,y)=w(x,y)q_{iX}(x)^{2/3}q_{iY}(y)^{2/3}.
$$
The support of every contact is full on a connected source.
[Geometry](weighted/Geometry.md) proves the weighted version.
[Equality.lean](Equality.lean) proves exact optimality and
[Hypercontractive.lean](Hypercontractive.lean) gives a criterion
in terms of the original law. On each connected support component,
normalize its law $q$. Then
$$
 T(p)=\tau(p)
 \quad\Longleftrightarrow\quad
 \mathbb E_q f(X)g(Y)\le\|f\|_{3/2,q_X}\|g\|_{3/2,q_Y}
$$
for every component and every nonnegative $f,g$. Indeed disjoint
contacts in a connected component permit only one active label,
and the displayed norm condition is exactly self-contact. The
support components themselves give an optimal deterministic map
in this case. [Zero.lean](Zero.lean) proves the sharper zero
criterion. Both scores vanish exactly when every component law
is a product. Such sources require no ratio convention.

Three useful conclusions follow.

* A connected strict gap means genuinely overlapping optimal
  components. [Stars.lean](Stars.lean) and [Trees](Trees.md)
  characterize optimality by component hypercontractivity and
  conditional independence given three repeated neighbors.
  The coefficients in $F$ agree with the entropy per vertex pair
  of a degree-three bipartite tree in the Bethe formula.
* A full-support five-symbol example has a circle of optimal
  components. [Contacts](Contacts.md) determines the optimal
  face by four trigonometric moments and classifies its minimal
  representations. Searching isolated stationary points can fail.
* Any finite connected maximizer of a universal ratio greater than
  one must have full support after deletion of unused letters.
  [Interpolation](Interpolation.md) further gives pointwise
  equations with a mixture of active deterministic codes.
  [RowGame](RowGame.md) gives additional local curvature tests.

## 2. The denominator is an operational limit

Let $p^n$ denote independent copies, pairing the two strings. The
two products in [Tensor.lean](Tensor.lean) give
$\tau(p^n)=n\tau(p)$ and $T(p^n)\le nT(p)$. The logarithmic
rounding bound in [LogBudget.lean](LogBudget.lean) gives, in nats,
$$
       T(p)\le\tau(p)+3+3\ln(1+\tau(p)/2).
$$
Consequently [Regularization.lean](Regularization.lean) proves
$$
       \boxed{\tau(p)=\lim_{n\to\infty} T(p^n)/n
                         =\inf_{n\ge1}T(p^n)/n.}
$$
Thus [the original challenge](Challenge.lean) at $c\ge0$ is
equivalent to $nT(p)\le cT(p^n)$ for all finite $p$ and positive
integers $n$. This entirely deterministic formulation is useful
because it isolates the cost of describing a single observation.

There is a quantitative refinement. [Stability](Stability.md)
constructs a random variable from independent redraws of each
coordinate given its true past. A tensor entropy defect of $\delta$
bounds its information by $5\delta$ and remaining conditional
dependence by $10\delta$. See [RedrawStability.lean](RedrawStability.lean)
for the formal finite construction and inequalities, and Section 6
of the note for the precise interface. The paper proof combines
this with anti-concentration to show that **every fixed** source
with $T>\tau$ satisfies
$$
 \tfrac1{20}\ln n-O_p(\ln\ln(n+3))
 \le T(p^n)-n\tau(p)\le\tfrac32\ln n+O_p(1).
$$
For full support the sharp excess is $\tfrac32\ln n+O_p(1)$ by
[IndependentCopies](IndependentCopies.md). On tree supports the
upper coefficient improves to one by [SparseRate](SparseRate.md).
These asymptotics are paper results.

[Rate](Rate.md) gives a stronger version for a fixed rate $R$.
The deterministic limits with either at most $\exp(nR)$ labels
or entropy at most $nR$ equal
$D(R)=\min_{I(V;Z)\le R}S(V)$. On full support with strict gap
and $R>0$, both costs equal
$nD(R)+(3-D'(R))\ln(n)/2+O_{p,R}(1)$.
This identifies the weighted optimizations used for the general
upper bound with the supporting lines of an operational rate curve.

## 3. Duality, rounding and the global upper bound

[Interpolation](Interpolation.md) replaces a positive sum of
rank-one powers by a maximum. It identifies $1/C^*$ with the
largest exponent of a pointwise geometric interpolation inclusion.
[Operators](Operators.md) gives a second exact equivalence using
positive $\ell^{4/3}$ contractions and an $\ell^2$ norm test.
It also gives a constructive method. Compose both fitted matrices
with a common positive contraction $L$, and assign a cell to a
largest entry of $Lr_z^{3/4}$ for its posterior $r_z$. A dimension-free
bound on the cost of this choice would give a new universal theorem.
[Endpoints](Endpoints.md) and [Bottleneck](Bottleneck.md) describe
the related information bottleneck and the limitations of replacing
a stochastic code by a deterministic code in a Markov chain.

The best upper certificate here uses another approach.

1. Vary $t$ in $f(t)=\min_V(M+tB)$, where $M=I(X;Y|V)$ and
   $B=I(V;Y|X)+I(V;X|Y)$. At an optimum run a shared exponential
   race over the labels. Each cell uses its own posterior and the
   same random clocks. Fix a seed of at most average cost.
2. Preserve both conditional entropy corrections, and bound the
   cost of disagreements with common-contact geometry and the
   information remaining after two independent posterior draws.
   [Coupled.lean](https://github.com/sayhany/a1-natural-latent-constant/blob/c43cc2a3e720b468a6b10c3e02df83ee50b4ca02/Solution/Structural/Coupled.lean) sharpens a paired moment inequality
   in the formal proof at $6.4318$.
3. In the computer-assisted version [tilt the sampling probabilities](tilt/Rounding.md)
   while keeping the original predictors. A log-moment inequality
   pays for the tilt. A bound $T\le A M+D B$ is useful at each
   weight even if that weight alone gives a poor universal bound.
   For $m=tA-D\ge0$ and $f(t+h)\ge yT$, one has
   $f(t)\ge(h+my)T/(hA+m)$ by testing the same latent at $t+h$.
   The [full verifier](tilt/README.md) uses 32 weights and 192
   auxiliary inequalities. Two complete runs gave matching counts.

For one-sided simulation [Functional](Functional.md) gives the
exact entropy tradeoff at fixed mutual information. [FirstClock](FirstClock.md)
gives the tradeoff also at prescribed prior. [ClockDeficit](ClockDeficit.md)
shows a uniform obstruction to equality for common-contact ensembles
of bounded score and nonvanishing posterior disagreement. The size
of that saving is still unknown. [ClockPairs](ClockPairs.md),
[Rank](Rank.md) and [AllClocks](AllClocks.md) give further tests.
The sharp one-sided lemma by itself does not determine $C^*$.

## 4. What the extremal examples tell us

The strongest completed finite obstructions use cyclic distance
laws, rational soft witnesses, and additive prices on individual
cells. A block pays a price plus an additional fee depending on
its mass. [MassDual](MassDual.md) and [Packing.lean](Packing.lean)
exploit an integer split between partitions with at most three
large blocks and those with at least four. This recovers a gap
that can be lost by fractional block counting. The integer search
covers arbitrary positive-cell subsets, including sets using both
coordinates. [The 30-symbol proof](packing/README.md) has two
complete replays. The [34-symbol proof](packing34/README.md)
raises the lower bound with a complete run over 845 families.

The sharp [two-by-two result](binary/README.md) is attained at an
asymmetric law. With [one binary observation](binary_rows/README.md)
the limiting extremizer instead has two atoms and a short continuous
interval. Finite inputs do not attain that supremum. The
[finite-row deficit](binary_rows/asymptotic.md) has order $n^{-2}$.
These results concern the observation alphabet. The different
problem of a **binary latent** at arbitrary prior remains open.
Balanced optimal bits are excluded from the universal worst case
by [Skew](balanced/Skew.md).

For translation-invariant sources, [Young](Young.md) relates the
stochastic problem to sharp convolution inequalities.
[Intervals](Intervals.md) and [Calibration](Calibration.md)
determine the sharp Gaussian score among ordered bands, with
ratio about $2.00220266572$. This is an upper bound for unrestricted
Gaussian determinization. The [binary isoperimetric test](GaussianCut.md)
gives an unrestricted lower ratio above $1.91224947065$ for that
limit. Hence a Gaussian extremizer for the stochastic comparison
need not solve the universal ratio problem.

[Screens](Screens.md) is a floating-point search for a high-ratio
family away from the circle. Distance kernels on the cubic
distance-regular graphs through 30 vertices stay below $1.86$, where
the cycles of the same sizes reach $1.93$ to $2.01$. Ascents over all
laws up to $14\times14$ found only the two-component family of the
six-symbol example, which appears to saturate below $1.97$, and the
cyclic family. This is numerical evidence against a high-ratio
family with expansion, not a theorem.

[Circle](Circle.md) solves the stationarity equations for
translation-invariant laws on the continuous circle. The best one has
quotient $2.0248814288$ against arc codes, with three and four arcs
tied. Small ripples raise the quotient by up to $6\cdot10^{-5}$, so
this law is not the extremizer. This is floating point. The note also
proves that a solution of the equations is a global maximum when
$\tau$ is replaced by the upper bound from its own soft generator.

## 5. Reductions and remaining barriers

[Budget](Budget.md) shows that the worst ratio $A_k$ with at most
$k$ stochastic witness labels is a computable real. These values
increase to $C^*$. For fixed $k$ a vanishing denominator can do
no better asymptotically than $A_{k-1}$. [Compact](Compact.md)
handles the variant requiring global optimality of the witness.
[Core](Core.md) gives uniform information bounds after selecting
a submixture. [LocalSize](LocalSize.md) bounds local packing and
posterior lists. [Groups](Groups.md) and the formal
[gluing inequality](Boundary.lean) reduce one remaining obstacle
to expansion of small sets in the posterior transition graph.
There is no proved effective rate at which $A_k$ approaches $C^*$.

[Coalescence](Coalescence.md) and [Merging](Merging.md) quantify
the cost of combining nearby labels. [Amplification](Amplification.md)
disproves the conjecture that the same quadratic increase of the
hypercontractive exponent precludes every new split. A pair of
rare chains makes a linear increase necessary, even for a binary
deterministic test. The corresponding gain is exponentially small.
The distinction matters when trying to localize a large example.

[CutMerge](CutMerge.md) regroups the exact excess of a code into a
cost of cutting the optimal components and a cost of merging them.
A floating-point study of the 34-symbol example finds $86\%$ of
$T-\tau$ in the cut term.

[Composition of the optimal contacts](compose/README.md) is now
understood. For a fixed assignment of cells the composed bound of
[Operators](Operators.md) is a concave program with a first-order
certificate. On an explicit rational binary law every positive
contraction gives at least $I(X;Y)\ge2.37285\,\tau$, while
$T\approx1.62\,\tau$. This is computer-assisted with integer
intervals. So no proof that composes the optimal contacts with one
common contraction can give a universal constant below $2.37285$.

[CutMerge, Section 6](CutMerge.md) records the entropy path on four
examples. Rounding
from a path latent works well numerically: the exponential race from
$V_1$ averages within two percent of the best code on the cyclic
examples, where the race from the optimum loses half. Two reductions
of the sharp constant to the path are limited by the same examples.
A single universal $\kappa(s)$ gives about $2.18$ at best, and a
bound at one fixed $s\le2.5$ gives $2.21$ at best. These limits are
numerical.

Section 7 of the same note has the most useful numerical finding of
that study. On the 34-symbol source eight labels reach $\tau$ to four
digits and six are within half a percent, so the optimum is far from
unique and the heavy overlap of the certified witness is not forced.
Three labels with soft score $1.33\,\tau$ already round to
$2.08\,\tau$ on average. An expanding source is different: eight
labels lose $23\%$ on the Tutte–Coxeter kernel. Path latents satisfy an exact pairwise
separation, $J(q_i,q_j)\ge\frac{s}{1+s}h(\lambda)$. Tempering the
optimal posterior without merging labels makes every bound worse.

The current target and the costs measured so far are in
[NEXT_AGENT.md](NEXT_AGENT.md); the open calculations of the earlier sessions are in that
file's history. No general sharp rounding
procedure or matching universal lower construction is known here.

## 6. Attribution and external checks

The starting points are [Lorell's original formalization](https://github.com/DLorell/stoch_to_det),
including the finite reduction and kernel duality,
[Benson's construction](https://github.com/satchlj/stoch-to-det-lower)
and [PR 5](https://github.com/DLorell/stoch_to_det/pull/5),
[Gillen's PR 6](https://github.com/DLorell/stoch_to_det/pull/6)
and [Olson's work](https://github.com/AlexisOlson/natural-latents).
The initial theorem had constant 1771. The public research consulted
included Gillen's 9.4, Olson's upper bounds below seven, and the
repository's more recent $6.5$ proof. The present formal upper
bound builds on that proof. The new work on this branch is described
in the linked notes and their individual attribution sections.

The previously reported lower number $1.960073002187$ appears
in Benson's work, which uses native computation. The frozen
axiom rules are stricter. The six-symbol formal obstruction here
uses kernel computation. A later public
[Olson proposal](https://github.com/AlexisOlson/natural-latents/pull/1)
at commit `50fe5482a10ad371b2187e38599886f5ae3a574b` reports a cyclic
lower bound above $2.0012323023$. The source and scalar calculation
were checked, and this branch independently implements block
verification and develops new examples. The universal lower bounds
in this report depend on the included data and checks. They do not
require treating either external lower-bound computation as a lemma.
