# Natural-latent constant

[The submission](../../answer.json) claims **$2.01582001 < C^\ast \le 5.447985627$**
and all seven frozen statements, including `above_two`. The `check`
workflow on the same revision gives the verdict.

Start with [Solution.lean](../../Solution.lean). Both arguments compare the
deterministic optimum $T$ and the stochastic optimum $\tau$ without dividing
by $\tau$. For the lower bound, one law and one stochastic latent suffice.
For the upper bound, [Descent](../Descent.lean) works for every connected
finite law. The entry point assembles components and compares with an
arbitrary measurable latent. [Frozen](../Frozen.lean) contains the other six
frozen proofs.

## Why one law suffices for both lower claims

The law has a $38\times 38$ matrix of counts. Write $D=2^{20}$ for
each row sum and $N=38D$ for the total. [Witness](Circle/Witness.lean)
bounds $\tau$ by averaging 38 rotations of one component. Rotating both
coordinates preserves the component score. The average is the joint
law, as verified on the two matrices in [Data](Circle/Data.lean).

For $T$ we must handle every partition of the 1,026 positive cells. For a
block $t$, write $m$ for the sum of its counts, $r_i,c_j$ for its row and
column sums, and $G(t)$ for the sum of the cell prices it contains.
Put $f(x)=x\log x$ with $f(0)=0$, $R=2^{16}$, $a=2108$ and $b=2696$.
[The count formula](CountEntropy.lean) separates the part of the score
that depends on the partition into a sum over blocks.
[Tangent](Circle/Tangent.lean) uses the following balance in price units
($B$ is the Lean expression `balance` divided by `scale`).

$$B(t)=R\Big(f(m)-2\sum_i f(r_i)-2\sum_j f(c_j)+3m\log D\Big)-G(t)-3bm.$$

The predicate `Paid` requires both inequalities below.

$$B \ge -bN, \qquad B \ge \min(0, aN-(4a+3b)m).$$

If at most three blocks have negative balance, the first inequality bounds
their sum below by $-3bN$. For a negative balance, the minimum in the
second inequality must be negative. If at least four balances are negative,
summing the affine term gives at least $4aN-(4a+3b)N=-3bN$ since their
total mass is at most $N$. Either way the $3bm$
terms cancel the loss, leaving the sum of all cell prices. The argument
uses [split_lower](Packing.lean) with one indicator per negative block.

[Step](Circle/Step.lean) considers a violating block of least mass. Both
thresholds decrease or stay constant as mass increases. Deleting a selected
positive cell $e$ must give $B(t-e) \ge B(t)$. The expression below
is therefore at most $B(t)$. It suffices to show that it meets both
thresholds.

$$B(t)+\sum_e k_e\big(B(t)-B(t-e)\big), \qquad k_e \ge 0.$$

* [Matching](Circle/Matching.lean) uses at most one marked cell in each row
  and column. [Mark](Circle/Mark.lean) controls each changed entropy term
  by a supporting line and an endpoint check. A chord in the deleted mass
  combines all the changes to the total.
* [Billing](Circle/Billing.lean) splits the prices between rows and columns.
  The same `validate` checks ordinary blocks, marked blocks and both tangent
  bounds. The two tangents usually share one column calculation.
* [Search](Circle/Search.lean) reduces by rotations, reflections and
  transposition. The 14 roots correspond to the smallest cyclic distance
  present in the block. A fork checks both choices for a cell, modulo the proved
  symmetries. [Word](Circle/Word.lean) and [Checks](Circle/Checks.lean)
  justify evaluating many integer inequalities in one large natural number.

[Final](Circle/Final.lean) compares the integers $H$ (`hardNum`) and
$S$ (`softNum`). In units $U=10^{13}N\log 2$ the verified estimates are

$$U\tau\le S,\qquad H\le RUT,\qquad 201582001\,RS<100000000\,H.$$

This proves $2.01582001\tau<T$ and rules out 2 by monotonicity.

## How the upper certificates fit together

Write $M(L)$ for mediation and $B(L)$ for redundancy. In nats, the
invariant [BoundAt](../Schedule.lean) is the following inequality for
every finite stochastic latent $L$.

$$T_{\mathrm{nat}}(p) \le C_b\big(M(L)+bB(L)\big).$$

It suffices to prove this at a minimizer for weight $b$. The race gives
a deterministic code and hence a linear bound at that minimizer. When a
coefficient is too large, `step` takes a convex combination with the
bound at the next higher weight. Comparing the two minima controls the
extra term. The lemma `consecutive` does this for two steps together.

[Descent](../Descent.lean) starts at $b=5/2$. Its last four calls to
`transport` give the following chain. At $b=1$ the objective is the
original stochastic score.

| Weight $b$ | $C_b$ |
| --- | ---: |
| [5/3](../Descent.lean) | 3.830002431 |
| [3/2](../Widths/W150.lean) | 4.095393579 |
| [4/3](../Widths/W133.lean) | 4.43072426 |
| [7/6](../Widths/W117.lean) | 4.865091743 |
| [1](../Widths/W100.lean) | 5.447985627 |

* At the eight higher weights, [Coverage](../Coverage.lean) joins rectangles
  in width and normalized fourth moment. Each file under [Verified](../Verified/)
  ends with the tiling proof `paid`. The 174 rectangles use one
  [Band.certify](../Checks.lean) lemma. [Squares](../Squares.lean) checks
  the quadratic forms by integer substitution with a proved coefficient bound.
* At the four lower weights, [SelfArrival](../SelfArrival.lean) uses later
  arrivals of the tested label. Suppose its first contribution is $r>0$,
  its total contribution is $x=r(1+z)$ and the competing labels contribute
  $y$, with $y,z\ge0$. Choose $0<\beta\le\min(1,r\exp(1-r))$. The lemma
  `odds_tail` gives

  $$\frac{x}{x+y}\ge e^{-y}\big(1-(1-\beta)e^{-\beta z}\big).$$

  The factor in parentheses starts at $\beta$ and grows with $z$.
  Independence lets `gain_self` average the exponential. `CreditShift.gain`
  then puts the stronger bound back into the form used for interpolation.
  [SoloRay](../SoloRay.lean) turns price inequalities into interval
  estimates. [PackedMatrix](../PackedMatrix.lean) proves that one triangle
  covers every pair. [WidthBatches](../WidthBatches.lean) splits the
  independent tests into small kernel reductions. The last reduction
  checks everything left over.

## Reproduction and cost

Run `scripts/check.sh --quick` locally. Only the workflow runs the full
fresh-kernel replay. The [earlier green combined run](https://github.com/sayhany/a1-natural-latent-constant/actions/runs/50546379216)
checked $2.00326454 < C^* \le 5.4865273$ in 11,114 seconds including 4,705
seconds of replay, with 98 MB of disk left.

* `python3 -B Solution/Structural/Circle/make.py` regenerates the lower
  tables using a C++20 compiler. [Decode](Circle/Decode.lean) reads the
  packed tree. Theorem `Circle.checked` turns a successful validation
  into a proof of `Safe` for that subtree.
* The [width search instructions](../Search/README.md) describe the numerical
  dependencies. Run [reproduce.py](../Search/reproduce.py) with `--all` to
  compare the 88 groups with the Lean source. Together they use 1,513
  input knots and 177 endpoint matrices. The exporter writes integers
  directly and Lean checks all the inequalities.
  The older [proof guide](../README.md) and its numerical tables describe
  the original 5.486599815 submission.

### Size of the checked proof

| From the imports of `Solution.lean` | [PR #2](https://github.com/sayhany/a1-natural-latent-constant/pull/2) at bb88df4 | This submission |
| --- | ---: | ---: |
| Lean modules including the entry point | 389 | 198 |
| Lean source including all tables | 82.53 MiB | 75.94 MiB |
| Lines outside the certificate modules | 36,625 | 41,497 |
| Endpoint matrices at the four lowest weights | 284 | 177 |
| Pair checks within those matrices | 291,028 | 139,442 |

These figures count only the solution's own modules, once each. The line
count excludes `Verified`, `Widths` and the generated files in `Circle`
(`Data`, `Grids`, `Boxes`, `Page*`, `Cover`). It includes comments and
blank lines. It is 13.3% higher with the larger obstruction and the frozen
proofs. The source byte count includes the excluded modules. Outside the
Lean build, the checkout also retains the research files from `structural/v2`.

For an endpoint with $n$ control points, count the equal and opposite signs
for each pair in the closed upper triangle, giving $n(n+1)$
calls to `Site.compare`. The 88 groups have 2,393 control points in total.
On the lower side, the 14 trees have 50,102 leaves and 5,451 symmetry cuts.
The generator exposes the large forks and sends 911 smaller trees directly
to `checked`. Grouping the checks only changes where kernel reductions end.

### Local checks

On Linux with an AMD EPYC 9V74 and the pinned Lean toolchain, the two
optional regenerations reproduced all 15 generated Lean files for the
lower bound and all 88 width groups byte for byte. The lower generator
used 1,277 seconds of user CPU time and the width search used 504 seconds.
The workflow needs neither generator.

Single-threaded kernel samples used `leanchecker --verbose` on one
module at a time with its imports already built. These measure the
cost of particular certificates. Only the workflow replays the entire
dependency tree in a fresh kernel.

| Module | User CPU seconds | Peak RSS (MiB) |
| --- | ---: | ---: |
| `Solution.Verified.W175` | 28.9 | 1,564 |
| `Solution.Widths.W117Part10` | 187.0 | 2,359 |
| `Solution.Widths.W117Part13` | 141.6 | 2,428 |
| `Solution.Structural.Circle.Page06` | 168.5 | 3,316 |
| `Solution.Structural.Circle.Page08` | 179.5 | 2,405 |

During a two-job build of the upper proof, the peak sum of anonymous
memory across width modules was 2,329 MiB, sampled once a second from
`smaps_rollup`. The peak occurred in `W133Near` and `W117Near`. The
[earlier diagnostics](https://github.com/sayhany/a1-natural-latent-constant/pull/4)
for two selected tables in PR #2 reached 9,320 MiB in a separate local
experiment. The runner logs did not establish why those jobs stopped.

## Earlier versions

Each section below describes its own revision, including any open tasks,
costs and reproduction commands. The links to source files are pinned to
that revision. Still earlier work is in the history of this file.

<details>
<summary>34 symbols and the first improvements to the pair estimates (46605cb)</summary>

## The 34-symbol certificate and the tighter pair estimates

The target interval is `2.01349366 < C* ≤ 5.470437072`. Check the workflow
on the exact revision for the verdict. On the combined branch,
[the earlier full check](https://github.com/sayhany/a1-natural-latent-constant/actions/runs/50546379216)
passed for `2.00326454 < C* ≤ 5.4865273` with all seven frozen statements.
It took 11,114 s, including 4,705 s for replay. With only 98 MB of disk left
on that runner, both the size of the certificates and the number of Lake
setup files matter. The measurements below are local.

### Using transposition inside the search

[make.py](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/Structural/Circle/make.py) contains the radial counts, prices and the
parameters of one component. Run `python3 -B Solution/Structural/Circle/make.py`
to regenerate the Lean tables with g++ and Python. The 34 rotations of the
component cover the prescribed counts exactly. There are 782 positive cells,
the row sum is `2^20` and the fee numerators are 2119 and 2749 at scale
`2^16`. [Final](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/Structural/Circle/Final.lean) uses the obstruction at
`100674683/50000000` both for the lower claim and for `above_two`.

[Search](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/Structural/Circle/Search.lean) keeps a bit recording when the current set of
blocks is closed under transposition and the canonical word is on the main
diagonal. The word is unchanged by transposition. By radial symmetry,
`Step` holds for a block if it holds for its transpose. At such a fork,
the positive child can handle a block containing either orientation of
the chosen cell. The negative child excludes both cells and stays symmetric.
The positive child keeps the bit only on the diagonal. The 9,502 paired
forks reduce 96,049 price leaves to 73,766 and depth 121 to 97, with 8,580
canonicality cuts. There are 2,368,907 ordinary line tests plus the tests of
the marked lines. The 1,772 subtrees fit in 13 modules totalling 114.2 MiB.
The C++ proposal phase took 691 s of user CPU. Rebuilding the 13 pages,
the cover, the final comparison and 11 dependencies took 1,921 s of
user CPU locally, with peak RSS of 3,315 MiB. The subsequent incremental
`scripts/check.sh --quick` passed in 105 s, including 65 s for the static
scan. These timings exclude fresh replay.

### Improving the upper estimates

* [MassChange](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/MassChange.lean) pays for decreases in the posterior
  using different quadratic lower bounds on the two sides of a mass
  change. A decrease from `r` to `q` uses denominator `(r+2q)/3`. An increase
  uses `(5r+3q)/8` after including two thirds of the spare exponential
  remainder. The test multiples of total variation are `21/10` and
  `217/100`. [DiscountShift](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/DiscountShift.lean) applies the resulting
  price to the residual cubic at both endpoints.
* [FeeMean](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/FeeMean.lean) uses a decay coefficient of `73/200` in the
  clock test. [RankCredit](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/RankCredit.lean) and
  [IntegerOffer](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/IntegerOffer.lean) retain the cubic estimate for
  the arrival integral, with directed rounding. Each ticket uses 92
  subintervals. [MergeTotal](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/MergeTotal.lean) allows unequal weights
  when comparing two labels with the next optimum. The common weight
  is checked with both signs by [RayAtlas](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/RayAtlas.lean).
  The last four descent bounds are 4.100504672, 4.441104802, 4.88089985
  and 5.470437072. The commands in [Search](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/Search/README.md) reproduce
  the 92 table groups. There are 185 endpoint matrices.
* [Squares](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/Squares.lean) checks a sum of squares by evaluating the
  signed polynomial at `x = B`, `y = B^5`, `q = B^11` with `B = 2^144`.
  The monomials occupy distinct powers and the coefficient bounds make
  the evaluation injective on the blocks being compared. The twelve
  coefficients of each piece are stored as 61-bit fields.
  [Checks](https://github.com/sayhany/a1-natural-latent-constant/blob/46605cb6779f7ef8f902672f3fbc58bd011b05d5/Solution/Checks.lean) shares the corner computations. Rechecking
  the weight `5/3` tables with `lean -j1` and prebuilt dependencies took
  32.35 s of user CPU, down from 134.44 s on the preceding implementation.

</details>

<details>
<summary>31 symbols and the first block deletion proof (a1504df)</summary>

## The 31-symbol certificate and the smaller width tables

This version targets `2.01093022 < C* ≤ 5.479337111`. Use the pull request's
`check` report for the verdict. The inputs and reproduction commands are the
ones in [make.py](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/make.py) and [Search](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Search/README.md).

### Deletion in the block inequality

There are 713 positive cells on 23 cyclic diagonals. Each row still sums to
`2^20`. The two fees are now `a = 2538` and `b = 2718`. Write `B(t)` for
[balance](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Tangent.lean), after subtracting the linear fee `3bm` from
the left side of the block inequality below and applying the log scale.
Both targets in `Paid` are nonincreasing in block mass.

* [Step](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Step.lean) proves the induction step. At an `erase` leaf
  the search marks a nonempty set of forced cells. Delete them to form a
  smaller block `u`. Check the two original targets for `(1+k)B(t)-kB(u)`
  with `k` equal to 1, 2 or 3. Since `u` already meets both targets by
  induction, the weighted average with `k` copies of `B(u)` proves the claim
  for `t`. The [reduction](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Reduction.lean) minimizes the binary
  diagonal word and proves the induction hypothesis for all smaller masses.
* [Matching](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Matching.lean) checks the selected cells have equal
  count and price and occupy distinct rows and columns. Removing count
  `a₀` replaces `x log x` by `(1+k)x log x - k(x-a₀) log(x-a₀)` in
  the affected sums. [Lift](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Lift.lean) treats the two sides of the
  inflection point `(1+k)a₀`. [Mark](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Mark.lean) and
  [Modified](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Modified.lean) check a replacement line for the marked
  rows and columns. [Quote](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Quote.lean) uses the total deleted mass
  for the opposite tangent inequality in the mass term.
* After fixing the leading diagonal the proposal tool favors undecided
  cells close to the active tangent price. This reduced the tree from
  31,177 leaves to 22,097, with 2,079 symmetry cuts, depth 95 and 857,022
  ordinary line tests, plus the marked lines. The 730 subtrees fit in
  nine pages. [Decode](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/Structural/Circle/Decode.lean) reads one natural number per
  leaf. It spreads a bit mask for a matching, then expands the allowances
  and the diagonal bids with a common shift chosen for that leaf. This
  brought the generated pages from 88 MiB to 32 MiB including the effect
  of the new branching rule. Neither the parser nor the rounding in the
  proposal tool needs to be trusted. Regenerating the data and the trees
  locally took 196 seconds of user CPU.

### Narrower upper bound

[DiscountShift](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/DiscountShift.lean) keeps the cubic term in the saving
from a change of posterior mass and bounds its maximum using a quadratic
at a rational contact. Near width zero, [NearPayment](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/NearPayment.lean)
uses `ρ ≤ 3/5` and the smaller support radius to improve the information
factor to `624/625` and the two payment factors to `39/40` and `21/100`.
The last four exact steps now give 4.103108261, 4.446178344, 4.888008026
and 5.479337111.

The 92 width groups use 185 endpoint matrices in place of 284. The search
fits both ends together and removes some small offers before exporting.
[QuickFees](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/QuickFees.lean) checks the clock charges with natural-number
comparisons and explicit Newton steps. [WidthBatches](https://github.com/sayhany/a1-natural-latent-constant/blob/a1504df3f8c54fdefc8d4d25202dc1addc2a5535/Solution/WidthBatches.lean)
splits the work across at most 46 rows and 36 pieces. Related short modules
share files to reduce the runner's disk usage from Lake setup data.

</details>

<details>
<summary>The first combined green run (f19e372)</summary>

## Combining the two bounds

The 25-symbol law now targets failure at `100163227 / 50000000 = 2.00326454`.
The upper target is `54865273 / 10000000 = 5.4865273`. See the pull request's
`check` report for the status of the combined tree. The two parent proofs passed
full CI separately. The run for [#3](https://github.com/sayhany/a1-natural-latent-constant/pull/3)
took 2,230 seconds including 952 seconds of replay. The run for
[#4](https://github.com/sayhany/a1-natural-latent-constant/pull/4) took 11,003 seconds
including 4,795 seconds of replay. These timings include different dependencies.

* The lower proof uses the same inequality and the same reproduction commands
  as the 801/400 version below. A joint refit of the radial law, soft component
  and cut constraints gives new integer data in [make.py](https://github.com/sayhany/a1-natural-latent-constant/blob/f19e37223617cd02a8df3d961434d298d97cdfed/Solution/Structural/Circle/make.py).
  The fees are now `a = 1747` and `b = 2705`. The new tree has 12,947 price
  leaves, 1,228 symmetry cuts, depth 108 and 1,112,632 packed line tests.
  Nine modules check 902 subtrees, with asynchronous elaboration disabled to
  limit peak memory. A single local build of Page05 with one Lean thread
  used 48.6 seconds of user CPU and 2,145 MiB peak RSS.
* [Schedule.consecutive](https://github.com/sayhany/a1-natural-latent-constant/blob/f19e37223617cd02a8df3d961434d298d97cdfed/Solution/Schedule.lean) compares three optimizers.
  The first optimizer is optimal even against the second at the first
  weight. Spending a small multiple of this inequality allows the middle
  redundancy coefficient to exceed its old cap. [Descent](https://github.com/sayhany/a1-natural-latent-constant/blob/f19e37223617cd02a8df3d961434d298d97cdfed/Solution/Descent.lean)
  uses this for the steps starting at 11/5 and 9/5 and adjusts the later
  combination weights. The polynomial data are unchanged.
* The upper proof checks positive powers directly in [Radix](https://github.com/sayhany/a1-natural-latent-constant/blob/f19e37223617cd02a8df3d961434d298d97cdfed/Solution/Radix.lean)
  and tries narrower digits before the full coefficient bound. The 92
  groups in [Widths](https://github.com/sayhany/a1-natural-latent-constant/tree/f19e37223617cd02a8df3d961434d298d97cdfed/Solution/Widths) retain their namespaces but share module
  headers to reduce per-file build data on the runner. For each weight the
  modules ending in 01, 04, 07, 10, 13, 17 and 22 contain respectively
  groups 00–01, 02–04, 05–07, 08–10, 11–13, 14–17 and 18–22.
  [reproduce.py](https://github.com/sayhany/a1-natural-latent-constant/blob/f19e37223617cd02a8df3d961434d298d97cdfed/Solution/Search/reproduce.py) extracts one group at a time.

The following sections document the earlier versions and their measurements.

</details>

<details>
<summary>25 symbols and the first obstruction above 2 (10fc69b)</summary>

## The 25-symbol certificate for 801/400

The lower bound in `answer.json` is now 2.0025. Start at [Circle/Final.lean](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Final.lean).
It derives failure at 2 from failure at 801/400 by `challenge_iff` and nonnegativity of
`tau`. The upper bound and all six earlier frozen statements are unchanged. Only the
`check` workflow on the pull request establishes the result for this submission.

### Reading the proof

* [Data](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Data.lean) fixes a symmetric cyclic matrix on 25 symbols with 475 positive
  cells. Each row has `D = 2^20` counts, and `N = 25 D`. [Witness](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Witness.lean)
  gives an integer component whose 25 simultaneous row and column rotations average to
  that matrix. [Certificate](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Certificate.lean) uses this latent to bound `tau`.
* For any block of mass `m` in counts, write `r` and `c` for its row and column sums.
  Put `F(t) = t log(t/D)` with `F(0) = 0`. [Tangent](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Tangent.lean) proves that
  the following check suffices, with `R = 65536`, `a = 1570`, `b = 2637`, and the sum of
  cell prices `g` taken over the block.

  ~~~text
  R (F(m) - 2 ∑ F(r) - 2 ∑ F(c)) - ∑ g ≥ max(b(3m-N), min(3bm, a(N-4m)))
  ~~~

  The extra term on the right has nonnegative sum over the fibres of any deterministic
  code. [Hard](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Hard.lean) uses `split_lower` from [Packing](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Packing.lean) at 3
  and the integer count of fibres with negative balance. It then applies `det_counts`
  to bound `T`. The last comparison in `Witness` is the strict integer inequality
  `801 * R * softNum < 400 * hardNum`.
* [Reduction](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Reduction.lean) picks a cell of least occupied cyclic distance
  and puts it at `(0,d)` by transposition and rotation. Distances 10 through 12 have
  zero price and mass. A counterexample can maximize the binary word along diagonal
  `d`. [Search](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Search.lean) certifies cuts by comparing bounds on that word
  under rotations and reversal. Every other internal node splits on both values of a cell.
* [Checks](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Checks.lean) is the executable leaf test. Two tangents handle the
  total mass and the two fee constraints. A split of the price into row and column
  bids reduces each side to 25 independent inequalities. [Mesh](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Mesh.lean)
  proves lower chords for the concave cost on each interval. For a line with slope
  `s`, the sum of positive parts of `bid - s * count` bounds the gain of **every**
  subset on that row or column. [Lines](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Lines.lean) converts these tests to
  the needed lower bounds. Extra bids on forced cells are refunded exactly.
* [Word](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Word.lean) and [Fold](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/Fold.lean) justify the packed arithmetic.
  Cell `(i,j)` occupies digit `26 ((i-j) mod 25) + j` in base `B = 2^48`. Reduction
  modulo `B^25 - 1` adds the rows in parallel, and modulo `B^26 - 1` adds the columns.
  Range proofs rule out carries. The chord tables are checked once. Each leaf needs
  logs only for its mass tangents.

### Reproduction and measured costs

The generating inputs are integers in [Circle/make.py](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/make.py). They came from
a numerical fit to interval codes, followed by a linear price optimization with block
cuts. To construct the component, apportion `25 P_d` counts along each diagonal in
proportion to `(ρ_i ρ_{i+d})²` by largest remainders. [generate.cpp](https://github.com/sayhany/a1-natural-latent-constant/blob/10fc69b67daecc5e6a2664256920530cca6a5783/Solution/Structural/Circle/generate.cpp)
uses floating-point projections to suggest bids, tangent points, and splits. All
certificate data are included as Lean terms. Neither generator runs during verification.

~~~sh
python3 -B Solution/Structural/Circle/make.py  # optional regeneration with g++ and Python 3
scripts/check.sh --quick
~~~

There are 13,032 price leaves, 1,253 symmetry cuts and 1,106,521 packed line tests.
The largest depth is 143. `Boxes` records splitting paths. The 22 `Page` modules check
887 subtrees with `decide +kernel`, and `Cover` combines them with `Safe.pair`. Splitting at
declaration boundaries bounds memory during replay. The local build of `Page00` took
35 seconds for 440 price leaves and 28 symmetry cuts. A separate one-thread
`leanchecker Solution.Structural.Circle.Page00` replay with imports already proved
used 25.6 seconds of user CPU and 1.80 GiB peak RSS. This measures one page only.
CI replays all dependencies too.

---

The rest of this file records the starting point on `structural/v2` before the 25-symbol
proof. The bounds, open items and measurements below refer to that earlier tree.

</details>

<details>
<summary>Original structural work and the initial task (6ca741d)</summary>

## The target

`cLow ≥ 2` in `answer.json`, and the key `above_two` under `"frozen"`, both passing the checker.
The best kernel-checked value is 1.95455 (branch `solution/affinity-bound`); this branch has
1.95205226. Every kernel-checked `cLow` above 1.95455 is a partial result.

## What exists in Lean (this branch)

| Piece | File | What it gives |
|---|---|---|
| Certificate theorem | `Certificate.lean` | From integer counts, a **two-component** stochastic witness and a valid linear cell price: `¬ StatementAt (num/den)` |
| Price verifier | `Price.lean` | A tree that splits on single cells; each leaf uses one tangent and independent row and column minima. `valid_of_tree` covers every mask |
| Entropy in counts | `CountEntropy.lean`, `LogCounts.lean` | Integer bounds for `t log t` from a 15-term series; the block inequality summed over the fibres of any code |
| Mass-fee split | `Packing.lean` | The rule used by the 30- and 34-symbol proofs (`massFee_split`, `split_hard`). Proved, not yet wired into a certificate |
| Six-symbol example | `Six.lean`, `SixData.lean` | 129 leaves cover all 2³⁶ masks; `decide +kernel`; about three minutes to build |
| Reformulations | `Challenge.lean`, `Frozen.lean` | `StatementAt c` in terms of finite optima; the six frozen statements |

## What exists outside Lean

| Example | Certified ratio | Search | Where |
|---|---|---|---|
| 30-symbol cyclic law | above 2.0100154 | 684 families; two complete replays | `packing/` |
| 34-symbol cyclic law | above 2.0129943 | 845 families, 116,973,917 nodes, about 26 CPU hours, one complete run | `packing34/` |

Best floating-point quotient of a cyclic law by size (`Screens.md`): 10 symbols 1.927,
14 symbols 1.968, 20 symbols 1.989, 30 symbols 2.011, 34 symbols 2.0135. So a certified bound
above 2 needs roughly 26 symbols or more, and the price bound loses about 0.0005 to 0.001.

An independent check on 19 December 2026 (floating point, separate code): the 34-symbol witness
score reproduces to 15 digits; the lower bound recomputed from the prices and fees matches
0.8695459066888; about 80 descents over codes and 2,213 over blocks found no violation; the best
code found scores 0.86983.

## What the kernel costs

- The six-symbol tree runs at roughly one second per leaf as written. Most of that is the series
  for `t log t`, evaluated again at every use.
- The full check replays every declaration in a fresh kernel on one thread, so each kernel
  computation is paid at least twice in CI. The `check` workflow stops at 350 minutes.
- The upper-bound branch already spends about two and a half hours in that replay. Keep this
  work on its own branch; do not merge the upper-bound certificates into it.

## What is missing between six symbols and thirty

1. A certificate theorem for a witness with many labels (the cyclic witness has one label per
   rotation), in place of the two-component one.
2. The mass-fee prices of `Packing.lean` inside the Lean verifier.
3. Symmetry reduction (rotation, reflection, transposition) with a soundness proof.
4. A verifier fast enough for the kernel: tables computed once, packed integers, and either a
   compact certificate or a search that the kernel runs. The stored tree of the six-symbol proof
   does not scale to millions of nodes.

## Open leads from the earlier sessions (not part of this target)

Coarse latents and rounding from a path latent (`CutMerge.md`, Sections 6 and 7), the continuous
circle (`Circle.md`), the composition obstruction at 2.37285 (`compose/README.md`), and the
remaining calculations listed in the previous version of this file.

## Setup

~~~sh
git fetch origin structural/v2 && git switch -c lower-bound origin/structural/v2
scripts/check.sh --quick        # fetches prebuilt Mathlib on a fresh machine, then about 10 s
python3 -B Solution/Structural/packing34/check.py   # the 34-symbol receipt, standard library only
~~~

## Prompt for a persistent run

~~~text
/goal Prove in Lean that the natural-latent constant is above 2: `cLow` at least 2 in
answer.json and the key `above_two` under "frozen", verified by this repository's checker.

Context: branch structural/v2 of sayhany/a1-natural-latent-constant. GOAL.md is the task.
Solution/Structural/NEXT_AGENT.md lists what exists and what the kernel costs. The best
kernel-checked lower bound is 1.95455. Cyclic laws of 30 and 34 symbols exceed 2 by
computer-assisted proofs outside Lean.

Outcome: a pull request into harness/v2 with a green `check` workflow whose report says
"lower bound at or above 2: yes". Until then every kernel-checked cLow above 1.95455 is a
partial result: open or update the pull request for it.

Constraints: edit only answer.json, Solution.lean and Solution/. Only the three standard
axioms; no native_decide. The whole tree must pass the `check` workflow inside its
350-minute limit, and its fresh-kernel replay repeats every kernel computation on one
thread, so measure kernel time early. A computer-assisted bound, a larger example outside
Lean and a weaker statement are not the result. Add no new notes: extend NEXT_AGENT.md.

Verification: scripts/check.sh --quick while working. The `check` workflow on the pull
request is the verdict.

Updates: one short message when a new cLow passes CI or the approach changes. If 2 is out
of reach in the kernel, deliver the largest cLow that passes and say exactly what blocks
the rest, with measurements.
~~~

</details>
