# Screens for a high-ratio family away from the circle

**Everything in this note is floating point and proves nothing.** It
answers the expansion test left open in
[CutMerge, Section 4](CutMerge.md) and adds two searches over laws
that are not cyclic. No bound on $C^*$ changes. Logs are natural.

**Summary.** Through 30 vertices no distance kernel on a cubic
distance-regular graph comes near the cycle with the same number of
vertices. Three larger cubic graphs, run with a weaker search, stay
below $1.89$. Unrestricted ascents over all laws up to
$14\times14$ found nothing above the cyclic family either. This is
numerical evidence against a high-ratio family with expansion. It is
not a theorem about any graph.

## 1. What is computed and how far to trust it

For a law $p$ the scripts print
$$
 \text{quotient}=\frac{\text{least score of a code found}}{\text{score of the fitted soft latent}} .
$$

* **Denominator.** The fitted alternating iteration is followed by
  the dual norm test of [Stability](Stability.md): the latent is
  optimal if and only if its common kernel $w$ has
  $\|w\|_{3/2\to3}\le1$. The norm is estimated by a power iteration
  from several starts, and a violating direction is added as a new
  label. In every reported row the estimated norm is one to
  $10^{-8}$ or better. The power iteration can miss a maximum, so
  this is evidence that the denominator is $\tau$ and no proof.
* **Numerator.** Simulated annealing over partitions with single-cell
  moves, a hard fitted iteration, greedy descent, and structured
  starts (the two coordinate codes and the annealed soft optimum).
  A pool of the best codes is carried from law to law. The result is
  only an upper bound for $T$.

So a printed quotient is an **upper** estimate of $T/\tau$ at that
law. Two controls support the numerator. On the two certified cyclic
sources the same search lands within $3.7\cdot10^{-4}$ and
$2.2\cdot10^{-4}$ of the certified lower bounds for $T$:

| source | hard score found | certified floor for $T$ | quotient | certified ratio |
|---|---|---|---|---|
| [30 symbols](packing/README.md) | 0.8686410 | 0.8682713 | 2.01087 | $>2.01001$ |
| [34 symbols](packing34/README.md) | 0.8697674 | 0.8695459 | 2.01351 | $>2.01299$ |

The code for 34 symbols improves the score $0.8701723$ of the last
session. Two earlier artifacts show the failure mode. A search
limited to six blocks reported $4.06$ on the Heawood graph and a
wrong annealing temperature reported $1.96$ on the Tutte–Coxeter
graph. Both disappeared once codes with many blocks and the correct
scale were used. The values $1.843$ for Petersen and $1.773$,
$1.760$ for $C_{10}$, $C_{14}$ in the old table of CutMerge were
artifacts of the same kind, in both directions.

## 2. Cubic distance-regular graphs against cycles

The source is $p(x,y)\propto w_{d(x,y)}$ with $w_0=1$. The search
samples a few hundred weight vectors (Gaussian, geometric, random
decreasing, with a cut-off), refines the best five by a pattern
search on the pooled quotient, and re-evaluates with a heavier
search. The graphs are all cubic distance-regular graphs other than
$K_4$, $K_{3,3}$ and the cube. Their intersection arrays are checked
by `screen.py list`.

| graph | vertices | girth | diameter | best quotient | cycle of the same size |
|---|---|---|---|---|---|
| Petersen | 10 | 5 | 2 | 1.809 | 1.927 |
| Heawood | 14 | 6 | 3 | 1.793 | 1.968 |
| Pappus | 18 | 6 | 4 | 1.811 | |
| Desargues | 20 | 6 | 5 | 1.834 | 1.989 |
| dodecahedron | 20 | 5 | 5 | 1.804 | 1.989 |
| Coxeter | 28 | 7 | 4 | 1.853 | |
| Tutte–Coxeter | 30 | 8 | 4 | 1.858 | 2.011 |

The cycle column uses the same solver. At 30 vertices it is the
quotient at the certified source. The cycles were optimized over
their own weights at 10, 14 and 20 vertices.

For three larger graphs the hard search is much less reliable and
only a few weight vectors were tried.

| graph | vertices | girth | quotient | remark |
|---|---|---|---|---|
| Foster | 90 | 10 | 1.864 | eight pattern rounds from the best of five starts; 1.906 before the final heavier hard search |
| Biggs–Smith | 102 | 9 | 1.88 | one pattern round, starts 1.77 to 1.79 |
| Tutte 12-cage | 126 | 12 | 1.71 to 1.76 | starting weights only |

These are upper estimates at the weights tried, and the weights were
not optimized to convergence. A cycle with 34 symbols is certified
above $2.0129$.

**Reading.** The best codes on the cubic graphs have many blocks.
For example the Foster optimum found has 21 or 22 blocks on 90
vertices. The cycle optimum has three or four arcs at every size.
On a graph with expansion a block of the code that is a ball has a
boundary comparable to its volume, the cut term of
[CutMerge (1)](CutMerge.md) is paid on a constant fraction of the
mass, and the stochastic latent pays a comparable price for the same
reason. On the cycle the boundary of an arc is two points whatever
its length. The numbers are consistent with this picture. They do
not exclude a family that is neither cyclic nor a distance kernel.

## 3. Variants on the circle at 14 symbols

Three families, each refined from four starting widths:

| family | free weights | best quotient |
|---|---|---|
| symmetric circulant $w_{d(x,y)}$ | 7 | 1.9685 |
| any circulant $w_{y-x}$ | 13 | no gain found over the symmetric optimum |
| symmetric about a half step, $w_{\min(j,13-j)}$, $j=y-x$ | 6 | 1.9687 |

The symmetric optimum has width $\sigma/n\approx0.078$ when the log
weights are fitted by a parabola, and three arcs. The same holds at
20, 30 and 34 symbols. This suggests a limit on the continuous circle
somewhat above $2.0135$. It was not estimated.

## 4. Ascent over all laws of a given size

[lab/ascend.py](lab/ascend.py) moves the log masses of an arbitrary
$n\times m$ law by sequential linear programs with a trust region.
A step is accepted only if a fresh soft and hard search confirm an
increase of the quotient.

| start | size | final quotient | remark |
|---|---|---|---|
| [six-symbol law](six/README.md), small noise | $6\times6$ | 1.95461 | two runs agree; [data](lab/data/local_6x6.json) |
| split a row and a column of the best law, repeat | $7\times7$ to $12\times12$ | 1.9563, 1.9576, 1.9594, 1.9601, 1.9606, 1.9609 | [data at 12](lab/data/grown_12x12.json) |
| random noisy bands | $7\times7$ to $10\times10$ | 1.79 to 1.93 | nine runs |
| cyclic optimum at 14, noise 0.02 and 0.15 | $14\times14$ | 1.96862, 1.96727 | start 1.96846; [data](lab/data/local_14x14.json) |
| cyclic start | $10\times10$ | 1.9269 | cyclic optimum 1.9266 |

Observations.

* The $6\times6$ value agrees with the Lean lower bound $1.95455$
  reported on the upper-bound branch's `answer.json`, which this
  session did not check.
* The laws grown from six symbols keep **two** stochastic components
  with weights near one half, and their best code found ties with
  the constant code. They are the family of the six-symbol example.
  The increments shrink, and the sequence appears to stay below
  $1.97$.
* The cyclic optimum at 14 symbols is a local maximum among all
  $14\times14$ laws up to $1.5\cdot10^{-4}$ in the quotient.
* No start reached the cyclic values from a law that is not cyclic.

So two local families are visible: two-component laws, which are best
at small sizes and saturate below $1.97$, and cyclic laws, which pass
them at 14 symbols and pass two at 30.

## 5. Reproducing

All scripts carry their dependencies and run with `uv`.

~~~sh
cd Solution/Structural/lab
uv run screen.py list
uv run screen.py certified
uv run screen.py graph TutteCoxeter 200 0 5
uv run screen.py graph C14 200 0 5
uv run screen.py big Foster 8
uv run screen.py circle half 14
uv run ascend.py run 6 6 5 400 six 0.02
uv run ascend.py grow data/local_6x6.json 12 5 15
uv run ascend.py run 14 14 1 400 C14 0.02
~~~

Annealing uses fixed seeds, but pooled searches depend on the order
of evaluation, so the last digits can differ between runs. Set
`OMP_NUM_THREADS=1` when running several at once. A graph run takes
from one minute at 10 vertices to about an hour at 30 on one core.
The Foster run takes more than an hour.
