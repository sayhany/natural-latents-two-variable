# A finite rational obstruction above 2

**Computer-assisted result outside Lean.** In nats an explicit $30\times30$
law and rational stochastic latent give
$$
 T\ge 0.8640533896239206,\qquad
 \tau\le 0.4315248166884456,\qquad
 C^*>2.00232606841648 .
$$
The quotient is unchanged in bits. The proof needs no claim about the
optimality of the stochastic witness.

This starts from [Alexis Olson's PR 1](https://github.com/AlexisOlson/natural-latents/pull/1),
in particular the [proof, price and grid at 50fe5482](https://github.com/AlexisOlson/natural-latents/tree/50fe5482a10ad371b2187e38599886f5ae3a574b/lower-bound).
Olson's bound there is $>2.0012323023$. The block pricing method builds on
[Satya Benson's work](https://github.com/satchlj/stoch-to-det-lower).
[grid.txt](grid.txt) is a conversion of Olson's data into one integer table,
using [input.py](input.py). Natural Latents, copyright 2026 Alexis Olson,
[Apache-2.0](../../Olson/LICENSE), [NOTICE](../../Olson/NOTICE).
The symmetry families and the idea of using mass-dependent prices
are also from Olson. The truncation and normalization of the law,
integer witness, new verification program and search tree are from
the present investigation. The programs here require no external
data, solvers, historical search paths, price enclosures or Gaussian
identities.

## 1. Exact inputs

Write $S=2^{52}$ and $d(x,y)$ for cyclic distance on $\mathbb Z/30$.
The second line of the grid contains 30 symmetric integers $P_j$.
The third contains 16 signed integers $G_d$. Write
$P(x,y)=P_{y-x}/S$ and $G(x,y)=G_{d(x,y)}/S$. The rest gives 481
consecutive mass windows $(a/960,b/960]$ with fees $f/S\le0$.
Write $\phi$ for that step function, with $\phi(0)=0$.
The grid is a subprobability, of mass $1-46/S$.

Retain exactly the cells of distance at most 11. Write $E$ for this
set, $Z=P(E)$ and $p=1_E P/Z$. Both marginals of $p$ are uniform.
For the integer list $\rho$ in [rational.py](rational.py) set
$$
 \Pr[V=i\mid x,y]=
 \frac{[\rho_{d(x,i)}\rho_{d(y,i)}]^2}
      {\sum_j [\rho_{d(x,j)}\rho_{d(y,j)}]^2}.
$$
By translation invariance $V$ is uniform and its conditional laws are
translates of the law $q$ at $i=0$. By transposition $q_X=q_Y$.
The exact decomposition gives
$$
 \tau(p)\le 2H(p)-2\ln30-3H(q)+4H(q_X).
 \tag{1}
$$

## 2. From block prices to deterministic codes

For $h(t)=-t\ln t$, $h(0)=0$, and a block $A$, denote its row masses,
column masses and mass under $P$ by $r_i,c_j,m$. Put
$$
 B_P(A)=2\sum_i h(r_i)+2\sum_j h(c_j)-h(m).
$$
The computational assertion proved by [verify.cpp](verify.cpp) is
$$
 B_P(A)\ \ge\ \sum_{z\in A}G(z)+\phi(m)
 \quad\text{for every block }A.                              \tag{2}
$$
In particular (2) holds for all subsets of $E$. The point of restriction
is that some of the almost massless far cells have sizable negative prices.
Removing them increases the sum of retained prices at a small entropy cost.

For $A\subseteq E$ one has
$B_p(A)=B_P(A)/Z+3p(A)\ln Z$. The score of any partition of $E$ is
$\sum_A B_p(A)-H(p)-2\ln30$, by expanding the conditional entropies.
For each nonempty block in window $(a/960,b/960]$ its mass exceeds
$a/960$. Thus the total of these integer left endpoints is at most
$J=\lceil960Z\rceil-1$. The first window has zero fee. Define
$$
 L_0=0,\qquad L_j=\min\big(\{0\}\cup
           \{ f+L_{j-a}:(a,b,f)\text{ a window},\ 0<a\le j\}\big).
$$
Induction gives a lower bound $L_J/S$ for the total fee. Hence
$$
 T(p)\ge\frac{\sum_{z\in E}G(z)+L_J/S}{Z}+3\ln Z-H(p)-2\ln30.
 \tag{3}
$$
The interval script evaluates (1) and (3) by 192-bit outward
integer arithmetic using [intervals.py](../binary/intervals.py).
It also bounds the quotient directly. The $\tau$ denominator is
positive since $T>0$ and the verified upper theorem gives $T\le6.5\tau$.

## 3. Cover of masks

The empty mask is immediate. A nonempty mask has a least occupied
distance $d\in\{0,\ldots,15\}$. Transposition allows the diagonal of
offset $+d$ to be occupied. In its cyclic binary string choose a
longest run of ones and translate it to start at zero. For a run of
length 1 choose the one preceding a longest zero gap. Such a gap can
have length 1 through 27 or 29. A gap of 28 would leave two adjacent
ones. Thus there are $1+28+28=57$ families per distance, or 912
in all. For a full run all 30 entries are forced on.

The verifier propagates upper bounds on run and gap by looking for
forbidden monochromatic strings. It rejects a node as empty only if
a forbidden string is forced. If one bit remains unknown in an otherwise
forced forbidden string, its opposite value is forced. At each unresolved
node the program branches on both values of one free positive cell,
increasing the number fixed. All zero-mass cells have negative prices,
so omitting a free one only tightens the required inequality. Forced
ones, even of zero mass, are accounted for. A branch is successful only
if both children succeed. No assumption that all masks in a family are
canonical is used.

## 4. A local certificate

Work in real units here. The node has forced mass $m_0$ and forced
price $g_0$. Propose arbitrary row and column bids $u_z,v_z$ on
free positive cells. For each row minimize
$$
 2h(r_i^{\rm forced}+\sum_{z\in U}P_z)-\sum_{z\in U}u_z
$$
over its free choices $U$, and likewise for columns with $v$.
The minimum is at a prefix in decreasing order of bid divided by
mass. Indeed for a fixed added mass the greatest fractional bid
uses fractional knapsack in that order. Between consecutive prefix
masses the resulting expression is concave, so the endpoints suffice.
All endpoints are discrete masks.

Let $b_0$ be the sum of these 60 minima minus $g_0$. The remaining
linear cost per free cell is $u_z+v_z-G_z$. For total mass $m$ add
the minimum fractional cost at additional mass $m-m_0$, filling
cells by increasing residual cost per unit mass. This gives a piecewise
linear function $b(m)$ starting at $b_0$. Every completion satisfies
$$
 B_P(A)-\sum_A G-\phi(m)\ \ge\ b(m)+m\ln m-\phi(m).
$$
On each intersection of a segment and a mass window, use any tangent
$m(\ln t+1)-t$ with $t>0$ in place of $m\ln m$ and minimize the
resulting affine function at an endpoint. Empty free sets are treated
as a single point. The verifier widens windows by integer rounding
and an extra $240/S$ at each side, so every exact interval is covered.

The search proposes bids by pooling adjacent slopes along rows and
columns alternately. It proposes tangents using a floating-point
exponential. All bids and tangent locations are converted to integers,
with checked ranges. Correct ordering of the two fractional knapsacks
uses exact integer cross-products. The arithmetic tests do not require
optimality or an accuracy estimate for the proposed bids or tangents.

## 5. Error and range accounting in the local check

All masses, prices, fees and returned costs are in units of $1/S$.
The logarithm routine approximates $S\ln(m/S)$ on integers $1\le m\le S$
with error less than 100. Here are sufficient bounds.

* Set $D=2^{60}$ and $T=4096$. For $T\le i\le2T$ the series for
  $\ln(i/T)$ uses $z=(i-T)/(i+T)\le1/3$. Floor $Dz$ and its rescaled
  square, with errors less than 1 and 2 in $D$ units. Recursive odd
  powers have error less than 2 since $2/9+2/3+1<2$.
  The 22 terms through power 43 cost less than 66 units of error
  before doubling, and the tail before doubling is bounded by
  $9D/(8\cdot45\cdot3^{45})<1$. Dividing the sum by 128 and flooring
  gives error less than $1+67/128$ in $S$ units.
* After shifting $m$ by $s\le52$ binary places to $[S,2S)$, subtract
  $s$ times the table logarithm of 2. This and the table entry at
  the lower grid point incur at most $53(1+67/128)$ units together.
  The remaining relative increment $u$ lies in $[0,1/T)$.
  The truncation of $\ln(1+u)$ through degree three costs at most
  $S/(4T^4)=4$ units. Flooring $Su$, its square, cube and the two
  divisions in this polynomial costs less than 6 more units. Indeed
  the rescaled square and cube each have error less than 2.
* Each entropy value therefore has error at most 101. The 60 line
  minima contribute at most $120\cdot101$ units. For a segment the
  approximated tangent slope incurs at most 100 units and two signed
  integer quotients cost less than 2. The endpoint is chosen for the
  approximated affine function, so no exact derivative sign is needed.
  These errors fit within the reserved 15000 units. An additional
  39000 units left in the program are unnecessary for this rational
  law. They were included to permit comparison with Olson's original
  grid transfer estimate.
* Ordinary signed 64-bit arithmetic has range approximately $\pm2048S$.
  For the supplied data the grid totals are at most $S$ and every
  fee is in $[-S,0]$. Each price magnitude is at most $S/8$ and each
  bid magnitude at most $0.2S$ up to a unit. In a line at most 30 bids
  occur. Across all lines the sums of their magnitudes are at most
  $360S$ up to rounding, the entropy terms at most $120S$, the
  forced prices at most $112.5S$, and all residual costs together at
  most $472.5S$ up to rounding. These bounds also cover the running
  segment costs with ample room. Logarithms have magnitude below
  $37S$. Products for comparisons, fixed-point rescalings and the
  table use signed 128-bit integers with both factors below $2^{63}$
  in magnitude. The build uses signed overflow traps and assertions.

## 6. Reproduction

Run in this directory with Python 3 and a C++20 compiler supporting
signed 128-bit integers. Allow several CPU hours for the complete search.

~~~sh
python3 -B rational.py
g++ -std=c++20 -O3 -Wall -Wextra -ftrapv verify.cpp -o /tmp/check-blocks
ulimit -s 65536
/tmp/check-blocks < grid.txt > /tmp/blocks.log
python3 -B collect.py /tmp/blocks.log
~~~

The executable also accepts two integers for a half-open range of
families. Pass all log paths to [collect.py](collect.py) when using
shards. It checks all family identities, tree counts, test counts and
positive margins. It does not replay the arithmetic. [receipt.txt](receipt.txt)
records the run with the CPU-seconds column removed. A run can produce
different valid trees because of proposal arithmetic.

The initial run used GCC 14.2.0 on Linux with the additional
`-march=native` flag. An initial depth cap of 120 was reached
on family 888. That family and all subsequent families were checked
with the full cell count as the cap. No failed subtree was accepted.
The completed coverage had 7,188,012 nodes, 3,594,462 arithmetic leaves,
no infeasible leaves, maximum depth 201 and minimum additional margin
2,146,597 grid units beyond the reserves above.

To compare with the original data, running
`python3 -B input.py path/to/lower-bound/data` on the pinned PR
reproduces the grid on standard output and checks the exact scalar
for Olson's law conditionally on the supplied input bounds. The grid
SHA-256 is
`d209cf80bf84ed492c3a5cc4f9cc618820d623ad4012e94c8f9545b539f57516`.
The independent rational proof above needs only that integer grid.

A second full run used the command above without the native architecture
flag and the final sources, on ranges $[0,884)$ and $[884,912)$.
It passed all 912 families. Every tree count, test count and depth
agreed with the first run. Some integer margins differed slightly
as expected from the floating-point proposals, with minimum additional
margin 2,146,599. The executable was rebuilt byte for byte after the
run. Its SHA-256 was
`d8cf573d1318316875588f50ed9709dba869f51aabac60ae9f02da130201abdd`
and the verifier source SHA-256 was
`f9bd791883a141d2f9e05435aafc3fa70e196c1d4c439a76ca6f27f57ff48d1b`.
