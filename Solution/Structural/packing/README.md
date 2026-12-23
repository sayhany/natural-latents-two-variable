# A two-price obstruction above 2.01

For the rational source and rational latent below, an integer
branch-and-bound computation and outward log enclosures give
$$
 T\ge0.8682713473544451,\qquad \tau\le0.4319724674204367
 \quad\text{in nats},\qquad C^*>2.0100154820963647.
$$
The ratio itself was bounded directly, before rounding its two terms
for display. The bound on $T$ implies $\tau>0$ by [Zero.lean](../Zero.lean).
Conversion to the challenge's bits leaves the quotient unchanged.

**Verification status.** This is a computer-assisted proof. The
[general split rule](../Packing.lean) is proved in Lean. The 30 by 30
calculation is outside Lean. No stochastic optimality assertion is
needed.

## Origin of the example

The example was found by varying the distance probabilities of a
finite circle, its latent profile and linear prices. The starting
family and the symmetry reduction come from [Alexis Olson's PR
1](https://github.com/AlexisOlson/natural-latents/pull/1), which
reports a bound above 2.0012323023. The use of block prices follows
[Satya Benson](https://github.com/satchlj/stoch-to-det-lower).
See also [the earlier rational example](../blocks/README.md), which
uses Olson's mass windows. The distribution here has newly optimized
entries, an exact finite band of positive cells and two simultaneous
affine price tests. All inputs are in [grid.txt](grid.txt). The
verification uses no external solver, approximation to a Gaussian,
or numerical assertion about a previous example.

The search that led to the certificate alternated a smooth soft
model fit with a linear program in the prices at a fixed source and
a growing list of blocks. Blocks from aligned and offset intervals,
unions of rows and columns, and changes to individual cells were
useful. An earlier set of prices failed on a union of rows and
columns in family 663. Adding cuts and resolving the price program
removed that violation. The fit and the separation heuristics only
propose data. The proof uses every block of positive cells.

## 1. Data and stochastic score

Use $S=2^{52}$ and the cyclic distance $d$ on $\mathbb Z/30$.
The four lines give

* the size 30, band parameter 12, and the numerators $A,B$ of two
  positive numbers $a=A/S,b=B/S$,
* twelve positive integers $P_d$ per cell,
* twelve integer price numerators $G_d$ per cell,
* sixteen positive integers $\rho_d$.

Both the masses and the prices are zero at distances at least 12.
Set $P(x,y)=P_{d(x,y)}/S$, $\gamma(x,y)=G_{d(x,y)}/S$,
$Z=\sum P=1-16/S$, $p=P/Z$. The source has 690 positive cells.
The latent has labels $i\in\mathbb Z/30$ and channel
$$
 P(V=i\mid x,y)=\frac{(\rho_{d(x,i)}\rho_{d(y,i)})^2}
                    {\sum_j(\rho_{d(x,j)}\rho_{d(y,j)})^2}.
$$
Here the left side denotes conditional probability under the
normalized joint model. By translation symmetry $X,Y,V$ are each
uniform. The conditional law $q$ at label zero is symmetric and the
other conditional laws are translates. Thus
$$
 \tau(p)\le 2H(p)-2\ln30-3H(q)+4H(q_X).                      \tag{1}
$$
The arithmetic in [rational.py](rational.py) uses outward intervals
with scale $2^{192}$ from [intervals.py](../binary/intervals.py).

## 2. Deterministic score and the split

For a block $U$ of positive cells, let $m=P(U)$ and $r_i,c_j$ be
the row and column sums restricted to $U$. Use $h(v)=-v\ln v$,
$h(0)=0$. The statement checked for every block is
$$
 B_P(U)=2\sum h(r_i)+2\sum h(c_j)-h(m)\ge
 \gamma(U)+\max\{b(3m-1),\min(3bm,a(1-4m))\}.                \tag{2}
$$
Call the block large if $a(1-4m)\le3bm$. If a partition has at most
three large blocks, the fees in (2) sum to at least $3b(Z-1)$.
Indeed the large blocks pay at least $3bm-b$ and the rest $3bm$.
If there are at least four, they pay at least $a(1-4m)$ apiece
and the rest pay at least $-4am$, giving at least $4a(1-Z)$ in
total. These cases exhaust integer partitions. They leave a gap
for fractional counts strictly between three and four. This is
[the split lemma](../MassDual.md) with $j=3$.

Since $B_p(U)=B_P(U)/Z+3p(U)\ln Z$, entropy expansion gives
$$
 T(p)\ge\frac{\sum_{xy}\gamma(x,y)+3b(Z-1)}{Z}
               +3\ln Z-H(p)-2\ln30.                           \tag{3}
$$
The script evaluates (1), (3) and the ratio by integer arithmetic.
For example, in units with $P_d,G_d$ unscaled, the first term of
(3) is $(S\sum_{xy}G_{d(x,y)}-48B)/(S(S-16))$.

## 3. Cover of the search space

The empty block satisfies (2) immediately. Choose the least occupied
distance $d$ of a nonempty block. Transpose if necessary so that
the diagonal of offset $+d$ is occupied. On its cyclic binary
string choose a longest run of ones, rotating it to start at zero.
For a longest run of length one choose the one preceding a longest
gap instead. There are 57 cases per distance. These consist of a
full run, a run of length 2 through 29, or an isolated one followed
by a longest gap of length 1 through 27 or 29. A gap of 28 would
force two adjacent ones. Thus there are 684 families in total.
Other diagonals at smaller distances are empty.

The verifier propagates a forbidden run or gap only when all its
positions are fixed, or all but one are fixed and that last bit
is forced. A node is dropped as infeasible only for the former
case. Otherwise it is either certified arithmetically or split by
including and excluding one undecided positive cell. Both branches
must succeed. Cells of zero mass have zero price. They need never
be considered. The root indices, each family and the number of
leaves in the reported run can be checked by [collect.py](collect.py).

## 4. Local lower bounds with two tangents

In real units, a node has forced mass $m_0$ and price $g_0$.
Assign arbitrary bids $u_z,v_z$ to the row and column of each
free cell $z$. For each row compute the minimum over choices $F$
of free cells of
$$
 2h\left(r_i^{\rm forced}+\sum_{z\in F}P_z\right)-\sum_{z\in F}u_z ,
$$
and likewise for the columns. One need only test prefixes sorted
by decreasing bid per unit mass. For a fixed additional mass the
best fractional bid fills in that order. The expression after this
relaxation is concave between consecutive prefix masses. Checking
both endpoints of each segment therefore suffices. The order is
verified by integer cross-products.

Let $v$ be the sum of these 60 minima minus $g_0$. For a line
$\ell(m)=s m+e$ and any $\xi>0$, put $D=\ln\xi+1-s$. The tangent
$m\ln m\ge m(\ln\xi+1)-\xi$ shows that every completion satisfies
$$
 B_P(U)-\gamma(U)-\ell(m)
 \ge v+m_0D-\xi-e+\sum_{z\text{ free}}\min\{0,u_z+v_z-\gamma_z+P_zD\}.
 \tag{4}
$$
For (2) verify (4) twice, with possibly different tangencies.

* Use $(s,e)=(3b,-b)$.
* Use $-4a\le s\le3b$, $e\ge a(3b-s)/(3b+4a)$. This line dominates
  a convex combination of $3bm$ and $a(1-4m)$ and hence dominates
  their minimum.

The cuts use integer tangent locations in $[1,S]$ in grid units.
An alternating pooling calculation proposes the bids. Sorting
residual slopes and comparing to a continuous root proposes the
tangencies. Floating point cannot certify a node. A node closes
only by the integer checks in the function named **certified** or
by the logical propagation above.

## 5. Arithmetic

The log function, table and local entropy routines are the ones
analyzed in [the earlier verifier, Section 5](../blocks/README.md).
The error in $S\ln(m/S)$ at an integer $1\le m\le S$ is below
100 grid units. Each entropy value has error below 101. The line
minima in (4) therefore contribute at most $120\cdot101$.
The slope error contributes at most 100 more, since the forced
and free masses together are at most one and the minimum with
zero is 1-Lipschitz. The signed quotients in (4) cost fewer than
901 grid units. This sum is less than 15000, which is subtracted
at **each** test. The upward intercept rounding is checked by
an exact cross-product.

The magnitude ranges from the earlier verifier apply. Each price
is at most $S/8$, bids are bounded by $0.2S$ up to a unit, the
absolute slope is less than $S$ and the intercept magnitude is less
than $S/4$. Thus $|SD|<40S$ up to a unit. Even counting 900 cells,
the absolute sum bound for the forced prices, line minima, mass
terms, residuals and constants is below
$(112.5+120+360+40+472.5+2)S$ up to a few thousand units.
Signed 64-bit range is approximately $\pm2048S$. Cross-products
and scaled quotients use signed 128-bit intermediates with factors
of magnitude below $2^{63}$. The search requires assertions, and
the reproduction command also traps signed overflow.

## 6. Reproduction

Run inside this directory with Python 3 and a C++20 compiler
supporting signed 128-bit integers.

~~~sh
python3 -B rational.py
g++ -std=c++20 -O3 -Wall -Wextra -ftrapv verify.cpp -o /tmp/check-packing
ulimit -s 65536
/tmp/check-packing < grid.txt > /tmp/packing.log
python3 -B collect.py /tmp/packing.log
~~~

The executable accepts two optional integers giving a half-open
family range. Pass all log paths to the collector when sharding.
[receipt.txt](receipt.txt) records a successful run without the
last column of CPU times. This is a summary, and verification of
(2) requires running the C++ arithmetic. Floating point proposals
may give different valid trees.

The first GCC 14.2.0 run on Linux with the additional native
architecture flag covered 3,680,730 nodes, 1,840,707 arithmetic
leaves and zero infeasible leaves. Maximum depth was 195. The
least additional margin after the 15000-unit reserve was 7,483,707
grid units. The first run used the same integer test, with the
intercept range enforced by construction. The source here adds
an explicit intercept range check and removes an unused function.
The grid SHA-256 is
`d450fc74ccb6224c6f32ca4d5974780afe4ce370cfbbf673ea552753fe5a206f`.


A second full run of the committed source with GCC 14.2.0, the flags
above and `-march=native` gave exactly the same receipt, including all
node counts and margins. It ran in two ranges split at 656, with signed
overflow traps enabled. The source hash for `verify.cpp` was
`e5a4b618d596c170ccc5ab45a2c97b58a2794aee7f371318df7bbdf4532f2507`.
Recompilation gave the same binary SHA-256
`d7c8203660f4ee1bb10ce6f1f37c192dad76875f951a55095037cbccf3b24d0a`
on that machine.
