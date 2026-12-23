# A kernel-checked lower endpoint

[Six.lean](../Six.lean) proves the failure of the frozen statement at
$97602613/50000000=1.95205226$. The upper theorem in this checkout
implies that the example has positive stochastic optimum. This example
is smaller and weaker than the best reported computational lower bounds.

The search started with [Satya Benson's lower-bound work](https://github.com/satchlj/stoch-to-det-lower)
and used its idea of pricing every deterministic block by a sum over cells.
I optimized a symmetric five-by-five model with two reflected stochastic
components, split the central row and column, and reoptimized the six-by-six
model. The optimizer is unnecessary for verification. The resulting integer
law, soft witness, cell prices, general Lean verifier and tree of local
certificates are supplied here.

## Inputs and proof

In [make.py](make.py), $Q$ is a row-major array of nonnegative counts
summing to $N=2^{32}$. Let $Q'$ reverse its entries. The source has
counts $P=(Q+Q')/2$ and the soft witness uses $Q,Q'$ with equal priors.
$G$ is the array of integer prices. Write $\phi(t)=S t\ln t$, with
$S=10^{13}$ and $\phi(0)=0$. For each zero-one mask $A$ let $m$ be its
mass in counts, $r_i$ its row masses and $c_j$ its column masses.
[Price.lean](../Price.lean) verifies
$$
 \phi(m)-2\sum_i\phi(r_i)-2\sum_j\phi(c_j)
       +\sum_{ij\in A}G_{ij}\ge0.
$$
The tree splits on a single cell at each branch. At a nonempty leaf use
a tangent at the supplied integer $q>0$,
$\phi(m)\ge S m(1+\ln q)-Sq$. Split the linear terms, including $G$,
into a row share and a column share at each cell. Minimize each of the
twelve lines independently over all choices of its remaining free bits.
If the minima sum to at least $Sq$, the leaf passes. This is a lower
bound since the independent minimizations can disregard consistency
between rows and columns. An extra leaf handles the empty block.
[SixData.lean](../SixData.lean) has 129 nonempty leaves and covers all
$2^{36}$ masks.

[LogCounts.lean](../LogCounts.lean) supplies lower and upper integer
bounds for $\phi$ using the odd series of $\log((1+u)/(1-u))$ at
$0\le u\le 1/3$, with explicit allowance for tail and rounding.
[CountEntropy.lean](../CountEntropy.lean) sums the mask inequality over
the fibres of any deterministic function, in the entropy conventions of
the challenge. [Certificate.lean](../Certificate.lean) compares this with
the stochastic witness and uses the [two-way reduction](../Challenge.lean)
to negate the exact statement. In nats the integer bounds are
$$
 NS T \ \ge\ 18268780634648454250280,\qquad
 2 NS\tau\ \le\ 18717511746948169910580 .
$$

## Reproduction

Run `lake build Solution.Structural.Six` from the checkout.
The tree is evaluated with `decide +kernel` over Lean integers.
The Python script only proposes proof data. Regenerate it with
`python3 -B Solution/Structural/six/make.py`. The proposal uses
floating-point pooling of slopes along each line and alternates the
row and column projections. Different valid trees are possible across
platforms. No execution of the script or floating-point assumption is
required by Lean. `bash scripts/check.sh` also checks the exact endpoint
and replays all declarations in a fresh kernel.
