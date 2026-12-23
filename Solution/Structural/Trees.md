# Optimal mixtures as phases on a 3-regular tree

The entropy functional in the problem is the Bethe entropy per pair
of vertices of a 3-regular bipartite graph with a common edge law.
Indeed the edge contribution is $3H(X,Y)$ and the two vertex
corrections are $-2H(X)-2H(Y)$. The degree also explains why
[three neighbors](Cubic.md) work for conditional independence.

This note gives a converse and an operational interpretation. The
finite optimality criterion is [proved in Lean](Stars.lean). The
remaining results are paper proofs. We use only finite probability
calculations on the trees. The general background is the theory of
broadcasting on trees and entropy contraction. For example see
[Evans, Kenyon, Peres and Schulman](https://doi.org/10.1214/aoap/1019487349)
on broadcasting, and [Mossel and Peres](https://arxiv.org/abs/math/0107033)
on information flow.

## 1. A local converse, with no fitted kernel in the test

Let the finite source $p$ have connected support $S$ and let
$p=\sum_i\pi_i q_i$ with positive weights. Ignore unused letters.
For each component separately, generate a star by taking its center
from the true marginal and sampling its three neighbors independently
given the center. The law $q_i$ on a single edge is always written
in $X,Y$ order. There are two choices of the center side.

**Theorem.** The latent is optimal for the original stochastic
problem if and only if both tests below hold.

1. Every $q_i$ satisfies
   $\mathbb E_{q_i}fg\le\|f\|_{3/2,q_{iX}}\|g\|_{3/2,q_{iY}}$
   for all nonnegative functions of the respective endpoints.
2. In the mixture of stars with weights $\pi_i$, given **three
   identical neighbors**, the center is independent of the label.
   Require this for each repeated letter of positive probability
   and for both choices of the center.

One may equivalently use all triples of neighbors. For example, for
a center on the $X$ side the repeated-letter test is just that for
each $y$, the matrix in $i,x$
$$
             q_i(x,y)^3/q_{iX}(x)^2                         \tag{1}
$$
has rank at most one, taking $0/0=0$. These are conditional
independence minors, since multiplying rows by the positive prior
weights has no effect on the rank condition. This is the version
in `Stars.optimal_iff`. The criterion removes all comparisons with
other candidate mixtures. The first test is a norm test on each
component, and the second uses rational identities alone for
rational inputs.

**Proof.** Necessity follows from [Lorell's common kernel
theorem](IndependentCopies.md) and [the star identity](Triple.lean).
For sufficiency, the positive entries of each matrix (1) fill a
rectangle by the vanishing minors. Thus if a component uses $y$
it has positive mass at every edge of $S$ incident to $y$.
Likewise for $x$. Connectivity gives $\operatorname{supp}q_i=S$
for every $i$. This part uses only the second test.

By the [self-contact criterion](Hypercontractive.lean) each component
has a feasible kernel
$$
 w_i(x,y)=q_i(x,y)\big/[q_{iX}(x)q_{iY}(y)]^{2/3}\quad((x,y)\in S)
$$
extended by zero off $S$. Its $\ell^{3/2}\to\ell^3$ norm is exactly
one by testing the two marginal powers. The entries of (1) on $S$
are $w_i(x,y)^3 q_{iY}(y)^2$. Thus $w_i/w_j$ is constant on each
column, and the reverse test gives the same on each row.
Connectivity shows the kernels are proportional, and the common
norm fixes the proportion to one. All components are contacts of
one feasible kernel, proving optimality. The forward direction of
the star identity now gives the full triple version. $\square$

The test applies within connected components. For an optimum on
a disconnected graph, each active latent label must itself determine
the connected component. Indeed adjoining the component to the label
decreases $M=I(X;Y|V)$ by its conditional entropy given $V$, and
leaves $B=I(V;Y|X)+I(V;X|Y)$ unchanged.

## 2. The boundary is sufficient for the latent

Take an optimal finite latent. On any finite bipartite tree of maximum
degree three, condition on $V=i$, sample a root from its marginal in
$q_i$, then propagate independently along edges with the corresponding
conditional laws. This is independent of the orientation used to
sample it. For a configuration with edges in $S$ its probability
given $i$ is
$$
 \prod_{e=(u,v)} w(x_u,y_v)
 \prod_u q_{iX}(x_u)^{1-\deg(u)/3}
 \prod_v q_{iY}(y_v)^{1-\deg(v)/3}.                          \tag{2}
$$
This follows by multiplying the edge laws and dividing by each vertex
marginal to the power $\deg-1$. A configuration with an edge outside
$S$ has zero probability. Conditional on all vertices of degree
less than three, the other vertices are independent **of the
label**. Their joint law is proportional to the product of $w$
over the edges with the boundary fixed. This is a Gibbs
specification common to all the components.

For the rest of the note start from a central edge $Z=(X,Y)$.
Grow a binary tree of depth $n$ outward from each endpoint.
Let $L_n,R_n$ be the two lists of vertices at level $n$,
$D_n=(L_n,R_n)$. Thus $D_0=Z$ and $D_n$ contains $2^{n+1}$
observations. By (2) we have $V\perp Z\mid D_n$ for all $n$.
Use $D_n$ as a latent in its own right and denote its score by
$\mathcal E_n$. The next result quantifies the recovery of the
stochastic optimum. It does not claim a hard code from the central
edge alone.

## 3. Exact exponential rate for every fixed optimal mixture

For a component $q_i$ let $\theta_i$ be the maximal correlation
of the two endpoints, taking zero if one side is constant. Put
$\lambda=\max_i 2\theta_i^2$. Then $\lambda\le1/2$ and, if
$\lambda>0$,
$$
         \mathcal E_n-\tau(p)=\Theta_{p,V}(\lambda^n).        \tag{3}
$$
If $\lambda=0$ the excess vanishes for $n\ge1$. The constants
are allowed to depend on the source and the mixture. For example,
[finite projective planes](Planes.md) show that even at very small
$\lambda$ the ratio $\mathcal E_n/\tau$ can stay near two for
arbitrarily many initial levels.

### Strict relative entropy contraction

Work in one component $q$ with kernel $w$. Let $K$ denote its
conditional transition from $X$ to $Y$. For every law $a$ on $X$,
$$
                D(aK\Vert q_Y)\le \tfrac12 D(a\Vert q_X).
$$
In fact the difference between the right and left sides times two
is the kernel defect $G_w(a\otimes K)$ from
[the dual formula](IndependentCopies.md), where $a\otimes K$
means the joint law $a_xK(y|x)$. To see this expand the logarithm
using the contact equation for $q$. Equality requires this new law
to be another contact. It then has full support on $S$ and
$a_x/q_X(x)=[(aK)_y/q_Y(y)]^2$ on every edge. Connectivity and
normalization force $a=q_X$.

Furthermore $\theta\le1/2$ by the local expansion of the component
norm inequality at constants. Take centered unit variance $f,g$
and use $1+\varepsilon f,1+\varepsilon g$. The second-order
coefficient on the right is $1/2$, bounding $\mathbb E fg$.
Near $a=q_X$, the second-order expansion of the relative entropies
therefore bounds the limsup of their ratio by $\theta^2\le1/4$.
Indeed if $a/q_X=1+f$, the output density is
$1+\mathbb E[f(X)|Y]$ and the input and output divergences are
half their squared deviations up to a relative error tending to
zero, uniformly on a fixed finite alphabet. By compactness the
contraction constant can be taken to be $\eta<1/2$. Use the
larger constant for the two orientations, or zero for a product
component. Thus $I(U;Y)\le\eta I(U;X)$ for any $U-X-Y$ with
endpoint law $q$, by averaging over $U$.

### A binary branch

Write $a_n^X=I(X;L_n)$ and $b_n^X=I(Y;L_n)$ under $q$, and
swap sides for $a_n^Y,b_n^Y$. The two branches below a root
are independent given the root. Hence
$$
 a_{n+1}^X\le 2 b_n^Y\le 2\eta a_n^Y,\qquad
 a_{n+1}^Y\le 2 b_n^X\le 2\eta a_n^X.                         \tag{4}
$$
This proves exponential convergence to zero.

For the precise rate put
$$
 v_n^X=\mathbb E_{L_n}\sum_x q_X(x)
 \left(\frac{\Pr(X=x|L_n)}{q_X(x)}-1\right)^2
$$
and define $v_n^Y$ similarly. These quantities are comparable
to the corresponding $a_n$ up to positive fixed factors by the
bounds on $(t\ln t-t+1)/(t-1)^2$ over a compact interval,
using the continuous limit at one.

We claim that for $v_n=\max(v_n^X,v_n^Y)$,
$$
               v_{n+1}\le 2\theta^2 v_n+O_q(v_n^{3/2}).     \tag{5}
$$
Take the two child messages to a root $X$. A message from one
child observation list $l$ is the function
$f_l(x)=\Pr(X=x|l)/q_X(x)-1$. It is the conditional expectation
given $X$ of the corresponding centered posterior density of
the child. Its mean squared norm in $L^2(q_X)$ satisfies
$u=\mathbb E\|f_l\|^2\le\theta^2 v_n^Y$ by maximal correlation.
Write $f,g$ for messages under the **product** law of two
independent lists. They are independent with mean zero as vectors,
and have bounded norms depending only on $q$.
The actual law of the lists has density
$1+\langle f,g\rangle$ relative to this product. The root
posterior density is
$(1+f)(1+g)/(1+\langle f,g\rangle)$.

On $|\langle f,g\rangle|\le1/2$, the integrand for $v_{n+1}^X$
under the product law is
$$
 \frac{\|f+g+fg-\langle f,g\rangle\|^2}{1+\langle f,g\rangle}
 \le \|f+g\|^2+C_q(\|f\|+\|g\|)\|f\|\|g\|.
$$
This uses $\|fg\|\le C_q\|f\|\|g\|$ on a finite positive marginal
and the bounded norms. The other event has product probability
at most $4u^2$ by independence. The integrand is bounded there
by a constant since the joint density and every posterior density
are bounded, with integrand zero at a zero joint density.
Averaging proves (5), since $\mathbb E\|f+g\|^2=2u$ and the
error has mean $O_q(u^{3/2})$. With $\theta>0$ iteration gives
$v_n=O_q((2\theta^2)^n)$, because
$\sum_n\sqrt{v_n}<\infty$ by (4), bounding the product of
$1+O_q(\sqrt{v_n})$ factors.

For the opposite direction take centered unit singular functions
$f_X,f_Y$ with
$\mathbb E[f_X|Y]=\theta f_Y$ and
$\mathbb E[f_Y|X]=\theta f_X$. Sum the appropriate function over
the $2^n$ leaves on one side. This sum $U_n$ has covariance
$2^n\theta^n$ with the root function and variance
$$
           2^n\left(1+\sum_{k=1}^n 2^{k-1}\theta^{2k}\right).
$$
Indeed two leaves whose common ancestor is $k$ steps back
have covariance $\theta^{2k}$ by conditional independence.
The parentheses stay bounded. Projection onto this statistic
bounds the squared norm of the conditional root expectation
from below by the squared covariance divided by this variance.
That norm squared is at most $v_n^X$ by Cauchy–Schwarz.
Thus both branch informations are of order $(2\theta^2)^n$.

### Combining the branches

By the sufficiency from (2), using $(V,D_n)$ as a latent has
the same score as $D_n$. Subtract the score of $V$. For the
contribution within each component, the difference is
$$
 3I(Z;D_n)-2I(X;D_n)-2I(Y;D_n)
 =a_n^X+a_n^Y-2b_n^X-2b_n^Y+I(L_n;R_n).                      \tag{6}
$$
Here $L_n-X-Y-R_n$ is a Markov chain within the component,
giving the identity by expansion. By contraction and data
processing, (6) lies between $(1-2\eta)(a_n^X+a_n^Y)$ and
$a_n^X+a_n^Y$. Product components give zero at $n\ge1$.
Average with the positive label weights to get (3).

## 4. An optimization with no free latent alphabet

Fix the finite tree of depth $n$ above. Minimize the score of
the boundary as a latent for the central edge over **all joint
laws of its vertices having edge law $p$ on every edge**.
No conditional independence need be imposed. This is a compact
optimization on one polytope determined by $p$. Denote its value
by $t_n$. Every such boundary is an admissible stochastic latent,
and the optimal mixture construction is feasible. Therefore
$$
 \tau(p)\le t_n\le \mathcal E_n,\qquad
                  \tau(p)=\lim_n t_n=\inf_n t_n.
$$
The bound above on $t_n-\tau$ is $O_{p,V}(2^{-n})$.
The lower estimate in (3) is for the specified tree construction
only. This formulation, like [regularization over independent
copies](IndependentCopies.md), gives an exact family of tests
for a universal constant. For every $c\ge0$, it is equivalent
to require $T(p)\le c t_n(p)$ for all $p,n$, or to require
$T(p)\le c\tau(p)$ for all $p$. The boundary labels in this
formulation are stochastic. The convergence result alone
does not control the cost of making a decision from a single
edge.

All the claims about values extend to disconnected sources by
generating the component once for the whole tree. A positive-depth
boundary identifies that component. Each vertex in any feasible
coupling has its component determined by the central edge,
since every edge belongs to the support and the tree is connected.

## 5. Exact recovery at finite depth with dependent branches

In fact the unrestricted optimization $t_n$ in Section 4 stabilizes
**exactly**. On a connected finite support, given *any* finite
latent $V$, there is a depth after which we can realize the same
score using the boundary alone, with every edge marginal equal to
$p$. We can arrange
$$
                 H(V|D_n)=0,\qquad I(D_n;Z|V)=0.             \tag{7}
$$
The boundary and $V$ then have exactly the same information
about each of $Z,X,Y$ and hence the same score. This extension
uses dependent branches and need not have the Gibbs conditional
law (2). The following construction separates the two issues of
moving information along a support and encoding it across leaves.

**Path lemma.** For every sufficiently large $k$, there is a
coupling along a path of $k$ edges with consecutive laws $p$
in the appropriate order and *independent endpoints*. The
initial vertex can be on either side.

Generate the standard alternating Markov chain with edge law
$p$ up to the penultimate vertex. The two-step chain on each side
is irreducible with positive diagonal by connectivity, so the
conditional law $u_a$ of the penultimate vertex given initial
letter $a$ tends uniformly to its stationary marginal $u$,
on either parity subsequence. For specificity the last edge has
stationary marginals $u,v$. Start its conditional joint matrix at
$\operatorname{diag}(u_a/u)p$, transposing $p$ if necessary.
It has the correct first marginal and, averaged over $a$, equals
$p$. Its second marginal $v_a$ tends to $v$.

Add a signed matrix with zero row sums and column sums $v-v_a$,
supported on a fixed spanning tree of the support graph. The map
from the column differences to this correction is linear and
bounded. For example send each column difference along the unique
path to a fixed base column, using alternating signs on the edges.
The base column receives the required remaining difference.
The corrections thus average to zero, and for sufficiently large
$k$ all entries stay nonnegative since the preliminary matrix
tends to the strictly positive edge masses on its support.
Sample the last vertex by conditioning this corrected matrix on
the penultimate vertex and $a$. This gives the claim.

**Encoding.** Suppose one of the two alphabets has at least two
used symbols. Choose a letter of that side with probability
$0<\alpha<1$. Number the $r$ active labels $0,\ldots,r-1$.
Take $m=2^d$ so large that $m\min(\alpha,1-\alpha)>r$.
For each $i$ there is a random integer $J$ in $[0,m]$
congruent to $i$ modulo $r$ with mean $m\alpha$, by mixing
the nearest two such integers surrounding the mean.
Select a uniform $J$-element subset of $m$ positions at which
to write the distinguished letter. Fill the other positions
according to the marginal conditioned on avoiding that letter.
Each position has the same marginal for every $i$, while the
whole vector determines $i$ by the count. Use any vector with
the correct one-position marginals independent of $V$ on the
opposite side.

For $n$ large, grow the trees to level $d$ by the ordinary
transition for $p$ from the central edge, starting with the
prescribed joint law of $Z,V$. At distance $n$ the two halves
of the boundary consist of opposite alphabets. Use the encoding
above on the half with the chosen alphabet. Sample the two
vectors given $V$, independently of the central edge and the
tree so far conditional on $V$. Match one position to each
level-$d$ vertex in that half. In its descendant tree use a
single path of length $n-d$ from the path lemma, with the
level-$d$ vertex and the prescribed position as endpoints.
Draw the interior of the path by conditioning on its endpoints
and copy the same path value to all descendants at each level.
Do this also for the other half. Each matched pair of endpoints
has the independent law of the lemma, so every edge has the
required marginal. Each prescribed position appears the same
number of times at the boundary. Dividing the count by that
multiplicity and taking its residue recovers $V$, proving (7).
A one-edge support has zero optimum and needs no encoding for
that optimum.

Applying this to a finite stochastic optimizer proves $t_n=\tau$
for every sufficiently large $n$. For disconnected supports apply
the construction to each optimum within a component, using the
same final depth. Only the claim for optimal scores is needed
on singleton components. This is an exact representation theorem
and gives no extra randomness to a deterministic map of the
central edge.
