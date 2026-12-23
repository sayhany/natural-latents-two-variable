# A scalar dual for the deterministic problem

This note uses natural logs. It builds on [Satya Benson's block
prices](https://github.com/satchlj/stoch-to-det-lower) and
[Alexis Olson's use of block mass windows](https://github.com/AlexisOlson/natural-latents/pull/1).
The exactness argument applies subadditive duality for integer programs,
with a scalar encoding of a partition. The count inequalities in
Section 3 are also [formalized in Lean](Packing.lean).

## 1. One function of one variable

Write $S=\operatorname{supp}p$ and $L=H(p)+H(p_X)+H(p_Y)$.
Let $h(x)=-x\ln x$ with $h(0)=0$. For a block $A\subseteq S$ put
$$
 B(A)=2\sum_x h(p(A\cap\{X=x\}))+2\sum_y h(p(A\cap\{Y=y\}))-h(p(A)).
$$
This is nonnegative. The row entropy sum is $h(p(A))$ plus
$p(A)$ times the entropy of $X|A$, and likewise for the column
sum. The minimum sum of $B$ over partitions is $T(p)+L$ by entropy
expansion. See also [CountEntropy.lean](CountEntropy.lean).

Let $w$ be **any** positive probability vector on $S$. Consider
$$
 D_p(w)=\sup\{f(1): f:[0,\infty)\to[0,\infty),\
 f(0)=0,\ f\text{ subadditive and Lipschitz},\
 f(w(A))\le B(A)\text{ for every }A\subseteq S\}.
$$
One may also require $f$ to be piecewise linear on bounded intervals.

1. $D_p(w)\le T(p)+L$.
2. For an open dense, relatively full-measure set of $w$, equality
   holds **and the supremum is attained**. This includes a dense set
   of positive rational weights.
3. One can set $w=p$ for an open dense, relatively full-measure set
   of $p$ on any fixed support. Thus the best universal constant is
   unchanged if it is tested only through such scalar inequalities
   with the **true** block masses.

To prove this, say that $w$ separates partitions if
$$
 k\in\mathbb N^S,\quad k\cdot w=1\quad\Longrightarrow\quad k=\mathbf 1 .
 \tag{1}
$$
On a neighborhood where $w_z\ge\eta>0$, the test only involves
$k_z\le1/\eta$. Each excluded equality is a proper hyperplane or
empty in the affine hull. Thus (1) holds on an open dense set of
full relative measure. It contains rational points arbitrarily close
to each point of the positive simplex.

In fact for **every** $w$ the scalar problem has exact value
$$
 D_p(w)=\min\left\{\sum_{\emptyset\ne A\subseteq S} n_A B(A):
 n_A\in\mathbb N,\quad\sum_A n_A w(A)=1\right\}.               \tag{2}
$$
The right side is a finite minimization, includes all partitions and
dominates $f(1)$ by subadditivity. To attain it, for $K>0$ take
$$
 f_K(x)=\inf_{n_A\in\mathbb N}
 \left[\sum_A n_A B(A)+K\left|x-\sum_A n_A w(A)\right|\right]. \tag{3}
$$
Only nonempty blocks are used. The zero vector is allowed. This
function is nonnegative, zero at zero, $K$-Lipschitz, and
subadditive by adding two count vectors and applying the triangle
inequality. A single copy of $A$ proves $f_K(w(A))\le B(A)$.
On $[0,R]$ any total weight above $2R$ can be dropped by comparison
to the zero vector. This leaves finitely many counts, so $f_K$ is
piecewise linear there. On $[0,1]$ the finitely many weights other
than one have a strictly positive minimum distance from one.
Choosing $K$ greater than $B(S)$ divided by that distance ensures
that $f_K(1)$ is exactly the right side of (2).

Under (1) every count vector in (2) covers each cell exactly once.
Apply (1) to $k_z=\sum_{A\ni z}n_A$. Hence (2) is the partition
optimum. This establishes the first two assertions. For the third,
$T$ is the minimum of finitely many continuous partition scores and
$\tau$ is continuous on the probability simplex. For the latter use
finite attainment with the common bound $|X||Y|$ on labels and
minimize the continuous score over the compact set of channels
from cells to those labels. The inequality $T\le c\tau$ extends
by continuity. In particular, in terms of the usual concave
envelope, $C^*$ is the least $c$ such that for **all** $p$ and all
the above functions with $w=p$ one has
$$
 f(1)\ \le\ L(p)+c[\Psi(p)-\operatorname{cav} F(p)].
$$
No limiting issue arises when $\tau=0$ by the zero-error theorem.
No estimates uniform in $K$ are asserted. Very small separating
perturbations can require large $K$.

## 2. What the scalar test can miss

Take the uniform law on six cells in three different rows with
pairwise disjoint column sets of sizes $3,2,1$. Here $T=0$ by
the component code and
$$
 L=3\ln 6-\tfrac12\ln 3-\tfrac13\ln 2.
$$
The three-cell component repeated twice costs just
$3\ln6-\ln3<L$. It is feasible in (2) with $w=p$.
Thus a scalar bound on a symmetric source using its masses alone
can be strict. An arbitrarily small perturbation of **only** the
auxiliary weights removes the degeneracy if it satisfies (1).

The difference from [fractional partitions](IndependentCopies.md)
is important. There one may reuse blocks with fractional weights,
but must cover every cell to extent one. Its dual is the linear
cell price $g(A)=\sum_{z\in A}g_z$ with $g(A)\le B(A)$. In (2)
each block is used integrally, yet only one scalar resource has to
be respected. We may also combine the methods. For any subadditive
$f$ and additive $g$ with $g(A)+f(w(A))\le B(A)$ one gets the lower
bound $g(S)+f(1)$. Neither $f$ nor $g$ needs to be nonnegative for
this direction.

## 3. Two linear prices and the integrality of a single count

A short certificate can use just two additive prices $u,v$ on
the cells and numbers $a,b\ge0$. For each block suppose there is
**some** integer $k_A$ with
$$
 B(A)\ \ge\ \max\{u(A)-b k_A,\ v(A)+a k_A\}.
$$
Then, for every integer $j$,
$$
 T+L\ \ge\ \min\{u(S)-bj,\ v(S)+a(j+1)\}.                      \tag{4}
$$
Indeed the sum of the $k_A$ along any partition is at most $j$ or at
least $j+1$. This is the split disjunction familiar from integer
programming. The choices can be arbitrary functions of individual
blocks. [Packing.lean](Packing.lean) proves the abstract sum
inequality and applies it to the original deterministic optimum in
the scaled count units of [CountEntropy.lean](CountEntropy.lean).

For a particularly simple mass-based form, choose $u=g+jbw$,
$v=g-(j+1)aw$, $j\ge0$. Restrict to $k_A=0$ or $1$. Then the
pointwise hypothesis is exactly
$$
 B(A)\ge g(A)+\phi(w(A)),\qquad
 \phi(m)=\max\{b(jm-1),\ \min\{bjm,\ a(1-(j+1)m)\}\}.
 \tag{5}
$$
Indeed the right side minus $g(A)$ is the smaller of $bjm$ and
$\max\{b(jm-1),a(1-(j+1)m)\}$. Formula (4) now gives $T+L\ge g(S)$.
With total weight $Z\le1$ the extra term is $bj(Z-1)$, as proved
in the theorem `massFee_total`. The two separate affine prices in
(4) also allow nonuniform weights in (5).

Allowing an arbitrary integer in this last argument gives a
periodic variant. For $a,b>0$ set $\theta=a/(a+b)$,
$$
 h_{a,b}(x)=\min_{k\in\mathbb Z}\max\{b(x-k),a(k-x)\}.
$$
This is the piecewise linear subadditive function on the unit circle
with peak $ab/(a+b)$ at $\theta$. For example subadditivity follows
by adding two choices of $k$. The unrestricted fee in (5) is
$h_{a,b}((j+\theta)m)-abm/(a+b)$. The restriction to two integers
can make (5) easier to use at large masses. All these short tests
are sufficient. Only the unrestricted subadditive construction in
Section 1 is claimed to be complete.

