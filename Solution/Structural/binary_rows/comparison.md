# The sharp constant for an arbitrary finite alphabet versus a binary one

**Theorem (computer-assisted, outside Lean).** In the original problem
with just one of $X,Y$ binary, the exact supremum is the number $c$
defined by (3), (9) and the isolated stationary solution in Section 5
of [README](README.md). In particular
$$
 1.8187821830137466874415 < c < 1.8187821830137466874417.
$$
It is **never attained** by a finite law with positive denominator.
Modulo swapping the binary symbols, the row measure $\mu_*$ in (3)
is the unique optimizer in the weak closure at positive score.
The [finite-size theorem](asymptotic.md) gives a sharp asymptotic
correction as the number of rows increases.

The lower bound and the strict comparison for a box of fitted soft
parameters were proved in the [construction](README.md) and
[neighborhood calculation](neighborhood.md). Here is the global step.
All logarithms are natural.

## 1. Three parameters suffice, including at the boundary

Suppose $Y$ is binary. By [the row game](../RowGame.md), Section 3,
a disconnected source has zero score, and a connected source either
has a constant stochastic optimizer (ratio one at positive score),
or has exactly two distinct optimal contacts. Collapse duplicates.
After possibly exchanging the symbols of $Y$ and relabeling the contacts,
we need only consider
$$
  C=(\pi,f,g)\in[0,1/2]\times[0,1]^2,\quad
  \pi>0,\qquad f,g>0,\qquad f+g<1.
$$
Here $\Pr(V=1)=\pi$, $\Pr(Y=1|V=0)=f$, $\Pr(Y=0|V=1)=g$.
All zero cells in the joint law remain allowed. We use the slightly
smaller comparison constant
$$
                         c_0=1.8187821830137466
$$
off the sharp local box. This uniform margin, though small, is useful
for compactness and stability.

## 2. Exclusions

The checker has six kinds of terminal test in this part. An entire box
must satisfy the indicated test. Tests 3 through 6 use only elementary
monotone endpoint bounds. Define
$$
  x=f^{1/3},\quad X=(1-f)^{1/3},\quad y=g^{1/3},\quad
  Y=(1-g)^{1/3},\qquad s=XY+xy .
$$
Upper-case letters in these tests denote scalars.

1. If $f+g\ge1$ there is no model to check.
2. The explicit box of [neighborhood.md](neighborhood.md), with
   integer center and radius in units of $10^{-9}$, satisfies the
   sharp comparison at $c$. Equality requires $(\mu_*,C_*)$.
3. The two inequalities $Xy\,s\ge x^2Y^2$ and $xY\,s\ge X^2y^2$
   are necessary by [BinaryContacts](../BinaryContacts.md),
   Section 1. Violation of either excludes a box.
4. Put $H=\max(X^2 y+x^2 Y,y^2 X+Y^2 x)$. If
   $(1+c_0)H^3>2$, the constant code suffices. Indeed for either
   marginal the two orders of the one-third overlap give these same
   two numbers. To see this write the common contact kernel as $W$,
   with marginal vectors $a_i,b_i$ in contact $i$. The expression
   $\sum_{xy} W_{xy}a_0(x)^{2/3} b_1(y)^{2/3}$ is both
   $\sum_x a_0(x)^{2/3}a_1(x)^{1/3}$ and
   $\sum_y b_0(y)^{1/3} b_1(y)^{2/3}$ by the contact equations.
   Interchange 0 and 1. For each marginal, Hölder interpolation
   bounds $H$ above by its affinity raised to $2/3$. Hence the square
   of the smaller affinity is at least $H^3$. Apply
   [Merging](../Merging.md), (3), with $t=1$, $t'=c_0$. The cost
   of the constant code is at most $M+c_0 B\le c_0\tau$, where
   $M=I(X;Y|V)$ and $B=I(V;X|Y)+I(V;Y|X)$.
5. If $\sqrt{(1-f)g}+\sqrt{f(1-g)}\le1/25$, use the posterior
   mode and [BinaryContacts](../BinaryContacts.md), (6) and its
   corollary. Here $k\ge\log_2 13>11/3$ by $13^3>2^{11}$, so
   the factor is at most $1+9/11<c_0$.
6. For small priors use the constant code again. By the chain
   rule $I(X;Y)-\tau=I(V;X,Y)-2B\le h(\pi)$. By (1), (2) and
   the simultaneous minimum in [BinaryContacts](../BinaryContacts.md),
   both contact mutual informations are at least
   $$
       L=2\max(f(1-f),g(1-g))\,XyxY/s^2 .
   $$
   In fact the two canonical matrices have the same mutual
   information, by transposition and relabeling. For each apply
   Pinsker's inequality on the binary column, averaged over the
   row, to get twice the variance of the conditional column mean.
   Thus $M\ge L$, and $h(\pi)<(c_0-1)L$ suffices. Here $h$
   is increasing up to $1/2$.

## 3. One mixture can certify a whole box

Write $J_C$ for the soft cost in (1) of the README and
$\tau_C=\int J_C\,d\mu-h(m)$, where $m=\int r\,d\mu$.
Consider a box whose coordinate midpoint is $C'=(\pi',f',g')$.
For an optimal fitted $C$ in it,
$$
  \tau_{C'}-\tau
  \le D(\pi\Vert\pi')+2(1-\pi)D(f\Vert f')+2\pi D(g\Vert g').
                                                               \tag{12}
$$
Here $D$ is binary KL divergence. Keep the stochastic assignment
fixed while replacing the fitted prior and the two templates in (1)
of [RowGame](../RowGame.md). Expanding the log costs gives exactly
the right side as the increase. Reoptimizing assignments can only
reduce it. This argument also works when the center is not the
optimum for any row law. Let $E$ be $c_0$ times the largest right
side over the eight corners. Separate convexity places a maximum
there, even for boxes meeting a coordinate plane.

For a trial hard dictionary $(p,u,v)$, use
$\pi_i^d=(1-p,p)_i$ and $b_0=(1-u,u), b_1=(v,1-v)$.
Also choose $t\in(0,1)$ and put
$$
 L_{iy}=-\ln\pi_i^d-2\ln b_i(y)-(c_0-1)\ln(1-t,t)_y .
$$
The last term is a cross-entropy upper bound for $(c_0-1)h(m)$
after averaging. For a choice of hard labels on the two cells
of a row put
$$
   V(r)=(1-r)L_{i0}+rL_{j1}+(2\,1_{i\ne j}-1)h(r).
$$
Let $V_D$ be its minimum over $i,j$. The certificate gives positive
weights summing to one on a list of such trials. It verifies
$$
          E+\sum_D w_D V_D(r)-c_0 J_{C'}(r)<0
                   \qquad(0\le r\le 1).                      \tag{13}
$$
Integration, the row formula and (12) give $T<c_0\tau$ on the box.
For a given source, taking the best one of the fitted hard
assignments is at least as good as their average. The parameter
$t$ used for the entropy tangent can vary across trials.

## 4. A certificate on the continuum

Two checkers verify (13) in different ways. Either one suffices.

**Real balls.** In [comparison.py](comparison.py), for each row interval
choose one action per dictionary and **one common soft trial** $z>0$.
This gives the upper bound
$$
 E+\sum_D w_D V(r)-c_0[2h(r)+3r\ln z-\ln M_{C'}(z)] .
$$
It is affine plus a negative multiple of $h$, hence convex. Testing
both endpoints suffices. If that fails bisect the interval, allowing
new trials in each half. Floating-point choices of the actions and
$z$ merely suggest trials. Every accepted endpoint is checked using
Arb intervals at 128-bit precision. A separate run checks the
stationary solution and neighborhood at 192 bits.

**Integers.** In [replay.cpp](replay.cpp) keep the hard action
fixed on a row interval $[l,u]$, but choose separate soft trials
at the two endpoints. To fill the interior let $G$ denote the left
side in (13) with these hard actions fixed and the exact $J_{C'}$.
Then $G-3h$ is convex. In detail, under the normalized weights
$M_i z^i$, where $M_i$ is coefficient $i$ of the soft cubic, $i$ is
a mixture of binomials of size three with overall mean $3r$ at the
row optimum. Thus $\operatorname{Var}(i)\ge3r(1-r)$, giving
$$
 J''_{C'}=-\frac{2}{r(1-r)}+\frac{9}{\operatorname{Var}(i)}
 \le \frac{1}{r(1-r)} .
$$
Consequently $G''\ge-(1+c_0)/(r(1-r))\ge3h''$, with continuity
at the boundary. An upper bound for $G$ is the larger endpoint
bound plus three times the maximum entropy above its chord.
Writing $d=u-l$ and $v=\min(l,1-u)$, the correction is at most
$3d$ and, if $v>0$, also at most $d^2/v$. For the first, the
entropy Jensen gap is information between a selector and a binary
sample from one of the endpoint laws. Reveal an independent flag
for their non-common mass $d$ to bound it by $d\ln 2$. For the
second, $|h''|\le 2/v$ throughout and the interpolation error is at
most $(2/v)d^2/8$ before the factor three.

## 5. Replay and arithmetic

The input [certificate.txt.xz](certificate.txt.xz) expands to ASCII with
SHA-256
~~~text
1d6988da004c01eb81dc5ad43244ebc19ec84739a9a3f159027188162a9e7bf2
~~~
Use the commands in [README](README.md) for the center and local
proof. For the global step, from the repository root run either
or both of the following.

~~~sh
d=Solution/Structural/binary_rows
python3 -B "$d/comparison.py"
g++ -std=c++20 -O2 -Wall -Wextra -Wshadow -fsanitize=undefined \
    -fno-sanitize-recover=all "$d/replay.cpp" -o /tmp/binary-replay
xz -dc "$d/certificate.txt.xz" | /tmp/binary-replay
~~~

Start with four equal subdivisions on each of the three axes, in
lexicographic order. A preorder record is a split on axis 0, 1 or
2 (midpoint, lower child first), an X for an exclusion, or C and a
positive count followed by rows $p,u,v,t,w$ with each entry an
integer in units of $1/S$, $S=2^{55}$. Both replays checked 16,888
boxes, 8,412 splits and respectively 32, 16, 144, 129, 78 and 1,277
boxes by tests 1 through 6. The remaining 6,800 boxes used 21,598
hard trials. The maximum split depth was 51. The real-ball and
integer verifiers visited 633,986 and 787,970 row intervals,
respectively. These counts include internal nodes.

The integer version uses signed 64-bit fixed point at scale $S$
and signed 128-bit products. Multiplication and division round
outward. Root proposals are certified by integer comparisons,
including rounding a square in the conservative direction when
testing a cube. The soft trial is specified by $s=z/(1+z)$, so
the polynomial evaluated for the log is
$(1-s)^3 M_{C'}(s/(1-s))$ and the linear term uses
$3[(1-r)\ln(1-s)+r\ln s]$. Endpoints 0 and 1 allow their
corresponding limiting trials. The checks on the inputs,
weights, log range, trial values and individual costs bound all
the accumulators. For instance a weighted sum of costs below
$150S$ with nonnegative weights summing to $S$ is below $150S^2$,
while the 128-bit signed limit exceeds $2^{16} S^2$. The
undefined-behavior sanitizer supplies a further check.

For the log error in this version, take $U=2^{61}$ and $T=4096$.
The table for $\ln(i/T)$, $T\le i\le2T$, computes the first 23
odd terms of twice the atanh series at $(i-T)/(i+T)\le1/3$ in
units $1/U$, rounding down. The initial error in these units is
at most one, the squared-argument error below two, and each odd
power error below three by the recurrence (multiply the old
error by at most $1/9$, add at most $2/3$ and one). The omitted
tail is below one unit, giving a total error below 185. Normalize
the input by a power of two with exponent at most 55, use the table
also for $\ln 2$, then evaluate $\ln(1+y)$ to degree four for
$0\le y\le1/T$. The tail is at most $U/(5T^5)<1$ unit and the
rounded operations cost fewer than 20 units. After conversion to
scale $S$ the error is less than $240/S$. All log endpoints use
this allowance. In particular $h$ is enclosed by summing upper
bounds for its two terms and subtracting $(4\cdot240+2)/S$ for
a lower bound.

For context, the data were discovered by solving a finite matrix
game, alternating likely maximizing row laws with best threshold
responses and adding violated rows. Near the sharp model, direct
linear programming was poorly conditioned. An additional proposal
used the local tangent of (3), sampled the suffix prices and fitted
the mixture weights to slopes of the continuous dual. None of the
search optimizers, choices of how to split a box, or stopping criteria
are required for reproduction.

## 6. Equality, weak limits and determinization

Every finite law of positive denominator obeys the bound. Outside
the local box the factor is at most $c_0<c$. Inside it equality at
$c$ would require the continuous density of (3), which a finite
law cannot have. Conversely the finite laws in Section 4 of the
README approach $c$.

For any weak limit with a positive denominator, the continuous
extensions in Section 1 of the README apply. Indeed a law with no
mass in the open interval has a deterministic zero-error code. At
a law with positive mass there, minimizing dictionaries cover
both symbols, and the compactness and semicontinuity proof works
unchanged. Approximate a putative maximizing law by finite laws.
Eventually their ratios exceed $c_0$, so their fitted soft
dictionaries are in the local box up to the binary symmetry. Pass
to a subsequence with fixed orientation and limiting dictionary
in that closed box. Continuity now gives equality in the local
comparison, forcing the law $\mu_*$. This also proves convergence
of all near-maximizers after orienting the labels, provided their
denominators stay bounded below. The [stability estimate](asymptotic.md)
removes this proviso.

For an arbitrary finite source in this subproblem the optimal
determinization itself uses just sorting and the two thresholds of
[RowGame](../RowGame.md). Compute cumulative column masses and
cumulative row entropy, test the resulting $(n+1)(n+2)/2$ nested
pairs in (2) of the README, and take a best one. This realizes
the sharp universal guarantee without fitting the soft optimizer.
