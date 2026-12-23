# Three distinct costs of determinization

For a finite source, disjointness is only the last of several
constraints. We introduce an intermediate optimization requiring
flat likelihood ratios on sections. It has a dual obtained by
replacing ordinary summation inside Lorell's norm by a maximum
of geometric means. All three steps in the resulting comparison
can be strict at once, even with five symbols and just three
possible shifts.

Here are the **sharp values** for $X$ uniform on $\mathbb Z/5$,
$Y=X+D$ and independent $D$ with probabilities $(1,4,1)/6$
on $(-1,0,1)$. The sections are diagonals. Values are in nats,
rounded for display.

| Restriction on component laws | Minimum |
| --- | ---: |
| None, stochastic optimum $\tau$ | 0.430104056413 |
| Uniform on each occupied diagonal, $\tau_{\rm sec}$ | 0.518731132638 |
| Conditional restrictions of the source, $T_f$ | 0.726706369811 |
| Restrictions forming a partition, $T$ | 0.734998481403 |

The proof below includes an algebraic specification of the first
value and closed forms for the others. It is computer-assisted,
using rational and integer comparisons outside Lean. In particular
the cost of fitting the relative masses of the sections can
exceed the other two increments combined.

## 1. A family of exact duals

Fix $S=\operatorname{supp}p$ and a partition $\mathcal P$ of
$S$. Call a component $q$ admissible if for each $P\in\mathcal P$
the ratio $q_z/p_z$ takes at most one **positive** value on $P$.
Zero is allowed in addition. Write $\tau_{\mathcal P}$ for
the minimum original score over decompositions into such laws.
The singleton partition gives $\tau$ and the one-part partition
gives the fractional partition optimum $T_f$ of
[IndependentCopies](IndependentCopies.md). Refining $\mathcal P$
can only decrease its optimum.

For a finite positive measure $\mu$ define
$$
 \mathcal L_\mu(F)=\max_{\emptyset\ne A\subseteq\operatorname{supp}\mu}
 \mu(A)\exp\left(\frac{\sum_{z\in A}\mu_z\ln F_z}{\mu(A)}\right),
 \qquad F\ge0 .
$$
Use zero for the geometric mean in case of a zero factor.
Write $p|_P$ for the **unnormalized** restriction. For a positive
matrix $w$ on $S$, zero outside, set
$$
 N_{\mathcal P}(w)=\max_{a,b}\sum_{P\in\mathcal P}
 \mathcal L_{p|_P}\left(\frac{w_{xy}a_x^{2/3}b_y^{2/3}}{p_{xy}}\right)
$$
with $a,b$ probability vectors. Then
$$
 \boxed{\displaystyle
 \tau_{\mathcal P}(p)=\Psi(p)+3\max_{N_{\mathcal P}(w)\le1}\mathbb E_p\ln w .
 }                                                            \tag{1}
$$
For singleton sections this is the ordinary $\ell^{3/2}\to\ell^3$
norm. For a single section it is $K_p$ from
[IndependentCopies, Section 2](IndependentCopies.md).

**Proof.** The set of admissible laws is compact and contains
the point masses. Take the upper concave envelope of $F$ on
this set, evaluated at $p$. Standard finite-dimensional convexity
gives attainment with at most $|S|$ laws and a supporting affine
majorant there, since $p$ lies in the relative interior of the
simplex on $S$. Write its coefficients as $-3\ln w_z$.
Majorization is exactly the condition $G_w(q)\ge0$ on all
admissible $q$, using the notation of [IndependentCopies](IndependentCopies.md).

By Gibbs' inequality $G_w(q)/3$ is the minimum over $a,b$ of
$D_{\rm KL}(q\Vert w a^{2/3}b^{2/3})$, allowing an unnormalized
reference measure. Fix these vectors. A component chooses
one subset $A_P\subseteq P$ per occupied part, then a probability
vector over those parts. The reference weights in the resulting
divergence on parts are precisely
$$
 p(A_P)\exp \mathbb E_{p(\cdot|A_P)}
            \ln(w a^{2/3}b^{2/3}/p).
$$
Minimizing over the probability vector gives minus the log of
their sum. Maximizing that sum over the independent subset choices
gives (1), including the zero cases by dropping zero weights.
This also shows that every optimal component saturates the
section test at an optimal dual and its own marginals.

**Equality with the stochastic optimum.** On connected support,
$\tau_{\mathcal P}=\tau$ if and only if some stochastic optimizer
has posterior depending only on the section. Indeed all active
components at the stochastic optimum are positive everywhere
on that support by the contact equations. Their admissibility
is exactly this posterior condition. In particular for the rows
as sections, equality holds only when $\tau=T$. To check this
last point compare two active contacts. The likelihood ratio is
a product of the $2/3$ powers of the two marginal likelihood
ratios. Constancy on each row forces the column ratio constant by
connectivity, hence the column marginals equal by normalization.
Then the contact equation gives equal row marginals and equal
components. The converse follows from the constant optimizer
on connected support with $\tau=T$, by [Equality.lean](Equality.lean).
The same conclusion holds for a partition into full matchings.
The product of the likelihood ratios along any full matching is
the same, so if the ratio is constant on each matching it is
constant on all of $S$.

## 2. The cyclic test and its connection to Young's inequality

In a translation experiment on a finite group use the matchings
$y=xd$ as sections. For $d$ of positive noise probability put
$$
 C^{\rm sec}_{a,b}(d)=
 \max_{A\ne\emptyset}|A|
 \left(\prod_{x\in A}a(x)^{2/3}b(xd)^{2/3}\right)^{1/|A|}.
$$
With $\mathcal C_{\rm sec}$ the convex hull of these functions,
$$
 \tau_{\rm sec}(D)=\min_{C\in\mathcal C_{\rm sec}}D_{\rm KL}(D\Vert C^3).
                                                               \tag{2}
$$
Indeed the dual constraints in (1) are convex in $\ln w$, so we
can average the log dual under simultaneous left translations.
The resulting test is $\sum_d w(d)C^{\rm sec}_{a,b}(d)\le1$
for all $a,b$. As $\Psi=2H(D)$, Jensen gives one direction.
For the reverse take the maximizer of $\mathbb E_D\ln C$,
which is positive on the positive noise support. Differentiating
toward any other element gives feasibility of $w=D/C$.
This proves (2). With the maximum geometric mean replaced by
the sum of all the terms one recovers the exact stochastic test
of [Young](Young.md).

For comparison, for a line experiment let $x,y=x+d$ have joint
density $q$ with difference density $c$ and uniform conditional
law of $X$ on a measurable set $A_d$ of finite positive length
given $d$. The cheapest possible
$\mathcal J=I(X;Y)+I(X;D)+I(Y;D)$ over such laws equals
$$
 -\ln \sup_{a,b}\int_{\mathbb R}
       \left[\mathcal L_{dx}
           \left(a(x)^{2/3} b(x+d)^{2/3}\right)\right]^3\,dd ,  \tag{3}
$$
where $a,b$ are probability densities and the maximum in
$\mathcal L$ is replaced by a supremum. Here we take finite
entropies for the laws on the left. For fixed sets $A_d$ and
templates, the divergence of $c$ to the cube of the corresponding
length times geometric mean equals $\mathcal J$ plus twice
the two marginal divergences to $a,b$. This follows from
$h(X,Y)=h(c)+\mathbb E\ln |A_D|$. Fitting $a,b$ gives equality.
It remains to optimize the sets independently and take $c$
proportional to the resulting cubes.

For precision about this last interchange, approximate $a,b$ from
below by increasing simple subdensities of bounded support with
finitely many levels. The functional increases to its value on
the limit: in any set with positive geometric mean first restrict
to sets where both factors are bounded above and away from zero
and the approximations are bounded away from zero. Then use
dominated convergence and exhaust the original set. Integrability
of the positive part of the log on finite-length sets follows
from integrability of the individual densities. For simple
templates one can maximize over the finitely many upper level
sets of the product at each $d$. Indeed choose the highest values
first at a given length; inside a tied level the function
$l\exp(A/l+B)$ is convex in $l>0$, so an endpoint suffices.
These choices can be made measurably by first occurrence.
The lengths are bounded and the normalized cube density is at
most a constant times the cube of the chosen length, giving
bounded support and bounded joint and marginal densities.
The divergence identity with subdensities still gives an upper
bound for the true cost by Gibbs. Monotone convergence finishes
the argument. Thus the qualitative strict Young gap in
[Young, Section 3](Young.md) says that the supremum in (3)
is strictly below $(\sqrt3/2)^3$. Computing its sharp value
remains open here.


## 3. Five symbols, stochastic optimum

Let $A$ be the adjacency matrix of the five-cycle,
$H_t=tI+A$. Take the solution near $(0.320303,0.195419,0.045041,2.377583)$
of
$$
 \begin{aligned}
 a&=ta^2+2b^2,& b&=tb^2+a^2+c^2,& c&=(t+1)c^2+b^2,\\
 t(a^4+2b^4+2c^4)&=4(2a^2b^2+2b^2c^2+c^4).
 \end{aligned}                                               \tag{4}
$$
The precise isolating box and certificate are given below. Put
$m=a^3+2b^3+2c^3$ and $w=m^{1/3}H_t$. Then
$$
       \tau=2H(D)+\ln m+2\ln t,\qquad H(D)=\ln3-\tfrac13\ln2 .
$$
To see this, write $x=(a,b,c,c,b)$ and $u=x/m^{1/3}$.
The first three equations give $u=w u^2$ entrywise,
$\sum u_i^3=1$. The law $q_{ij}=w_{ij}u_i^2u_j^2$ has both
marginals $u^3$. Equation (4) sets the ratio of the total
diagonal mass to that on one neighboring diagonal equal to four.
Thus the five rotations of $q$ with equal priors realize the
required source. The cost formula follows from the dual as
soon as the norm of $w$ is at most one.

Since $t>2$, $H_t$ is positive definite. Cauchy–Schwarz in its
quadratic form shows the bilinear maximum is achieved at identical
nonnegative inputs $v^2$ with $\sum v_i^3=1$. By the polarization
of [Intervals, Section 1](Intervals.md) one can take
$v_0\ge v_1\ge v_4\ge v_2\ge v_3$, since the same sorting works
for nonnegative weights. If $\lambda$ is the norm of $H_t$,
equality in Hölder gives $\lambda v=H_tv^2$. Thus $z=v/\lambda$
solves $z=H_t z^2$ with $\sum z_i^3=\lambda^{-3}$.
It suffices to show every ordered nonzero nonnegative solution
with sum of cubes at most $m$ is $x$.

[soft5.py](soft5.py) checks these claims with rational arithmetic.
The following are details of the proof implemented.

1. For (4), use the center in the script and radius $r=10^{-43}$
   in maximum norm. For the residual map $F$ (left minus right)
   its Jacobian $J$ there satisfies $\|J^{-1}\|_\infty<10^4$ and
   $\|F\|_\infty<r/10^7$. The Jacobian varies by at most $10^4 r$
   in this box by direct differentiation, using $0<a,b,c<1$ and
   $0<t<3$. Thus $y\mapsto y-J^{-1}F(y)$ maps the box into
   itself and contracts. This isolates the solution and gives
   $2.37758311<t<2.37758312$, $m<0.048$.
2. For $z=H_t z^2$ at this same $t$, any two solutions in the
   box within 0.001 of the five-dimensional center in the script
   coincide. The inverse Jacobian of $z-H_t z^2$ at the center
   with the central $t$ has row-sum norm below 40. Within this
   box the Jacobian differs from it by less than 0.01, since
   $2(t+2)\cdot0.001+2\cdot10^{-8}<0.01$. Integrate the
   Jacobian on the joining segment and use invertibility.
3. The largest coordinate of a nonzero solution is at least
   $1/(t+2)>0.22$ by its own equation, and all are at most
   $1/t<0.43$. The script searches this box with integer
   endpoints scaled by $10^8$. It propagates the order constraints
   and drops boxes where the lower corner's sum of cubes exceeds
   0.048. The range of $z_i-t z_i^2$ is bounded by the lower
   endpoint values for the larger $t$ and the maximum for the
   smaller $t$, including its vertex. This must meet the range
   of the sum of the two neighboring squares. The direct equations
   $z_i=t z_i^2+z_{i-1}^2+z_{i+1}^2$ further contract the intervals
   with outward integer rounding. Any remaining box contained
   in the uniqueness neighborhood is accepted. Otherwise its
   widest interval is bisected, including the common endpoint
   in both children. In 1831 nodes only two such neighborhood
   leaves are needed. In particular the bounds prove global
   optimality even if an asymmetric ordered maximizer were
   initially allowed.

## 4. Five symbols, section optimum

For the upper bound choose the component supported on
$\{0,1\}\times\{0,1\}$ with diagonal probabilities $1/3$
each and off-diagonal probabilities $1/6$ each. Mix over the
five translates. This realizes the section cost
$$
               \tau_{\rm sec}=\tfrac73\ln2-\ln3 .
$$
The matching dual is $w(0)=2^{4/3}/3$,
$w(-1)=w(1)=2^{1/3}/3$. To check it one must prove
$$
       C^{\rm sec}_{a,b}(-1)+2 C^{\rm sec}_{a,b}(0)
                  +C^{\rm sec}_{a,b}(1)\le 3/2^{1/3}.          \tag{5}
$$
Fix the three nonempty sets selected in the geometric means,
of sizes $k_d$, and write $w'_d=(1,2,1)_d$. Taking the logarithm,
using the log-sum variational principle with probabilities $s_d$
on the three diagonals and fitting the two templates, the left
maximum in log units is
$$
 \max_s\left\{H(s)+\sum_d s_d\ln(w'_d k_d)
                  -\tfrac23[H(Rs)+H(Cs)]\right\}.               \tag{6}
$$
Each column of $R$ is uniform on its selected row set, and each
column of $C$ uniform on the corresponding shifted column set.

For the five translates of the square both marginal laws have
binary entropy $h((1+x)/2)$, $x=s_1-s_{-1}$. The difference of
(6)'s objective from its value at $s=D$ is
$$
       -D_{\rm KL}(s\Vert D)
           +\tfrac43[\ln2-h((1+x)/2)] .
$$
It is nonpositive by the moment generating function bound
$$
       (2+\cosh t)/3\le\cosh(3t/4)^{4/3}.
$$
Indeed the log derivative on the left at $t\ge0$ is at most
$\tanh(t/2)\le\tanh(3t/4)$. Taking the variational lower bound
on divergence with the test $td$ and maximizing in $t$ proves
the claim by the binary entropy formula. At $s=D$ we get exactly
the log of the right side in (5).

For all other sets [sections5.py](sections5.py) proves strict
inequality. It forms all $31^3$ triples, recording for each
nonempty row the bit mask of diagonals selected there, and
likewise for columns. Sorting both lists and swapping the
two marginals does not change (6). The square case is the
pair of lists $(3,6),(3,6)$ and has multiplicity five.
For the remaining 1904 pairs of lists, subdivide the probability
triangle by its three midpoints. On each triangle, bound $H(s)$
above by the cross entropy to its barycenter. The resulting
objective is convex in $s$, so it suffices to check the three
vertices. A failed test only triggers subdivision. The check
used 19940 triangles and maximum depth four.

More explicitly if the barycenter has entries $t_i/(3N)$ and
a vertex has entries $v_i/N$, multiply (6) at the vertex with
that upper bound by $180N$. Its first two terms become
$180\sum_i v_i\ln(3Nw'_ik_i/t_i)$. The last two become
$2\sum_j y_j\ln(y_j/(60N))$, where the entries of both
marginals have denominators $60N$ and numerators $y_j$.
The target is $60N(3\ln3-\ln2)$. The program uses the outward
[integer log bounds](binary/intervals.py).

## 5. Five symbols, fractional and integral optima

Use counts $4,1,1$ in each row. For each mask $M$ let $k$ count
selected central edges, $l$ the others, $m=4k+l$, and $r_i,c_i$
the selected row and column counts. Write
$$
 B(M)=\frac{m^m}{\prod_i r_i^{2r_i}c_i^{2c_i}},\quad
 P=\frac{12^{12}}{6^{24}5^{20}},\quad Q=1/7,
$$
with $0^0=1$. The log of $B$ is the block price in
[MassDual](MassDual.md) with unnormalized counts. Scaling to
probabilities and subtracting the source entropy terms only
adds a common constant to the sum of log costs divided by 30.
The script [sections.py](sections.py) checks, for all masks,
$$
                  B(M)^2\ge P^k Q^{2l-4k}.
$$
For a nonempty mask equality implies $(k,l)=(2,4)$, and each
pair of adjacent full rows attains equality. Give the five
such row pairs weight $1/2$ each. They cover every cell once,
so the fractional optimum has total unscaled log cost
$\tfrac52\ln P$. Its score is the cost of a uniform pair of
adjacent rows as in [Intervals](Intervals.md):
$$
       T_f=2H((1,5,5,1)/12)-\ln 2-H(D)
            =\ln3+\tfrac{10}3\ln2-\tfrac53\ln5 .
$$
This exceeds $\tau_{\rm sec}$ since $18^3>5^5$. There are five
central edges, so no partition can be tight on every block.

For the exact hard value use the bit order
$(i,i),(i,i+1),(i,i-1)$ for $i=0,\ldots,4$, starting at the
least significant bit. An optimal partition has masks
$28677,314,3776$. Write $U$ for the product of $B$ on these
three masks. The script also checks this optimum by taking the
least bit of each nonempty mask and minimizing over submasks
containing it, times the optimum for the remainder. Multiplying
each cost by $60^{4m}$ makes them integers with a common scaling
for any partition of a fixed mask, since the row and column
counts divide 60 when positive. We obtain
$$
                  T=T_f+\tfrac1{60}\ln(U^2/P^5).
$$

To reproduce all computations in this note, run within this
directory with Python 3, assertions enabled. Only the standard
library and the supplied integer log code are used.

~~~sh
python3 -B soft5.py
python3 -B sections5.py
python3 -B sections.py
~~~

