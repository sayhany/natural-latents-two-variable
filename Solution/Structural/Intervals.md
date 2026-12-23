# Which interval codes can improve on taking one coordinate?

Use the cyclic experiment of [Matchings](Matchings.md). Let $X$ be
uniform on $\mathbb Z/n$, $D$ an independent random shift, and
$Y=X+D$. We use $D$ also for its mass function. Logarithms are
natural. Write $T_X$ for the optimum with the label restricted to
a function of $X$ alone. In general $T\le T_X$.

* For a shift law decreasing with circular distance from the origin,
  a scalar dynamic program gives the exact $T_X$.
* The same optimum holds for a class of **two-coordinate** codes.
  On each diagonal $y-x=d$, each label must occupy an interval of
  fixed width, but the interval can slide as the diagonal changes.
  Its two coordinate positions have to move monotonically in
  opposite directions. The proof uses an entropy inequality for
  dependent shifts.
* For periodized Gaussian noise on a long continuous circle, we
  solve the one-coordinate optimization up to exponentially small
  error. This gives a finite-period effect from choosing an integer
  number of bins. The stochastic score has no such effect to any
  algebraic order.

These results do not assume that one-coordinate codes are optimal
among arbitrary partitions. That step would materially change the
inference for lower bounds on $C^*$.

## 1. The one-coordinate problem

Write $U_k$ for the uniform law on $0,\ldots,k-1$, independent of
the shift. Define
$$
 b_k=k\big[2H(D+U_k)-\ln k\big],\qquad
 v_0=0,\qquad v_m=\min_{1\le k\le m}(b_k+v_{m-k}).
$$
Then for $D$ symmetric decreasing on the circle,
$$
                 T_X=v_n/n-H(D).                              \tag{1}
$$
An optimizer is obtained by taking consecutive intervals of the
minimizing sizes. A translation of the noise law has no effect.

Indeed for any row block $A$ of size $k$, the contribution per
unit mass to the score is $2H(D+U_A)-\ln k-H(D)$, where $U_A$
is uniform on the block. This follows by expanding
$I(X;Y)+2H(G|Y)-H(G)$ for the label $G$. The convolution $D+U_k$
majorizes $D+U_A$. To see it, for each $l$ consider the sum
$\sum_{x\in A,y\in B}D(y-x)$ for an arbitrary $B$ of size $l$.
Simultaneous polarization toward a fixed generic point of the
circle makes this sum nondecreasing. In detail, use a reflection
$i\mapsto t-i$ with $t$ integral. In every two-element reflection
orbit put the larger indicator on the side containing the chosen
point, for both indicators. Two points on that same side are at
most as far apart as after reflecting one of them, by the cosine
formula. Sorting both pairs in the same order therefore gains a
nonnegative amount on their product of orbits. Fixed points
cause no change.

Choose the point at a small positive angle from 0, less than
half a grid step. Each change strictly decreases the sum of
distance ranks of the chosen elements. At termination both
sets are initial segments in the order $0,1,-1,2,-2,\ldots$,
since any inverted pair could be reflected into one another.
These segments are intervals. Maximizing over $B$ proves
majorization, and concavity of entropy gives the cost bound.
Intervals of arbitrary prescribed lengths summing to $n$ can
always be placed consecutively. This proves (1).

There is a continuous version on a circle of circumference $L$,
using uniform intervals $U_s$ of length $s$. Use differential
entropy $h$ for the noise and template distributions. For bounded
symmetric decreasing noise density $D_L$, one has
$$
 T_X(L)=\inf_{\sum s_j=L}
      \frac1L\sum_j s_j[2h(D_L+U_{s_j})-\ln s_j]-h(D_L) .       \tag{2}
$$
The infimum runs over finite lists of positive lengths. Here is
one discretization proof. Approximate a given finite row partition
in measure by a grid partition, assigning the most frequent label
in each bin. The binned joint law has displacement masses
proportional to the convolution of $D_L$ with a symmetric tent
evaluated on the grid. This convolution is symmetric decreasing,
by the layer cake formula and the intersection lengths of two
centered arcs as their centers separate. For an arc longer than
a half-circle one may equivalently use its complement and the
opposite center. Apply (1) with the same individual sizes and
pass to the limit. The consecutive intervals converge in measure,
and both scores converge by the bin approximation in
[Young, Section 1](Young.md). This proves (2).

## 2. An entropy triangle inequality

Let $p_i>0$, $1\le i\le m$, be an ordered probability vector, let
$I$ have this law, and put
$$
 \Delta_k(a)=H(U_k+a_I)-\ln k .
$$
If $a,b$ are nondecreasing integer lists with
$(a_m-a_1)+(b_m-b_1)\le n$, then on $\mathbb Z/n$
$$
          \Delta_k(a+b)\le \Delta_k(a)+\Delta_k(b).            \tag{3}
$$
No independence is required between the two shifts. The same
inequality holds for ordered shifts of uniform intervals on the
line or circle, with differential entropy.

Here is an exact formula behind (3). Extend the probabilities
periodically and put $a_{i+m}=a_i+n$. Use $p_{i:j}=\sum_{l=i}^j p_l$
with zero for an empty range, and $e(t)=-t\ln t$, $e(0)=0$.
For $i<j<i+m$ put
$$
 w_{ij}=e(p_{i:j-1})+e(p_{i+1:j})-e(p_{i+1:j-1})-e(p_{i:j}).
$$
By strict concavity these weights are positive. For any consecutive
range of at most $m$ indices, its entropy contribution $e$ of its
mass equals the sum of its individual contributions less all the
$w_{ij}$ on pairs in that range, by telescoping. At an output point
$z$, the lifted indices with $z-k<a_i\le z$ are such a consecutive
range. Integrate their contributions over one period (or count on
the grid), noting that a pair is seen for a total length
$(k-(a_j-a_i))_+$ after summing over period translates. This gives
$$
 \Delta_k(a)=H(p)-
 \frac1k\sum_{i=1}^m \sum_{j=i+1}^{i+m-1}w_{ij}(k-(a_j-a_i))_+ .
$$
This works also for $k=n$ or coincident shifts. Subtract the same
formula at constant shift, where $\Delta_k=0$. For each $i<j\le m$
the result contains a positive multiple of $\min(a_j-a_i,k)$
and a positive multiple of $-((a_j-a_i)-(n-k))_+$, the second
from the wrap around the origin. Each function is subadditive on
the nonnegative half-line. This proves (3). On the line omit
the wrap contributions. The same proof for a continuously
distributed index with bounded ordered shifts follows by
approximating the shifts by ordered simple functions. The output
densities converge in $L^1$, are uniformly bounded and have bounded
support, so their entropies converge.

For $0<k<n$, if both lists vary and the total spread exceeds
$\min(k,n-k)$ then (3) is strict by the pair $(1,m)$. Otherwise
it is equality. In particular an interval code using both
coordinates can tie a row code even when the shifts vary.

## 3. Application to hard blocks

Consider any partition with the following property for each
positive block. On every positive-probability diagonal $y-x=d$
it takes exactly $k$ edges, with $x$ in a translate of
$[0,k)$ by $-a(d)$, where $k$ can depend on the block.
On some ordered lift of the diagonals in an interval of length
$n$, both $a(d)$ and $b(d)=d-a(d)$ are nondecreasing.
Blockwise additive constants are harmless. Conditional on that
block the noise law is still $D$, the joint entropy is
$\ln k+H(D)$, and the two marginal entropies are
$$
      \ln k+\Delta_k(a),\qquad \ln k+\Delta_k(b).
$$
Here we used reflection invariance of the uniform interval up to
translation. By (3) their sum is at least $\ln k+H(U_k+D)$.
The block's cost per unit mass in the decomposition with
$\Psi=2H(D)$ is consequently at least $b_k/k-H(D)$.
Its mass is $k/n$ and the widths sum to $n$. Thus this entire
class has optimum $T_X$ for symmetric decreasing noise. The
argument also applies to the corresponding measurable circle
codes in (2).

For arbitrary shifts of support diameter less than a full period,
the two lists need not be ordered together. The pair weights
in the proof would then depend on three possibly different
orderings. Extending (3) to arbitrary joint shifts is an open
step in this approach. Even an affirmative answer leaves blocks
of varying section length and blocks with disconnected sections.


## 4. Equal bin widths for Gaussian smoothing

Let $\varphi$ be the standard Gaussian density, $N$ a random
variable with this density, and $U_s$ uniform on $[0,s]$. First
ignore wrap around. Put
$$
 w_s(y)=\int_0^s\varphi(y-x)\,dx,\quad
 f(s)=s[2h(N+U_s)-\ln s]
     =s\ln s-2\int_{\mathbb R} w_s\ln w_s,\quad u(s)=f(s)/s .
$$
Then $u$ has a unique minimizer $s_*>0$. For **every** $L>0$,
$$
            \inf_{\sum s_j=L}\ \sum_j f(s_j)
                    =\min_{k\ge1}\ k f(L/k).                 \tag{4}
$$
There are no local minima with unequal positive widths. This
is an exact optimization for row codes of the corrected strip
score in [Young](Young.md), restricted to intervals. Below we
relate it to the full circle row problem.

We prove a curvature property. Differentiation of the integral
is justified locally in $s>0$ by Gaussian decay and the quadratic
growth bound for the log of an interval probability. Translate
the variable of integration by $s$ after the first derivative.
Then
$$
 f''(s)=\frac{1-2g(s^2)}s,\qquad
 g(s^2)=s\int_{\mathbb R}
          \frac{\varphi(y)\varphi(y+s)}{w_s(y+s)}\,dy .
$$
Set $z=y+s/2$. For $v=s^2$ the resulting formula is
$$
 g(v)=\mathbb E_{Z\sim N(0,1)}[1/A(v,Z)],\quad
 A(v,z)=2\int_0^{1/2}
        e^{(1/4-t^2/2)v}\cosh(tz\sqrt v)\,dt .
$$
In particular $g$ decreases strictly from 1 to 0. We claim that
it is strictly convex as well.

For fixed $z$, abbreviate $r=|z|$ and use expectation over $t$
with weights proportional to the integrand of $A$. Its log
derivative in $v$ is
$$
 a=1/4-t^2/2 + \frac{rt}{2\sqrt v}\tanh(rt\sqrt v).
$$
It is positive and nonincreasing in $v$ since $\tanh(y)/y$
decreases. Thus $A''/A\le\mathbb E a^2$ and $A'/A=\mathbb E a$.
To prove strict convexity of $1/A$ it suffices to prove
$\mathbb E a^2<2(\mathbb E a)^2$.

If $r\le\sqrt2$ or $r\le\sqrt v$, then $1/8\le a\le 1/2$
by $\tanh y\le\min(y,1)$. For any random variable $B$ in
$[l,h]\subset(0,\infty)$,
$\mathbb E B^2/(\mathbb E B)^2\le(l+h)^2/(4lh)$ by averaging
$(B-l)(B-h)\le0$ and optimizing over its mean. This gives at
most $25/16$ here.

In the remaining case the density of $t$ is increasing. Indeed
$\tanh y\ge y/(1+y)$ for $y\ge0$ by the exponential series, and
$r^2>1+r\sqrt v/2$. These give a positive log derivative in $t$
for $t>0$. An increasing density for $x=2t$ on $[0,1]$ is a
mixture of uniforms on $[c,1]$ by layer cake. For each such
uniform $5\mathbb E x^4\le6\mathbb E x^2-1$, by summing powers
of $c$. Hence for the mixture and $m=\mathbb E x^2$,
$$
           \mathbb E x^4\le(6m-1)/5\le(9/5)m^2 .
$$
For $B=t\tanh(r\sqrt v\,t)$, the ratio $B/t^2$ decreases, and
both $B$ and $t^2$ increase. Consequently
$\mathbb E B^2/(\mathbb E B)^2\le\mathbb E t^4/(\mathbb E t^2)^2$:
the normalized variables have difference of mean zero, positive
then negative, and multiplying that difference by their increasing
sum gives nonpositive mean. Finally $1/4-t^2/2$ lies in
$[1/8,1/4]$ so has second-moment ratio at most $9/8$. The
triangle inequality in $L^2$ gives a ratio at most $9/5$ for
their positive linear combination $a$. This proves the convexity
claim.

Write $B(v)=1-2g(v)$. It is strictly increasing and concave.
Suppose unequal $0<s<t$ at a local minimum under the length
constraint. We need $f'(s)=f'(t)$, so the average of $B(x^2)$
under $dx/x$ between $s,t$ is zero. The chord joining its endpoint
values as a function of $x^2$ therefore has nonpositive average.
This chord is increasing, and the average argument is
$$
           \frac{t^2-s^2}{2\ln(t/s)}>st ,
$$
by $\sinh u>u$ for $u>0$. Evaluating the chord at $st$ gives
$tB(s^2)+sB(t^2)<0$, contradicting $f''(s)+f''(t)\ge0$.
For fixed finite list length, allow zeros with $f(0)=0$ by
continuity and minimize on the compact simplex. All remaining
widths must be equal. As $s\to0$ or $\infty$, $u(s)\to\infty$
by $h(N+U_s)\ge\max(h(N),\ln s)$. Hence the right minimum in
(4) exists. Finally $s f'(s)-f(s)$ decreases strictly and then
increases strictly, its derivative being $B(s^2)$. Since $u$
diverges at both ends it has exactly one stationary minimum,
and $u''(s_*)=f''(s_*)/s_*>0$.

## 5. Circle asymptotics

Let the noise density now be $\varphi_L$, the wrapped Gaussian.
It is symmetric decreasing. For example the Jacobi triple product
applied to the Fourier series
$L\varphi_L(x)=\sum_{m\in\mathbb Z}q^{m^2}e^{2\pi imx/L}$,
$q=e^{-2\pi^2/L^2}$, expresses it as a product of positive factors
$(1-q^{2j})(1+2q^{2j-1}\cos(2\pi x/L)+q^{4j-2})$ for $j\ge1$.

For $s\le L/2$, center the interval $U_s$ and the seam at
opposite points. The entropy loss in wrapping is bounded by
the entropy of the period index of $N+U_s$. This is
$O(e^{-c L^2})$ for some $c>0$, uniformly in these widths, by the
Gaussian tail bound and the geometric comparison for its absolute
value as in [Young](Young.md). The same applies to $h(N)$.
For $s>L/2$ the per-unit-length cost $2h(\varphi_L+U_s)-\ln s$
is at least $\ln s$ by conditioning on the noise. All other
widths have per-unit-length cost bounded below uniformly by
$\max(2h(\varphi_L)-\ln s,\ln s)$. Thus even one width above
$L/2$ gives a divergent mean cost as $L$ increases, whereas equal
widths near $s_*$ have bounded cost. Equations (2) and (4) give
$$
 T_X(L)=\min_{k\ge1}u(L/k)-h(N)+O(e^{-c L^2}).
$$
The minimizing integer is a floor or ceiling of $L/s_*$
by the monotonicity on each side of $s_*$. Taylor expansion gives
$$
  \boxed{\displaystyle T_X(L)=u(s_*)-h(N)+
     \frac{s_*^3 f''(s_*)}{2L^2}
       \operatorname{dist}(L/s_*,\mathbb Z)^2+O(L^{-3}).}       \tag{5}
$$
In particular the row score oscillates at order $L^{-2}$.
The stochastic score satisfies
$$
            \tau_L=\tau_0+O(e^{-c' L}),\qquad
                  \tau_0=3\ln(2/\sqrt3),\qquad c'>0 .          \tag{6}
$$
The upper bound follows by periodizing the Gaussian templates
as in [Young, Section 2](Young.md).

Here are details for the lower bound in (6). Set
$w(x)=\varphi(x)/C_{\varphi,\varphi}(x)
=(2/\sqrt3)(2\pi)^{-1/3}e^{-x^2/3}$, using the convolution of
powers defined there. Its line convolution norm
$L^{3/2}\to L^3$ is 1 by sharp Young, with equality on the
Gaussian powers. Write $w_L$ for its periodization and $\lambda$
for this norm on the circle, using length measure. We show
$\lambda\le 1+O(e^{-c' L})$. Test $w_L/\lambda$ against any
circle mixture of convolutions $C_L$, so
$\int C_L w_L/\lambda\le1$. Jensen in the stochastic formula gives
$$
 \tau_L\ge2h(\varphi_L)+3\mathbb E\ln w_L(N\bmod L)-3\ln\lambda
 \ge \tau_0-O(e^{-c L^2})-3\ln\lambda .
$$

It remains to prove the claimed norm bound. Assume $\lambda\ge1$
and $L\ge1$. The periodized kernel is positive semidefinite
by its Gaussian Fourier coefficients. By Cauchy–Schwarz for
its quadratic form, nonnegativity and compactness, a maximum
is realized by equal nonnegative inputs $u^2$, $\int u^3=1$.
For compactness one can take a weakly convergent subsequence
in the unit ball and note the convolutions converge uniformly
by smoothness and the common norm bound. Equality in Hölder
gives
$$
                 \lambda u=w_L*u^2 .
$$
Hence $u$ and $u'$ are bounded by a common absolute constant $M$
by Hölder and the uniform $L^3$ bounds on the kernel and its
derivative (sum the Gaussian tails on $[-L/2,L/2]$).
Choose a fixed $\delta>0$ and then $\epsilon>0$ so small that
$\epsilon\int_\mathbb R w(t)e^{\delta|t|}dt<1/2$. Let
$E=\{u\ge\epsilon\}$. It is nonempty by the equation at the
maximum of $u$. Its points are covered by a bounded number of
arcs of fixed radius, since disjoint arcs of radius
$\epsilon/(2M)$ centered at such points each consume a fixed
amount of $\int u^3$ for large $L$. Use a maximal disjoint
collection and double the radii. Thus there is an arc of length
at least $\eta L$ missing $E$, for a constant $\eta>0$ at all
large $L$.

Put $d(x)=\operatorname{dist}(x,E)$ in circular distance.
The maximum of $e^{\delta d}u$ is uniformly bounded. Indeed in
the equation multiply by $e^{\delta d(x)}$, use
$d(x)\le d(y)+\operatorname{dist}(x,y)$, and split at $y\in E$.
The first part is at most $M^2\int w(t)e^{\delta|t|}dt$ and the
other at most half that weighted maximum, since $u^2\le\epsilon u$
off $E$. Cut the circle at the middle of the empty arc. Throughout
a neighborhood of radius $\eta L/4$ of the cut, $u$ is exponentially
small. The term with no period shift in the maximizing quadratic
form is at most one by the line inequality and zero extension.
For the other terms, if either point is near the cut the input
product is exponentially small, and otherwise the wrapped kernel
terms are $O(e^{-c L^2})$. Area $L^2$ can be absorbed by decreasing
the exponential rate. This proves (6).

## 6. Reproducible numerical enclosures

With [gaussian.py](gaussian.py) and python-flint 0.9.0, real ball
arithmetic gives
$$
\begin{aligned}
 3.55907334052780775300475728
     &<s_*<3.55907334052780775300475730,\\
 2.00220266572299949233628
     &<\frac{u(s_*)-h(N)}{\tau_0}<2.00220266572299949233629,\\
 5.6936939320739774047441
     &<s_*^3 f''(s_*)/2<5.6936939320739774047442 .
\end{aligned}
$$
These are **row-code** constants. In particular the middle number
is an upper bound for the unrestricted long-circle Gaussian ratio.
The finite examples in [packing](packing/README.md) beat it.

For the quadrature proof, take $3\le s\le4$, $x\ge0$,
$w=\int_{-s/2}^{s/2}\varphi(x-t)\,dt$,
$a=\varphi(x-s/2)$, $b=\varphi(x+s/2)$. The three integrands
for the non-elementary parts of $f,f',f''$ are
$w\ln w,(a+b)(1+\ln w),ab/w$, multiplied after integration by
$-4,-2,-4$ respectively, by symmetry. For $x\ge15$,
$\varphi(x)\le w\le4\varphi(x-2)$ (integrate over $0\le t\le1$
for the lower bound), $|\ln w|\le x^2$ and $b\le w$.
The tail of each is below $10^{-31}$ by integrating
$10(1+x^2)\varphi(x-2)$, using integration by parts and
$\int_{13}^\infty\varphi\le\varphi(13)/13$.

On any complex disk of radius $1/4$ about a point in $[0,15]$,
write $z=v+iy$. Rotating the integrand for $w(z)$ by $e^{ivy}$
leaves all phases between $-1/2$ and $1/2$. Therefore
$$
 \cos(1/2)e^{y^2/2} w(v)\le |w(z)|\le e^{y^2/2},
 \qquad w(v)\ge (s/2)\varphi(|v|+s/2) .
$$
This gives a holomorphic log real on the real axis, with magnitude
below 160 (phase at most $|vy|+1/2$ in absolute value).
It also bounds $|ab/w|$ by 2, using the smaller endpoint Gaussian
in the denominator bound. All three integrands are bounded
by 210. Each Taylor series on a subinterval of radius $1/32$
is integrated through degree 35. Cauchy's coefficient estimate
gives the total remainder bound $15\cdot210\cdot 8^{-36}(8/7)$
used by the program. The sign of $sf'-f$ at the two endpoints
certifies the width by Section 4. Evaluating on their interval
then proves the other two inequalities. This is a computer-assisted
paper proof, separate from Lean.

