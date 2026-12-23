# Calibration and varying intervals in the Gaussian problem

We continue the strip problem in [Young](Young.md), with
standard Gaussian noise. We obtain a **scalar characterization**
for an enlarged class of two-coordinate blocks. We allow different
widths on every diagonal, even width zero. The main steps are an
entropy expansion by adjacent order statistics, a rearrangement
of the width function and an elimination of all but one sloping
part of its graph. The expansion and the calibration work for
arbitrary measurable blocks.

Use $d=y-x$, $\phi=\varphi$ and $F=\Phi$ for the standard normal
density and CDF, $G=1-F$, $e(s)=-s\ln s$ with $e(0)=0$. Write
$$
 d\mu=dx\,\phi(d)\,dd,\quad k(d)=|\{x:(x,x+d)\in A\}|,\quad
 m=\mu(A)=\mathbb E k(N),\quad N\sim N(0,1).
$$
Suppose $0<m<\infty$. Write $r(x),c(y)$ for the two marginal
densities of $\mu|_A$, each bounded by one. Put
$$
 \begin{aligned}
 H_A&=\int e(r)+\int e(c),\\
 \psi(d)&=e'(F(d))+e'(G(d))=-2-\ln(F(d)G(d)),\\
 P_A&=H_A-\int_A \psi(d)\,d\mu .
 \end{aligned}
$$
The last definition uses $\int_A|\psi|\,d\mu<\infty$, automatic
on a finite strip or for $k$ Lipschitz. Since $F(N)$ is uniform,
$\int\psi\phi=0$. By (2) of [Young](Young.md), the score of a
partition of a length-$L$ strip is
$$
     -h(N)+\frac1L\sum_A [m\ln m+2P_A].                      \tag{1}
$$
In particular if $u$ is a lower bound for $\ln m+2P_A/m$
over a class of blocks, then $u-h(N)$ is a lower bound for the
score of partitions using those blocks.

## 1. Why this calibration?

The identity
$$
 P_A=\int_A\ln\frac{F(d)G(d)}{M_x(x,y)M_y(x,y)}\,d\mu,
 \qquad M(x,y)=\mu(A\cap(-\infty,x]\times(-\infty,y])
                                                                    \tag{2}
$$
uses cumulative selected row and column masses. Indeed $M_x$ at a
selected point in row $x$ is distributed uniformly on $[0,r(x)]$
under the normalized row law. Integrating $e'(M_x)$ against the
row law before normalization gives $e(r(x))$. The column identity
is the same. As $M_x\le F(d), M_y\le G(d)$, this is a nonnegative
cost, also defined by the integral on the right when $H_A$ and
the price term are separately infinite. The argument works for
general continuous noise densities with the corresponding CDF.

The integrand vanishes for every coordinate downset. For an
alternative derivation consider the corner $x\le0,\ y\le b$.
Relative to $x\le0$ it loses length $(d-b)_+$ on diagonal $d$.
The change in $H_A$ equals
$\int_b^\infty[e(F(s))-e(G(s))]ds$. Its negative has second
derivative $\phi(b)\psi(b)$, and both it and its first derivative
vanish at $+\infty$. Thus the price is exactly the one making
this change equal to the change in the integrated price at
**all** $b$. This uniqueness applies to locally integrable
prices against $\phi$ with integrable first moment. Changes at
sets of measure zero are immaterial.

For a comparison with general functional inequalities, a blockwise
bound $\ln m+2P_A/m\ge u$ for all bounded blocks is equivalent to
$$
 \int_{\mathbb R^2}\left[\ln
 \frac{a(x)b(x+d)}{F(d)G(d)}\right]_+d\mu
 \ \le\ \frac32 e^{(1-u)/3}\left(\int a\int b\right)^{2/3} .   \tag{3}
$$
Here $a,b$ are arbitrary nonnegative integrable functions, with
the positive part zero at a zero argument of the log. To verify,
first take probability densities $a_0,b_0$. By the log score
variational formula,
$$
 \ln m+2P_A/m=4-3\ln m
       -2\sup_{a_0,b_0}\mathbb E_A\ln\frac{a_0(X)b_0(Y)}{F(d)G(d)} ,
$$
where the normalized block marginals attain the supremum. For
$Z=\frac23\ln(a_0 b_0/(FG))$, take the supremum over real $t$ of
$e^{1-t}\int_A(t+Z)d\mu$ to get $m\exp(\mathbb E_A Z)$. Maximizing
also over bounded $A$ turns the integral into that of the positive
part. Absorb $e^{3t/2}$ into $a_0 b_0$ to obtain (3).

## 2. An adjacency expansion

Let $d_1<\cdots<d_n$ be the order statistics of $n$ independent
noises. Put $A_d=\{x:(x,x+d)\in A\}$, and let
$U=\bigcup_i A_{d_i}$ and $V=\bigcup_i(A_{d_i}+d_i)$. Then
$$
 P_A=\sum_{n\ge2}\frac{\mathbb E
       [|U|+|V|-k(d_1)-k(d_n)]}{n(n-1)} .                     \tag{4}
$$
This holds without shape assumptions. Expand
$e(p)=\sum_{n\ge2}[1-(1-p)^n-p]/[n(n-1)]$ in each marginal.
The first two terms inside each bracket give the union length
after integration. The extreme order statistics have densities
$nG^{n-1}\phi,nF^{n-1}\phi$, and
$\sum_{n\ge2}v^{n-1}/(n-1)=-\ln(1-v)$, giving the stated price.
The integrals of the price parts converge by the assumed
integrability. The summands in (4) are nonnegative.

Call a block an **ordered band** if on almost all diagonals its
section is an interval $[l(d),v(d)]$, where
$l\le v$ and both endpoints are nonincreasing and 1-Lipschitz.
Null sets along the sections can be ignored. This permits empty
sections represented by zero width. At the two coordinates the
endpoints move in opposite directions. In particular $k=v-l$ is
1-Lipschitz. For $d<z$ set
$$
 K(d,z)=\frac{\phi(d)\phi(z)}{F(z)-F(d)},\qquad
 j(d,z)=z-d-[l(d)-v(z)]_+-[l(z)+z-v(d)-d]_+ .
$$
Union lengths telescope in (4). For $U$ the span is
$v(d_1)-l(d_n)$ less the gaps $[l(d_i)-v(d_{i+1})]_+$, and
for $V$ it is $v(d_n)+d_n-l(d_1)-d_1$ less the other gaps.
The formula even works with singleton intervals. So each
bracket is a sum of $j$ over consecutive pairs. Their intensity
is $n(n-1)\phi(d)\phi(z)(1-F(z)+F(d))^{n-2}$. As $j\ge0$,
summing in (4) gives
$$
                  P_A=\int_{d<z} K(d,z)j(d,z)\,dd\,dz.        \tag{5}
$$

In fact one can optimize the position for **any** prescribed
nonnegative 1-Lipschitz width $k$. Write
$P=\int_d^z (k')_+$ and $Q=\int_d^z (-k')_+$.
The allowed values of $-l'$ are between $(k')_+$ and
$1-(-k')_+$. Thus $P\le l(d)-l(z)\le z-d-Q$.
The two gaps in $j$ cannot both be positive, and each is at
most $[z-d-k(d)-P]_+$ since $k(d)+P=k(z)+Q$.
Equality in this bound for the **sum** of gaps holds simultaneously
for all pairs by choosing $-l'=(k')_+$. Hence at fixed width the
minimum in (5) uses
$$
 j_{\min}(d,z)=\min\left(z-d,\,
       \frac{k(d)+k(z)+\operatorname{TV}_{[d,z]}(k)}{2}\right).
                                                                    \tag{6}
$$
In particular the second argument is at least
$\max_{[d,z]} k$, with equality for a monotone width.

## 3. Rearranging the width

Let $k^\uparrow$ be the nondecreasing Gaussian rearrangement of $k$,
so $k^\uparrow(N)$ has the same law as $k(N)$. It is 1-Lipschitz
by the Gaussian isoperimetric inequality applied to sublevel sets.
Explicitly, for $u<v$ a $(v-u)$-neighborhood of $\{k\le u\}$
is contained in $\{k\le v\}$ up to the choice of open endpoints.
If the first set has Gaussian mass $p$ the second has mass at least
$F(F^{-1}(p)+v-u)$. This is precisely the Lipschitz bound on
the quantile rearrangement. In one dimension the neighborhood
inequality follows also by differentiating the masses of finite
unions of intervals as they expand. Their boundary density sums
to at least $I(p)=\phi(F^{-1}(p))$ by symmetry, concavity and
subadditivity of $I$. Approximation by compact sets and their
small open neighborhoods gives the general result.

**Claim.** At fixed law of the width, the minimum cost over
ordered bands is realized by $k^\uparrow$ and the positioning in
Section 2. By layer cake in (6) it suffices to maximize, for each
$s>0$ and prescribed Gaussian mass of $E=\{k\le s\}$, the integral
$$
          \int_{d<z,\ z-d>s,\ [d,z]\subset E}K(d,z)\,dd\,dz .
$$
Indeed the lower bound with $\max_{[d,z]}k$ uses the complement
of this event inside $z-d>s$. The components of the closed set $E$
with interior are disjoint intervals up to endpoints and account
for every nondegenerate interval in $E$. In quantiles $a=F(d)$,
$b=F(z)$ the weight is $da\,db/(b-a)$. For an interval component
of quantile length $p$, and a fixed $0<w=b-a<p$, the allowed
$a$ lie in a subinterval of length $p-w$ in $[0,1-w]$, subject to
$$
                     F^{-1}(a+w)-F^{-1}(a)>s.
$$
This last set consists of two equal end intervals, possibly the
whole range, since $(F^{-1})'$ is symmetric and increases away
from $1/2$. Its overlap with a given length is largest at an end.
So a component of mass $p$ contributes at most what $[0,p]$
would give. This upper bound equals
$$
 H_s(p)=\int_0^p b_s(F^{-1}(a))\,da,\qquad
 b_s(x)=-\ln\left(1-\frac{F(x-s)}{F(x)}\right) .
$$
It is convex in $p$, as log-concavity of $F$ makes $b_s$ increasing.
Consequently $\sum H_s(p_i)\le H_s(\sum p_i)\le H_s(\Pr(E))$,
since $H_s(0)=0$. The lower half-line attains this bound.
All integrals at $s>0$ are finite by Gaussian tails, for example
$F(x)-F(x-s)$ is bounded below using the minimum density on
$[x-s,x]$. This proves the claim. It gives the following exact
formula for the minimum in that claim, writing $k$ now for the
sorted width:
$$
                B(k)=\int\phi(x)\int_0^{k(x)}b_s(x)\,ds\,dx.   \tag{7}
$$
For constant $k=m$ it is $A(m)=\int e(F(x)-F(x-m))dx$, the
cost of a row or column interval of width $m$. More generally (5)
is bounded above by $\int K(d,z)(z-d)\,dd\,dz=\int h_2(F(x))dx$,
where $h_2(t)=e(t)+e(1-t)$. This follows by integrating over
$d<x<z$ and using quantiles, and supplies a common integrable
majorant in (5).

## 4. Only one slope-one segment can be necessary

At fixed $m>0$, the infimum of (7) over nondecreasing 1-Lipschitz
widths with mean $m$ is already obtained as the infimum over
the following three families:
$$
 k(x)=m,\quad k(x)=\min(r,(x-a)_+),\quad k(x)=\max(l,x-a),
 \qquad l\ge0,\quad 0<r\le\infty .                            \tag{8}
$$
The parameter $a$ is set by the mean. Here is the proof.

First approximate any such $k$ by profiles with finitely many
segments of slopes zero and one and constant tails. Use a fine
grid on an expanding compact interval, matching both endpoints
in each cell, and extend by constants. The means converge by the
linear growth bound. The costs converge by the common majorant
in (5) since for an increasing profile (6) uses $k(z)$.
One can either shift these profiles vertically, truncating below
at zero, or shrink all locations and heights by a common factor
tending to 1 to correct the means. For the vertical shift, any
fixed small upward or downward shift of $k$ changes the mean
strictly, which by convergence suffices.

Consider a slope-one segment traversing levels $[l,r]$, located
at $x=s+a$ for $l<s<r$. Translate it horizontally keeping the two
levels fixed and allowing the adjacent plateaus to adjust in length.
By layer cake its variable part in the mass and cost is
$$
 m_{l,r}(a)=\int_l^r G(s+a)\,ds,\qquad
 B_{l,r}(a)=\int_l^r\int_{s+a}^\infty\phi(x)b_s(x)\,dx\,ds.
$$
The derivative of cost with respect to this mass is the mean of
$b_s(s+a)$ over $s\in[l,r]$ with weights $\phi(s+a)$. This mean
is **strictly increasing** in $a$. At fixed $s>0$, $b_s(s+a)$
increases strictly in $a$ by strict log-concavity of $F$. At
fixed $a$ it decreases in $s$ as the numerator $F(a)$ is fixed.
The normalized weights shift toward smaller $s$ as $a$ increases
by their decreasing likelihood ratio. Differentiation under the
integral is justified by local domination with a constant times
$1+|\ln s|$ near zero. Since the mass decreases in $a$, cost is
strictly concave in this mass.

For any pair of adjacent such segments, hold all other segments
fixed and transfer mass between the two. The connected interval
of feasible positions ends with a collision (zero plateau length)
or a segment escaping to infinity. Indeed the two locations move
in opposite directions until one contacts a neighbor. At infinity
take the pointwise limiting profile. The mean and cost converge,
using bounded heights and (5). Either endpoint reduces the number
of segments of slope one. By concavity one endpoint is at least
as good as the starting profile. Iterating leaves at most one
slope-one segment, possibly capped both below and above.

Lastly let $k(x)=\min(r,\max(l,x-a))$ and fix $a$. Vary $l$ and
$r$ at fixed mean. Their contributions to the mass are separable
since $k=l+(x-a-l)_+-(x-a-r)_+$. They are separable also for (7)
by layer cake. Their respective cost derivatives per unit mass are
$$
        \mathbb E[b_l(N)\mid N<a+l],\qquad
        \mathbb E[b_r(N)\mid N>a+r] .
$$
Each is strictly decreasing in its own parameter. In either
conditional distribution, a quantile of $N$ moves by between zero
and the threshold increment as the threshold increases. For the
left tail differentiate $F(x)=v F(t)$ with $0<v<1$ to get
$dx/dt=(\phi/F)(t)/(\phi/F)(x)\le1$, and use reflection for the
right tail. The function $b_s(x)$ decreases when $s$ increases
and $x$ moves by between zero and the same increment. It suffices
to check the largest $x$, where $F(x-s)$ stays unchanged.
Both masses increase in their parameter. Thus both costs are
concave in their respective masses. The better endpoint of the
transfer has $l=0$, $r=\infty$ or $l=r$. Dominated convergence
at the endpoints follows as before, now with at most linear growth.
This proves (8).

### Scalar formulas

Put
$$
 L(p,q)=(1-p-q)\ln(1-p-q)-(1-p)\ln(1-p)-(1-q)\ln(1-q),
 \quad D_0=\int h_2(F(z))dz .
$$
By convention $0\ln0=0$. For an increasing profile, set
$f(x)=x-k(x)$. Swapping the integral over $d<z<f(x)$ with those
over $d,x$ gives
$$
 D_0-B(k)=\int L(F(z),\Pr(f(N)>z))\,dz.                       \tag{9}
$$
Indeed (6) has discount $[f(x)-d]_+$ and $f(x)\le x$. The
integral of $1/(1-u-v)$ over $[0,p]\times[0,q]$ is $L(p,q)$.
Let $M(x)=\phi(x)+xF(x)=\mathbb E(x-N)_+$ and
$R(a)=\int_{-\infty}^a h_2(F(z))dz$. Put
$D(m)=D_0-A(m)=\int L(F(z),G(z+m))dz$. Formula (9) gives

| Width | Mass | Discount $D_0-B$ |
|---|---|---|
| $m$ | $m$ | $D(m)$ |
| $\min(r,(x-a)_+)$ | $M(-a)-M(-a-r)$ | $R(a)+\int_a^\infty L(F(z),G(z+r))dz$ |
| $\max(l,x-a)$ | $l+M(-a-l)$ | $\int_{-\infty}^a L(F(z),G(z+l))dz$ |

The two nonconstant types are half-infinite limits of rectangular
constructions. In particular a blanket inequality $P_A\ge A(m)$
would be too strong, even for ordered bands. For $k=(x-a)_+$ and
large positive $a$ the cost is $R(-a)$, the mass $M(-a)$.
As $a\to\infty$,
$$
 \frac{R(-a)}{M(-a)}
     =\frac{a^2}{2}+\ln a+O(1),\qquad
 \frac{A(m)}{m}\ge h(N)-\ln m
     =\frac{a^2}{2}+2\ln a+O(1).
$$
For the first estimate use $M(-a)=\int_a^\infty G(x)\,dx$ and
$h_2(F(x))/G(x)=x^2/2+\ln x+O(1)$ by the Gaussian Mills bounds.
The excess $x-a$ under weights $G(x)$ has tail at most
$e^{-at}$ at $t\ge0$, by the density ratio for a shift $t$.
The second estimate follows by conditioning on the independent
uniform in $h(N+U_m)$ and $M(-a)\asymp\phi(a)/a^2$ (integrate
over $[a,a+1/a]$ for the lower bound). These examples need not
beat the **optimized** cost per unit mass in (1).


## 5. The sharp score for ordered bands

Let $u_*=\min_{s>0}(\ln s+2A(s)/s)$ as in
[Intervals, Sections 4 and 6](Intervals.md). Then
$$
 \boxed{\displaystyle m\ln m+2P_A\ \ge\ m u_*}                \tag{10}
$$
for **every ordered band**. Equality is attained by a row or
column interval of the optimal width. Consequently the infimum
over lengths and finite strip partitions into such bands is
exactly the one-coordinate value, with ratio to the stochastic
limit
$$
                    2.00220266572299949233628\ldots .
$$
Indeed a single strip of optimal width suffices for the infimum.
For lengths tending to infinity take equal row intervals with
width tending to this optimum. Equations (1) and (10) give the
reverse bound for the entire enlarged class, even with different
moving ends for every block. This is **not** a lower bound on
the unrestricted problem.

Here are the analytic and computer-assisted details of (10).
Use Sections 2–4. It is enough to prove $B(k)\ge g_*(m)$
where $g_*(m)=m(u_*-\ln m)/2$, for (8). Constant width follows
by definition. Write $u=2.28294>u_*$ and $g(m)=m(u-\ln m)/2$.
The indicated strict bound on $u_*$ follows from [Intervals](Intervals.md).
The infimum of $B$ at fixed mean is nondecreasing in that mean
by scaling the heights of a feasible $k$ downward in (7).
Since $g_*$ decreases after $4.5$, we only need $m\le4.5$.

For $m\le1$ take the position realizing (7) for a sorted width.
Subadditivity of the differential entropies of the normalized
block gives
$$
 \frac{P_A}{m}\ge -\ln m+2+
             \mathbb E_A\ln\frac{F(d)G(d)}{\phi(d)} .
$$
Here the joint entropy is $\ln m-\mathbb E_A\ln\phi(d)$.
For $x\ge0$ we have
$$
 \frac{G(x)}{\phi(x)}\ge \frac{2}{x+\sqrt{x^2+4}},\qquad
 2F(x)-1\ge \frac{x}{\sqrt{x^2+4}} .
$$
For the first inequality subtract $\phi(x)$ times the right side
from $G(x)$. The difference decreases to zero by differentiation.
For the second inequality the ratio of derivatives decreases from
above one to zero and the endpoints agree. Thus $FG/\phi$ is at
least $1/\sqrt{x^2+4}$ everywhere. Integration by parts gives
$\int(x^2-1)k(x)\phi(x)dx=\int x k'(x)\phi(x)dx\le\phi(0)$.
Jensen now gives
$\ln m+2P_A/m\ge4-\ln(5m+\phi(0))>u$.

### Checking the two remaining shapes on $1\le m\le4.5$

Run [bands.py](bands.py) with python-flint 0.9.0 and assertions
enabled. The program uses the following inequalities. All bounds
are on whole intervals, including their endpoints. Values denoted
by $A$ are used as lower bounds, $R$ and $A'$ as upper bounds.
In particular, by (7),
$$
        A'(s)=\int\phi(x)b_s(x)\,dx\ge\int\phi(x)F(x-s)\,dx
              =G(s/\sqrt2).
$$
This derivative is decreasing in $s$, so $A$ is concave.

**Upper cap** $\min(r,(x-a)_+)$. Put $b=a+r$. We have $a<0$,
$a\le b-m$, $a\le0.4-m$, hence
$$
     a\le M(0.4-m)-m,\qquad r-m=M(b)-M(a)\ge M(b)-M(b-m)=:\delta.
$$
The discount is at most $R(a)+D(r)$ by (9). Thus
$$
 B(k)\ge A(m)+\sqrt2[M(-m/\sqrt2)-M(-(m+\delta)/\sqrt2)]-R(a).
$$
The gain in brackets including the factor is the integral of
$G(s/\sqrt2)$ from $m$ to $m+\delta$. A nonnegative correction
to $A(m)$ suffices. Alternatively compare the whole expression
with $g(m)$. The program uses monotonicity in $m,\delta$ separately
for this integral, with $\delta$ bounded below at the lower
endpoints of $b,m$. For $b\ge8$ use the same bounds as in the
last range ending at 8, retaining only the global bound on $a$.
This includes $r=\infty$ by a limit.

For $b=-t\le-8$, $r\le m+0.1$, and
$$
 r-m\ge \tfrac14 F(-t-1/4)\ge\frac{\phi(t+1/4)}{4(t+2)},\qquad
 R(a)\le 2\phi(t+m).
$$
It suffices that
$$
 8(t+2)\exp\{-t(m-1/4)-m^2/2+1/32\}
       <\frac{\phi((m+0.1)/\sqrt2)}{1+(m+0.1)/\sqrt2}.
$$
The right side is a lower bound for $A'(r)$ by the Mills bound.
The displayed comparison is checked at $t=8,m=1$. The ratio of
left to right decreases separately in $t,m$ there and beyond by
logarithmic differentiation.

**Lower cap** $\max(l,x-a)$. Put $b=a+l$, so $l=m-M(-b)$,
$a=M(b)-m$. We can use any of these tests:

* The discount is at most $R(a)$, since $L(p,q)$ increases in
  each argument and $L(p,1-p)=h_2(p)$. This covers all $b\le0$
  with the single substitution $a\le M(0)-m$.
* $B(k)\ge A(l)$. Also if $b\le l/2$ symmetry of the integrand in
  $D(l)$ across $-l/2$ gives $B(k)\ge (D_0+A(l))/2$.
* Since $L(p,q)\ge pq$, the omitted part of the integral for $D(l)$
  is at least $F(a)M(-b)=F(a)(m-l)$. So $F(a)\ge A'(l)$ suffices
  by concavity of $A$. This and the direct $A(l)$ test extend
  from the last range ending at 8 to every $b\ge8$.
* Integrate the discount in the variable $x=z+l$ on $x\le b$.
  For $x<-4$ use $R(-4-l)$. On the rest bound each factor
  $F(x-l),G(x)$ above on subintervals of length $1/16$, taking
  the lower bound on $l$. The code checks that the sum of the
  two arguments of $L$ is less than one. Extending the last
  interval past $b$ is allowed since $L\ge0$.

For all tests the tangent at the midpoint of each mass range
bounds $g$ above, taking its larger endpoint value. Bisection
continues unless one of the tests succeeds. The three modes are
the lower cap with $b\le0$, the upper cap with $b\ge-8$, and
the remaining lower cap with $b\ge0$.

### Details of the scalar enclosures

For $x\ge3$ the Mills bound implies
$$
 h_2(F(x))\le G(x)(1-\ln G(x))
   \le\phi(x)\left[x/2+\frac{\ln(x+1)+2}{x}\right].
$$
Integrating gives
$R(-t)\le\phi(t)[1/2+(\ln(t+1)+2)/t^2]$ for $t\ge3$, using the
decrease of $(\ln(x+1)+2)/x^2$. For $0<t<3$ round down to the
nearest multiple of $1/128$ and integrate to 12, allowing
$10^{-25}$ for the tail. At $t\le0$ the integral on $[-12,12]$
plus $10^{-20}$ bounds $R(-t)$ above. The truncated integral alone
bounds $D_0$ below.

For $A$ round the width down to a multiple of $1/256$ and use
twice the integral in centered coordinates from 0 to 12, dropping
a nonnegative tail. For $A'$ round down to a multiple of $1/128$.
All uses have rounded width $s>0.4$. Thus
$F(x)-F(x-s)\ge0.4\phi(|x|+1)$, so $b_s(x)\le 2x^2$ for
$|x|\ge12$. Integration by parts bounds the two omitted tails of
$A'$ by $10^{-24}$. All quadratures use validated complex ball
integration with the analytic flag passed to each logarithm.
Arguments of logs are positive on the real integration intervals
and are entire before applying the logarithm. This completes the
computer-assisted proof of (10).

