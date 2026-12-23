# A sharp binary isoperimetric inequality for Gaussian noise

Here is a result about **unrestricted two-coordinate cuts**. It
removes the interval and ordered-motion hypotheses of
[Intervals](Intervals.md) for a binary entropy objective on the
line. The proof is analytic. The Gaussian estimate uses a simple
integral for the elasticity of the Gaussian isoperimetric profile.
We give the argument in detail since the choice of binary entropy
matters.

Write $\varphi,\Phi$ for the standard normal density and distribution
function, and $h_2(p)=-p\ln p-(1-p)\ln(1-p)$. On the plane use the
measure
$$
             d\mu=\varphi(y-x)\,dx\,dy .
$$
Its two marginals are Lebesgue measure. For any measurable set
$A$ of finite mass $m$, let
$$
 r_A(x)=\int\mathbf1_A(x,y)\varphi(y-x)\,dy,\qquad
 c_A(y)=\int\mathbf1_A(x,y)\varphi(y-x)\,dx .
$$

**Theorem.** One has
$$
 \boxed{\displaystyle
 \int_{\mathbb R}h_2(r_A)+\int_{\mathbb R}h_2(c_A)
 \ \ge\ B(m):=\int_{\mathbb R} h_2(\Phi(z)-\Phi(z-m))\,dz .
 }                                                            \tag{1}
$$
An interval of length $m$ on either coordinate realizes equality.
Thus allowing the cut to see both coordinates gives no advantage
in this problem. A direct implication for the original multi-label
problem appears in Section 6. The inequality need not hold with
$-p\ln p$ alone in place of $h_2$.

## 1. Rearrangement into nested intervals

It suffices to prove (1) on sets depending only on $|x|,|y|$
and decreasing in both of those variables. Here is a proof,
including the fixed-mass constraint.

First restrict to a centered finite square. Divide each axis there
into an odd number of equal intervals of width $\delta$. Let
$\mu_{ij}$ be the bin masses. They depend only on $|i-j|$ and
decrease with this distance, by convolution with the symmetric
tent. Use the selected mass fractions $l_{ij}\in[0,1]$ and
the corresponding conditional masses
$r_i=\sum_j\mu_{ij} l_{ij}/\delta$ and
$c_j=\sum_i\mu_{ij}l_{ij}/\delta$. The other side outside the
square has selection zero. We minimize the sum of the two binary
entropy integrals on this grid, at fixed selected mass.

Take affine majorants of the concave entropy at the current
masses, with arbitrarily small error if a mass is an endpoint.
Using negative slopes $u_i,v_j$ (the negatives of the affine
coefficients), the improvement problem for this bound is to
maximize $\sum\mu_{ij}l_{ij}(u_i+v_j)$ at total mass $m$.
The value is
$$
       \inf_t\left[tm+\sum_{ij}\mu_{ij}(u_i+v_j-t)_+\right]
$$
by taking the largest entries first, with ties split as needed.
For **every** $t$ the sum is increased weakly by sorting both
potentials decreasingly in the same center-out order
$0,1,-1,2,-2,\ldots$. Indeed
$(u+v-t)_+$ is supermodular, since its increment when $u$
increases is increasing in $v$. On finite lists write it as the
sum of one-coordinate terms and nonnegative multiples of products
of upper-level indicators, by telescoping mixed differences.
To handle the finite boundary put the lists on a much larger
cyclic grid, extend both by one sufficiently negative value,
and extend the kernel decreasingly with circular distance.
For fixed $t$ the extra entries contribute zero to the original
positive part. On the larger grid the one-coordinate terms are
invariant, and every product is maximized by the stated order
by the polarization proof in [Intervals, Section 1](Intervals.md).
The finite square occupies an initial segment in this order.
Thus the same sorted lists work for the infimum. The summed
intercepts of the majorants are invariant under their permutations.
Select entries in sorted order of $u_i+v_j$, breaking ties to
respect the two ranks, so the selected mask is a downset in the
two ranks, except possibly for a fractional last cell. The true
entropy cost is bounded above by this affine bound.

As the mesh tends to zero the original bin costs converge to the
integrals by $L^1$ approximation of $r_A,c_A$. Drop the possible
fractional cell, of mass $O(\delta^2)$. The sorted downsets
can be made decreasing in absolute coordinates by a change of
area tending to zero. For example split each pair of equidistant
bins into two radial subintervals of equal width on both sides,
assigning the two successive ranks to these two radial layers.
This only changes membership in pairs straddling a threshold,
first in each column and then in each row, with total changed
area $O(\delta)$ on a fixed square. The entropy costs change
by $o(1)$ by boundedness of the kernel, $L^1$ convergence of
the differences and uniform continuity of $h_2$ on $[0,1]$.
The masses converge to $m$. The function $B$ is continuous by
dominated convergence using Gaussian tails on bounded ranges of
$m$. Finally exhaust the plane by such squares. If the original
cost is finite use $h_2(r_{\rm truncated})\le h_2(r_A)+
(\ln 2)\mathbf1_{\{r_A>1/2\}}$, and similarly for $c_A$.
These majorants are integrable since $m<\infty$. Infinite cost
needs no proof.

## 2. A linear integral on downsets

Fold to the quadrant $x,y>0$ and use
$$
 \begin{aligned}
 K(x,y)&=\varphi(y-x)+\varphi(y+x),\\
 r=r(x,y)&=\int_0^y K(x,u)\,du=\Phi(y-x)-\Phi(-x-y),\\
 c=c(x,y)&=r(y,x),\\
 W(x,y)&=h_2'(r)+h_2'(c)=\ln\frac{(1-r)(1-c)}{rc}.
 \end{aligned}
$$
Each row or column of $K$ has integral 1. Write $t=\Phi(-x-y)$,
so $r+c=1-2t$ and $W>0$. For a downset $E$ in the quadrant
the original mass and cost are respectively
$$
               2\int_E K,\qquad 2\int_E K W .                \tag{2}
$$
Indeed integrate the first derivative in $y$ and the second
in $x$ separately. On bounded squares the log singularities
are integrable. For unbounded sets use monotone exhaustion on
the right, and the domination argument of Section 1 when the
cost is finite. With infinite cost the lower bound follows
directly, or by Fatou together with the bounded-square identity.

We record three properties to be proved in Sections 4–5.

* $W$ is strictly decreasing in each coordinate. At fixed $x>0$
  it runs from infinity to zero as $y$ increases.
* On each fixed level $W=\theta>0$ define
  $L=-r\,\partial_y W/K$ and $U=-(1-r)\,\partial_y W/K$.
  Along that level $L$ is increasing in $r$ and $U$ is decreasing
  in $r$. Both are positive.

Also $K$ is totally positive of order two. For $y'>y$ the ratio
$K(x,y')/K(x,y)$ increases with $x$, by the representation
$K=2\varphi(x)e^{-y^2/2}\cosh(xy)$. This gives stochastic order
also on restriction to any fixed interval and renormalization,
by the single crossing of the two densities.

## 3. Reduction to strips

**Plateaus.** In a step downset vary the height $s$ on a fixed
horizontal range $J$ of $x$ coordinates. As a function of its
mass contribution, the cost contribution on this range is concave.
Its derivative at finite positive $s$ is
$$
                  \frac{\int_J K(x,s) W(x,s)\,dx}
                       {\int_J K(x,s)\,dx} .
$$
It decreases with $s$ by the coordinate monotonicity of $W$ and
the stochastic order just proved. This argument applies also on
an unbounded range $J$, since the Gaussian tails and the
logarithmic singularity at zero allow the differentiation.
Use limits for endpoint values.

Thus if two adjacent plateaus have distinct finite positive
heights, vary their two masses reciprocally and move to an
endpoint of the allowed interval without increasing the cost.
The heights remain ordered. At an endpoint some plateau
disappears into a neighbor, reaches zero or reaches infinity.
The number of distinct finite positive heights decreases.
Starting with a bounded step downset as obtained in Section 1
leaves at most one finite positive height. The shape is now
a rectangle, a strip, or a full strip of width $a$ followed
by a plateau of finite height on $[a,b]$. In the last case
with $0<a<b<\infty$, treat the two column heights $b,a$ in
the same way. The endpoints are equality, the lower height
zero or the upper height infinite. This leaves only rectangles
$[0,a]\times[0,b]$, unions $\{x\le a\text{ or }y\le b\}$
and strips. All operations preserve mass. The unbounded limiting
sets here have finite cost by the Gaussian tails.

**Rectangles.** Let $0<a\le b<\infty$, and write
$\theta_0=W(a,b)$. At fixed rectangle mass, increase $b$ and
decrease $a$ until the limiting strip. The derivative of cost
per unit added mass at $y=b$ is the mean of $W(b,u)$ for
$0<u<a$ under $K(b,u)du$, normalized. The counterpart per
unit removed mass at $x=a$ is the mean of $W(a,v)$ for
$0<v<b$ under $K(a,v)dv$, normalized. We show the second
random variable dominates the first in stochastic order.

For fixed $x$ let $y_\theta(x)$ solve $W(x,y)=\theta$, and put
$R_x(\theta)=r(x,y_\theta(x))$. Then $R_a\ge R_b$ since $W$
decreases in both coordinates and $r$ increases in $y$ and
decreases in $x$. Implicit differentiation gives
$$
             \partial_\theta\ln R_x=-1/L .
$$
Consequently $R_a(\theta)/R_a(\theta_0)\ge
R_b(\theta)/R_b(\theta_0)$ for every $\theta\ge\theta_0$,
by monotonicity of $L$ along the level. These are exactly
the two survival probabilities in the asserted order.
Thus the cost cannot increase. The limiting width is $m/2$
in the quadrant. The mass and cost converge by Gaussian
tails, for instance by bounding the contribution of the two
horizontal ends using the bounded width.

**Unions of strips.** For the same $a,b$, instead shrink $a$
to zero at fixed mass while increasing $b$. The two derivative
means now run over $u>a$ and $v>b$. Use
$$
             \partial_\theta\ln(1-R_x)=1/U .
$$
As $U$ decreases with $r$, integrating from $\theta_0$ down to
$\theta<\theta_0$ gives
$$
 \frac{1-R_a(\theta)}{1-R_a(\theta_0)}
 \le\frac{1-R_b(\theta)}{1-R_b(\theta_0)}.
$$
These are the probabilities of lying below $\theta$.
This again gives the required comparison, down to a strip.
In either argument the fixed-mass curve exists by continuity
and strict monotonicity of mass in either intercept. Supplied
with the level properties, this proves (1).


## 4. A Gaussian profile estimate

Put $J(p)=\varphi(\Phi^{-1}p)$ for $0<p<1$, and define
$f(p(1-p))=J(p)$ by symmetry. On $0<z\le 1/4$ the elasticity
$e(z)=zf'(z)/f(z)$ satisfies
$$
                  0<e\le1,\qquad
              0\le -z e'(z)\le e(z)(1-e(z)).                 \tag{3}
$$
All endpoint derivatives can be taken from the left. To see
this write $p=\Phi(-\sqrt{2v})$, $v\ge0$. The product $z$ is
$$
       z(v)=\frac1\pi\int_0^1
                \frac{e^{-v(1+s^2)}}{1+s^2}\,ds .
$$
Check the derivative by substituting $s\sqrt{2v}$ in the
Gaussian integral, and use the value at zero. Now $f(z(v))$
is proportional to $e^{-v}$, and
$$
              e=-z/z'=\mathbb E\frac1{1+s^2}
$$
where the density on $[0,1]$ is proportional to $e^{-vs^2}$.
The $v$ derivative of $e$ is the covariance of
$s^2/(1+s^2)$ and $s^2$. This lies between zero and $1-e$
by monotonicity and $0\le s^2\le1$. Using $z/z'=-e$ proves (3).

## 5. Monotonicity along the levels

Fix $k=e^\theta>1$ and let $r$ vary along $W=\theta$.
For this section abbreviate
$$
 \begin{gathered}
 h=1+(k-1)r,\quad c=(1-r)/h,\quad
 t=(k-1)r(1-r)/(2h),\\
 T=t(1-t),\qquad V=(t+c)(t+r)=T+2t/(k-1),\qquad
 \lambda=V/T>1,\\
 \kappa=\frac{\varphi(y-x)-\varphi(y+x)}
                {\varphi(y-x)+\varphi(y+x)}
       =\frac{f(V)-f(T)}{f(V)+f(T)},\qquad
 D=\frac{r(1-r)}{c(1-c)}=h^2/k .
 \end{gathered}
$$
Indeed $r+t=\Phi(y-x)$, $c+t=1-\Phi(y-x)$. In particular
$V\le1/4$, $0<t<1/2$. Since $\partial_y r=K$ and
$\partial_y c=-\kappa K$, the quantities of Section 2 are
$$
             L=\frac{1-D\kappa}{1-r},\qquad
             U=\frac{1-D\kappa}{r}.                           \tag{4}
$$

**The comparison profile.** If $f(z)$ were $z$, the ratio
$\kappa$ would be
$$
          \kappa_0=(\lambda-1)/(\lambda+1)
                         =1/[k-(k-1)t].
$$
In fact $0<\kappa\le\kappa_0$ by (3). Put
$L_0=(1-D\kappa_0)/(1-r)$. It is positive and increasing on
$0<r<1$. Its initial value is $1-1/k^2$ and direct
differentiation gives
$$
 L_0'=
 \frac{(k-1)^2[(k-1)^2((k-2)r^2+4r)+4k-2]}
      {k[(k-1)^2r^2+(k^2-1)r+2k]^2}>0 .
$$
This already proves $W$ strictly decreasing in $y$, and by
symmetry in $x$. At fixed $x>0$ its limit as $y\downarrow0$ is
infinite. As $y\to\infty$, $t/\Phi(x-y)\to0$ by the Gaussian
density ratio under a shift of $2x$, so $r\to1$ and
$c/(1-r)\to1$, giving $W\to0$.

**The correction to $L_0$.** We give details to track behavior
when either tail is very small. Regard $T,V,\lambda,\kappa$
as functions of $t$ with $k$ fixed. Let $a(z)=1-e(z)$ and
$$
       B=\int_T^V a(z)\,\frac{dz}z,\qquad
       H=\kappa_0-\kappa
          =\frac{2\lambda(e^B-1)}{(\lambda+1)(\lambda+e^B)}>0 .
$$
In this section $H$ is a scalar difference. We show
$$
      -\partial_t\ln\lambda\le\partial_t\ln H\le1/t .          \tag{5}
$$
Both endpoints of the integral increase with $t$, and
$tT'/T=1-t^2/T$, $tV'/V=1-t^2/V$. Thus $B'\ge0$ by
monotonicity of $a$. Its upper estimate is
$$
    tB'\le a(V)(1-T/V)\le1-e^{-B}.
$$
For the first inequality use $a(T)\ge a(V)T/V$ from (3).
For the second use the full inequality $za'(z)\le a(z)(1-a(z))$
to get
$$
 a(z)\ge \frac{a(V)z}{(1-a(V))V+a(V)z}\qquad(T\le z\le V)
$$
by integrating the log odds. Integration proves the estimate
on $B$. In $\ln H$ the coefficient of $dB$ is positive and
at most $1/(1-e^{-B})$, and that of $d\ln\lambda$ is
$1/(\lambda+1)-\lambda/(\lambda+e^B)\in[-1,0]$, as
$e^B\le\lambda$. This proves (5).

We have
$$
 \partial_r\ln t=\frac1{hr}-\frac1{1-r},\qquad
 \partial_t\ln\lambda=\frac{1-1/\lambda}{1-t}\le 2.
$$
Where $t$ decreases in $r$, (5) implies that $H/(1-r)$
increases. Where $t$ increases, its derivative in $r$ is at most
$(k-1)/(2h^2)$, so by (5)
$\partial_r\ln H\ge -(k-1)/h^2$. This is covered by
$\partial_r\ln D=2(k-1)/h$. Therefore $DH/(1-r)$ increases
everywhere. Adding to $L_0$ proves the required monotonicity
of $L$.

**The upper tail.** To show $U$ decreasing, (4) reduces the
claim to
$$
              D\kappa(2/h-1)-rD\,\partial_r\kappa\le1 .       \tag{6}
$$
Write $P=\ln(f(V)/f(T))=\int_T^V e(z)\,dz/z$. Then
$\kappa=\tanh(P/2)$ and
$$
       -1\le t\,\partial_t P
        =e(V)(1-t^2/V)-e(T)(1-t^2/T)
        \le e(V)\frac{t}{1-t}(1-1/\lambda)
        \le P\,\frac{t}{1-t}.
$$
The last step uses monotonicity of $e$ and
$1-1/\lambda\le\ln\lambda$. Where $t$ increases in $r$,
one has $0\le r\partial_r\ln t\le1$ and $h\le\sqrt k$, hence
$D\le1$. Thus $-r\partial_r\kappa\le(1-\kappa^2)/2\le1-\kappa$,
proving (6). Where $t$ decreases in $r$, use
$t\partial_t\ln\kappa=t\partial_t P/\sinh P\le t/(1-t)$.
Consequently
$$
  -r\partial_r\ln\kappa
    \le\left(\frac{r}{1-r}-\frac1h\right)\frac{t}{1-t}
    \le \frac{h-1}{h},
$$
since $t=(h-1)(1-r)/(2h)$ and $t<1/2$. The left side of
(6) is then at most $D\kappa/h\le1$ by positivity of $L$.
This proves the claim for $U$ and completes the analytic proof.


## 6. A bound for arbitrary deterministic Gaussian strip partitions

For the long-circle limit of [Young](Young.md) it follows that
$$
 \boxed{\displaystyle
 T_\infty(\varphi)\ \ge\ \inf_{s>0}
 \left[\ln s+\frac{B(s)}s-h(N)\right],
 \qquad N\sim\varphi .}                                       \tag{7}
$$
In particular, combining with the upper bound in
[Intervals, Section 6](Intervals.md), we have the rigorous window
$$
 1.91224947065<
 \frac{T_\infty(\varphi)}{\tau_\infty(\varphi)}
 <2.00220266573 .
$$
The lower number is for unrestricted partitions and is **specific
to the Gaussian limit**. It is weaker as a universal lower bound
than the direct finite [packing calculation](packing/README.md).

To prove (7) use the corrected strip of length $L$. Regard each
block as a subset of the whole plane, empty outside the strip.
Let $r_i,c_i,m_i$ be its two conditional masses and total mass
as in (1). Write $e(p)=-p\ln p$, $d(p)=e(p)-e(1-p)$.
The deterministic score of [Young, equation (2)](Young.md)
satisfies
$$
     L S_L=\sum_i\left[m_i\ln m_i-m_i h(N)
                        +2\int e(r_i)+2\int e(c_i)\right] .
$$
This follows by expanding the component entropies; the joint
density in each block is $\varphi(y-x)/m_i$.
For a probability vector $(p_i)$, $\sum_i d(p_i)\ge0$.
Indeed $d$ is concave nonnegative on $[0,1/2]$, vanishes at
zero and is antisymmetric about $1/2$. If one entry exceeds
$1/2$, the others have sum below $1/2$ and the result follows
by subadditivity there. Thus $2\sum e(r_i)\ge\sum h_2(r_i)$.
On the other side include the missing probability
$1-w(y)$ where $w(y)=\Phi(y)-\Phi(y-L)$, giving
$2\sum e(c_i)\ge\sum h_2(c_i)+d(w(y))$.
The integral of $|d(w)|$ is bounded by $B(L)=O(1)$ as
$L\to\infty$. Indeed on the left half of the line split at
$L/2$, either $w$ or $1-w$ is at most $2\Phi(-|y|)$,
and the right half is its reflection. Gaussian tails give a
common integrable envelope for the binary entropies in these
coordinates. Now apply (1), divide by $L=\sum m_i$ and pass to
the limit by [Young, equation (3)](Young.md).

Here is a verification of the scalar constant. Write
$\tau_0=3\ln(2/\sqrt3)$. The program [cutcost.py](cutcost.py)
uses python-flint 0.9.0 to enclose the **right side of (7)**
divided by $\tau_0$ in $(1.91224947065,1.91224947066)$.
For $s\le1/4$ use $w_s(y)=\Phi(y)-\Phi(y-s)$, the bound
$\int e(w_s)\ge s[h(N)-\ln s]$ by conditioning on the
uniform summand, and $e(1-w_s)\ge w_s(1-w_s)$ with
$w_s\le s/\sqrt{2\pi}$. For $s\ge10$ use $B(s)\ge0$.
On the remaining interval $B$ is concave. Indeed
$$
  B'(s)=\int\varphi(x) h_2'(\Phi(x+s)-\Phi(x))\,dx
$$
is decreasing by concavity of $h_2$, with differentiation
justified as in [Intervals](Intervals.md) and the added log
bounded on compact positive width ranges. On each of 54
subintervals the chord lower bound for $B$ exceeds the tangent
at the midpoint to $s[h(N)+1.91224947065\,\tau_0-\ln s]$.
For these lower bounds the program integrates in centered
coordinates only on $[0,12]$, doubling by symmetry. It uses
validated complex integration with the analytic flag on both
logs; their arguments are entire and positive on the real
interval. For the matching upper estimate at width $2.6042955$
the omitted tail is below $10^{-18}$. This follows from the
bound $10(1+x^2)\varphi(x-2)$ for the integrand at $x\ge12$,
as in [Intervals, Section 6](Intervals.md), and the Gaussian
tail integral by parts.

The analytic loss in passing from (1) to (7) is the nonnegative
sum of $d(p_i)$, together with the possibility that different
minimizing cuts cannot form a partition. For a row interval of
length $s$, the full cost instead uses $2\int e(w_s)$ in place
of $B(s)$. These two integrals need not agree at finite $s$.

