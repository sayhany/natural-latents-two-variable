# The information in two competing clocks

These paper proofs complement [the exact one-sided law](FirstClock.md).
Here the parameters are **second moments**, so they add directly over
pairs, including when the observation has already been conditioned on
one endpoint. The curve for a single pair is sharp. Simultaneous
sharpness for a whole channel is a separate issue.

## 1. Moment bound for an exponential race

Take a finite input $Y$ with law $P$, posterior vector $r(Y)$ and
positive prior $u=\mathbb E r$. Use independent rate-one exponential
clocks $E_i$ independent of $Y$, with winner $A$ minimizing
$E_i/r_i$. Omit zero rates. Define
$$
 m_i=\|r_i\|_{L^2(P)},\quad
 c_{ij}=\frac{\mathbb E r_i r_j}{m_i m_j},\quad
 Q=(\sum m_i)^2,\quad
 L_{ij}=u_i I(Y;E_j\mid E_i,A=i).
$$
Thus $\ln Q$ is Sibson information of order two. Write
$\sigma=\pi/\sqrt{12}$. There is an explicit concave function
$K$ on $[0,1]$, defined below, for which
$$
 \boxed{\displaystyle
 L_{ij}+L_{ji}\le 2m_i m_j K(c_{ij}),\qquad
 K(c)\le\min(c,\sigma\sqrt{1-c^2}).}                         \tag{1}
$$
At fixed $c$ the first bound is a supremum, even with just
one additional label.

Put $d(u)=1-\sum u_i^2$. The following estimates apply to the
specific representation by shared clocks, so can be averaged over
both sides in the latent problem.
$$
 \begin{split}
 H(A|E)&\le\sum_i u_i\ln(m_i/u_i)^2
              +\sum_{i\ne j}m_i m_j K(c_{ij})\\
 &\le\ln Q+\frac{\pi}{\sqrt6}
            \sqrt{(Q-1)(Q-\sum_i m_i^2)}\\
 &\le\ln Q+\frac{\pi}{\sqrt6}
            \sqrt{(Q-1)(Q-1+d(u))}.
 \end{split}                                                   \tag{2}
$$
One can also apply Jensen to $K$ with weights $m_i m_j$ on distinct
ordered pairs and argument $(1-\sum m_i^2)/(Q-\sum m_i^2)$, omitting
the pair sum when there is only one label.

Indeed $H(A|E)=I(Y;A,E)$ by independence and the winner rule.
Given $Y,A=i$, the law of $E_i$ is exponential of mean $r_i$.
For predicting this clock given just $A=i$, use an exponential of
mean $m_i^2/u_i$, the conditional mean. This bounds
$I(Y;A,E_A)$ by
$$
 \mathbb E\ln(r_A/u_A)+\mathbb E\ln(m_A^2/(u_A r_A))
   =2\sum_i u_i\ln(m_i/u_i).
$$
The remaining clocks are independent given $Y,E_i,A=i$ so summing
the individual information upper bounds the joint information.
Finally $\sum_{i\ne j}m_i m_j(1-c_{ij})=Q-1$. Apply Cauchy–Schwarz
to (1) with $1+c\le2$ and Jensen to the log term.

## 2. The infinitesimal channel

For a nonnegative finitely supported random variable $W$, write
$$
 J(W)=\int_0^\infty -P(W\le t)\ln P(W\le t)\,dt .
$$
If $D$ is independent rate-one exponential,
$$
 I(W;sW+D)\le sJ(W),\qquad
 \lim_{s\downarrow0}s^{-1}I(W;sW+D)=J(W).                     \tag{3}
$$
For the limit, the density of $sW+D$ at $st$ is
$f_s(st)=\mathbb E[e^{-s(t-W)}\mathbf1_{W\le t}]$.
Compute the information from the log density ratio. On
$[0,s\max W]$ substitute $st$, divide by $s$ and pass to the
limit, using boundedness of $f\ln f$ on $[0,1]$. On the remaining
tail the contribution is the tail probability times the divergence
from the exponentially tilted law of $W$ to its original law,
$O(s^2)$. For the upper bound take $n$ independent copies of
$(s/n)W+D$ conditional on $W$. Multiplying their minimum by $n$
recovers the channel at $s$. Use conditional independence and let
$n$ tend to infinity. Also $J$ is concave in the law of $W$ and
homogeneous under positive scaling of its values.

Given $A=i,E_i=s$ the clock $E_j$ has this shifted law with
$W=r_j/r_i$. Indeed the other clocks have survived until their
respective thresholds and the excesses are independent unit
exponentials. The joint measure of $Y=y,A=i,E_i\in ds$ is
$P(y)e^{-s/r_i(y)}ds$ for $r_i(y)>0$. Apply (3) and average the
laws with the extra factor $s$. The integrated weights are
$P(y)r_i(y)^2=m_i^2 p(y)$, where $p$ is a probability law. Thus
by concavity
$$
 L_{ij}\le m_i m_j J_p(w),\qquad
 p=\frac{Pr_i^2}{m_i^2},\quad q=\frac{Pr_j^2}{m_j^2},
 \quad w=\sqrt{q/p}.                                           \tag{4}
$$
Use $w$ only where $p>0$, and analogously $1/w$ on $\{q>0\}$.
Now $c=\sum\sqrt{pq}=c_{ij}$.

## 3. Exact variational solution

We seek the maximum of
$J_*=(J_p(w)+J_q(1/w))/2$ at given $c$. Arrange the atoms in
order of increasing $w$ from zero to infinity. Draw the polygonal
path from $(U,V)=(0,1)$ to $(1,0)$ with increments $(p,-q)$.
Along its segments use the length element
$ds=\sqrt{dU(-dV)}$ (zero on horizontal or vertical pieces).
Then
$$
 c=\int ds,\qquad J_*=\int (1+\ln\sqrt{UV})\,ds .               \tag{5}
$$
Indeed $J_p(w)=\int_0^1 w(U)(1+\ln U)dU$ by integrating
$d(U\ln U)$ on each quantile interval. Similarly integrate the
reverse quantile, using $ds=w\,dU=-dV/w$. This proves $J_*\le c$.

For $a>0$, define $F(z)=z e^z$ on the positive half-line, and put
$$
 \begin{split}
 C(a)&=2e^{-a}\max_{B\ge0}\left\{a F(B)-
                 \int_0^B\sqrt{F(B)^2-F(z)^2}\,dz\right\},\\
 K(c)&=\inf_{a>0}\{C(a)+(1-a)c\}.
 \end{split}                                                   \tag{6}
$$
We claim $C(a)=\sup[J_*+(a-1)c]$ and $K(c)=\sup J_*$
at fixed $c$. In particular $K$ is concave.

On the interior of the quadrant write
$x=\tfrac12\ln(U/V)$ and $z=a+\ln\sqrt{UV}$. Then $x$ increases,
$|z'|\le1$, and $z\le a-|x|$. Discard the nonpositive contributions
to $J_*+(a-1)c$, and set negative $z$ to zero on $[-a,a]$.
The resulting integral is
$e^{-a}\int_{-a}^a F(z)\sqrt{1-z'^2}\,dx$.
If $B=\max z$ and $R=F(B)$, Cauchy–Schwarz gives
$$
 F(z)\sqrt{1-z'^2}\le R-|z'|\sqrt{R^2-F(z)^2}.
$$
The path must rise from zero to $B$ and return, giving (6).

To see exactness, the unique maximizing $B$ is determined by
$$
        a=\int_0^B\frac{dz}{\sqrt{1-(F(z)/F(B))^2}}.           \tag{7}
$$
The derivative of the braced objective in (6) with respect to $R$
is $a$ minus this integral, by differentiation with an integrable
square-root singularity. Its right-hand side in (7) is continuous,
strictly increasing from zero to infinity. In detail, set
$t=F(z)/R$ to write the integral as
$\int_0^1 [z/(1+z)]\,dt/(t\sqrt{1-t^2})$ with
$z=F^{-1}(Rt)$, and use monotonicity, local domination and the
lower bound $B$. For this $B$ follow the equality solution from
$z(-a)=0$ with $z'=\sqrt{1-(F(z)/R)^2}$ up to $z(0)=B$, and reflect
on $[0,a]$. It gives $U=e^{z-a+x}, V=e^{z-a-x}$, with initial
horizontal and final vertical segments to reach the prescribed
endpoints in (5). On the open arc
$$
 w=\sqrt{-dV/dU}=e^{-x}\sqrt{(1-z')/(1+z')},\qquad
 (\ln w)'=1/z>0,
$$
using $z''=-F F'/R^2$. Thus chords in order give valid discrete
laws, and piecewise linear approximation gives convergence of both
integrals in (5) (the curved part has $U,V\ge e^{-2a}$).
The cosine of the arc varies continuously with $a$ by (7) and
the integral formula, or by continuous dependence of the smooth
equation for $z''$. It tends to zero at zero since
$ds=e^{z-a}\sqrt{1-z'^2}\,dx\le dx$. It tends to one at infinity
by $C(a)\ge a-1$ from identical laws and $J_*\le c$.
Every interior $c$ is therefore realized in the limit. To keep
the cosine exact when approximating, one can mix on new atoms
with identical laws or with mutually singular laws, as needed,
by a mixing probability tending to zero. Continuity here follows
from the integral defining $J$, truncating tails using
$-F_0\ln F_0\le 1-F_0$ for a distribution function $F_0$ and
$\mathbb E w^2\le1$ in either direction. This proves equality
for interior $c$. At zero use $C(a)\le a$ as $a\downarrow0$.
At one use the next bound as $a\to\infty$.

## 4. A sharp simple bound

We prove
$$
              C(1+x)\le\sqrt{x^2+\sigma^2}\qquad (x\ge0).     \tag{8}
$$
Minimizing the resulting bound in (6) proves (1). We give the
estimates in some detail since the coefficient in (8) is tight.

Integration by parts gives
$$
 \frac1R\int_0^B\sqrt{R^2-F(z)^2}\,dz
        =\mathbb E F^{-1}(R D)
$$
where $D$ has density $t/\sqrt{1-t^2}$ on $0<t<1$. Its log mean
is $\ln 2-1$ and log variance is $v=1-\pi^2/12\in(.177,.178)$,
by two derivatives of
$\mathbb E D^s=\tfrac12\mathrm B(1+s/2,1/2)$ at zero
(or the digamma and trigamma recurrences and duplication formula).
Let $\xi=\ln D+1-\ln 2$, $y=\ln(2R)-1$ and
$z=h(y)=F^{-1}(e^y)$, so
$h'=z/(1+z)$ and $h''=z/(1+z)^3$. Then
$$
 C(1+x)=\sup_{z>0} z e^{z-x}\{1+x-\mathbb E h(y+\xi)\}.
$$
Jensen gives $\mathbb E h(y+\xi)\ge z$. When $z\ge3$ we have more,
$$
 \mathbb E h(y+\xi)\ge z+d(z),\qquad
 d(z)=\frac v2(1-z^{-2})\frac{z+.31}{(1+z+.31)^3}.             \tag{9}
$$
Indeed on $\xi\ge-z$, throughout the Taylor segment the value
of $h$ is at least $F^{-1}(z)>1$ and at most $z+.31$.
Use the resulting uniform lower bound on $h''$ there, keeping
just the tangent elsewhere. The lost second moment is at most
$.55(z^2+z+.5)e^{-2z}\le v/z^2$. The first inequality follows
by integrating $P(\xi<-t)\le .55 e^{-2t}$ for $t\ge0$, and the
second follows at $3$ from $e^6>400$ and then by monotonicity
after multiplying by $z^2$.

The crude maximum of $z e^{z-x}(1+x-z)$ is at $z=x+b$, where
$x=1/b-1-b$ and $0<b<.62$. Call its value
$V=(1-b)^2 e^b/b$. Then
$$
 0\le V-x=b-(x+b)(1-(1-b)e^b)
     \le b-(1-b)(b/2+b^2/3)\le 3b/4.
$$
Writing $H=1-2x(V-x)$, substitution of
$e^b\le1+b+b^2/2+b^3/(6(1-b/4))$ gives
$$
 H\ge\frac{b(b^4+5b^3+4b^2+9b+8)}{3(4-b)}
   \ge\frac{2b}3+\frac{11b^2}{12}+\frac{b^3}3.
$$
For $x\le3$, $b\ge.236$, hence
$H-(3b/4)^2>.181>v$, proving $V^2\le x^2+1-v$.

For $x\ge3$ the crude estimate on $z\le3$ gives at most $3\le x$.
On $[3,x]$ the estimate using (9) increases, since the derivative
after removing $e^{z-x}$ is
$1+(1+z)(x-z)-(1+z)d-zd'>0$.
In fact $d<.09/(1+z)^2$ and
$-1<d'/d=2/[z(z^2-1)]+1/(z+.31)-3/(z+1.31)<1$.
On $[x,\infty)$ the correction $z e^{z-x}d(z)$ is increasing.
Consequently the bound is $\max(x,V-x d(x))$. Now
$$
 v-2x^2 d(x)=v\left[1-\frac{(x^2-1)(x+.31)}{(x+1.31)^3}\right]
       \le\frac{3.62v}{x+1.31}\le 3.62v b<2b/3,
$$
by expansion and $b<1/4$. Thus
$H-(3b/4)^2\ge v-2x^2d(x)$. If $V-xd(x)\ge x$, the correction
decreases the square by at least $2x^2d(x)$, proving (8).

Both ends of (1) are sharp. At the sparse end give $p,q$ mass
$c$ on one common atom and mass $1-c$ on separate atoms.
Then $J_*=-(1-c)\ln(1-c)\sim c$ as $c\downarrow0$. At the other
end take $p$ uniform on $[0,1]$ and
$w=(1+t f)/\sqrt{1+t^2\|f\|_2^2}$ for bounded increasing mean-zero
$f$ and small $t>0$. With $V(U)=\int_U^1 w^2$, subtract the
zero integrals of $1+\ln U$ against $dU$ and $1+\ln V$ against
$-dV$ in (5) to find
$$
 2J_*=\int_0^1 (w-1)(1+\ln U)+(1-w)w(1+\ln V)\,dU .
$$
The derivative at zero is $\int f\ln(U/(1-U))\,dU$ by dominated
convergence as $V$ is comparable to $1-U$. Meanwhile
$\sqrt{1-c^2}\sim t\|f\|_2$. Choose symmetric truncations of
the log odds, whose full $L^2$ norm is $\pi/\sqrt3$ by elementary
integration. Step functions suffice by approximation. Since
$c=(1+t^2\|f\|_2^2)^{-1/2}$, this proves
$K(c)/\sqrt{1-c^2}\to\sigma$ as $c\uparrow1$.

## 5. Realizing the pair in an actual race

Here we check that the two information bounds in (4) can be
approached **simultaneously** at prescribed $c$. This matters
because the scale of one clock can itself disclose the ratio of
the two rates.

Take finite laws as in Section 3 with
$w(y)=D_0 e^{\delta k(y)}$ on their common support, for a constant
$D_0>0$, integers $k(y)$ and $\delta>0$. This restriction does not
change the supremum. For $0<c<1$, approximate from a slightly
higher cosine by adding a common atom first, round log ratios on
the overlap and normalize $q$ (absorbing the normalization in
$D_0$). Then bring the cosine down to $c$ by mixing on new disjoint
atoms. The continuity argument after (7) applies. The endpoints
are immediate from (1) and zero cost examples.

Use inputs $(y,l)$ for $l=1,\ldots,N$, with probabilities
$$
 P(y,l)=C_0 e^{2\delta l}
     \begin{cases}
     p(y)& p(y)>0,\\
     q(y)/D_0^2 & p(y)=0,
     \end{cases}
$$
where $C_0$ normalizes. Give $i$ rate $\epsilon e^{-\delta l}$
where $p>0$, and $j$ rate $\epsilon D_0 e^{-\delta(l-k(y))}$
where $q>0$, taking $k=0$ off the overlap. The respective rates
elsewhere are zero. For sufficiently small $\epsilon$ the rest
goes to a third label. Then $m_i^2=m_j^2=C_0 N\epsilon^2$ and
the tilted laws in (4) are $p$ and $q$ times a uniform copy,
so the cosine is exact.

In $L_{ij}$ condition further on $r_i$ to get a **lower** bound
by the information chain rule since $r_i$ is a function of the
input. Within any positive level of $r_i$ the law of $y$ is $p$,
unchanged by observing $A=i$ and $E_i=s$. The ratio is $w$.
For a level of rate $b$, (3) gives
$$
 b^{-2}\int_0^\infty e^{-s/b}I_p(w;sw+D)\,ds\to J_p(w)
$$
as $b\downarrow0$, by substituting $s=bt$ and domination by
$t e^{-t}J_p(w)$. Thus at fixed $N$ the normalized charge
$L_{ij}/m_i^2$ tends to its upper bound as $\epsilon\downarrow0$.
For the reverse direction the levels are indexed by $l-k(y)$.
On every level present for all $q$-atoms the conditional law is
$q$, the ratio $1/w$, and the tilted mass $1/N$. At most
$\max k-\min k$ out of $N$ levels are lost, including zero in the
range for this count. Ignore all boundary contributions and let
$N\to\infty$. This proves sharpness of the pair bound.

## 6. Consequence at small information

At any fixed nontrivial positive prior $u$, (2) gives
$$
 H^*\le H(A|E)\le
  (\pi/\sqrt6)\sqrt{d(u)\ln Q}+O_u(\ln Q)
$$
as $Q\downarrow1$, and the leading coefficient is sharp even for
the infimum $H^*$ over representations. For example quantize iid
standard Gumbels $G_i$ by identical finite partitions, writing
$g_i$ for the centered conditional means. Use their joint quantized
values as input and take $r_i=u_i[1+t(g_i-\sum u_jg_j)]$. At
small positive $t$ these are valid probabilities. With
$s^2=\operatorname{Var}g_i$, direct expansion gives
$\ln Q=t^2 s^2 d(u)+O(t^4)$. The Gumbel lower certificate in
[FirstClock.md](FirstClock.md) gives
$H^*\ge\mathbb E G\cdot r-\gamma=t s^2 d(u)$.
Let $t\downarrow0$ and refine the partitions so
$s^2\to\pi^2/6$. This proves the claim.

The moment bound has a limitation for the original problem.
A small conditional KL information can coexist with a large
conditional order-two information when many tiny probabilities
have occasional spikes. Thus (2) alone does not replace the
weighted proof of the universal upper bound.
