# Sharpness of the exponent for merging against new splits

This note answers the open order question in
[Coalescence, Section 4](Coalescence.md). Write
$d(P,R)^2=1-\sum\sqrt{PR}$ and $b=3/2$. Let $P,R$ be two distinct
contacts of the **same** normalized kernel at exponent $b$, and
$m=\pi P+(1-\pi)R$. In particular this is a stochastic optimum for
$m$, in the problem with the original coefficients.

Define $b_{\rm soft}(m)$ to be the least $a\in[1,2]$ such that
$$
           I(U;X)+I(U;Y)\le a I(U;Z),\qquad Z=(X,Y)
                                                               \tag{1}
$$
for every finite latent. Define $b_{\rm hard}$ by testing only
deterministic functions of $Z$. The soft exponent equivalently
asks for the $L^a$ bilinear hypercontractive inequality. For
$a=1+t/(1+t)$, (1) says that no tested latent improves on the
constant in $M+tB$. See [the geometry](weighted/Geometry.md).

**Theorem.** There are full-support symmetric examples with
$\pi=1/4$, $d=d(P,R)\to0$ and
$$
           b+c d \ \le\ b_{\rm hard}(m)
                \ \le\ b_{\rm soft}(m)\ \le\ b+C d            \tag{2}
$$
for absolute positive constants $c,C$. The lower bound uses a
binary deterministic test selecting **one cell**. In contrast,
testing just the originally optimal two labels requires at most
$b+O(d^2)$ by [Merging](Merging.md). For equal weights the same
soft lower bound holds. One can also use four equal weights for
the hard lower bound.

The examples show that the linear moment growth in the small
distance estimate for log likelihood ratios is sharp. A sequence
of rare symbols allows a difference in log likelihoods to double
at each step. The effect on the score in the lower bound of (2)
is exponentially small. Section 4 quantifies the tradeoff.

## 1. A family with exactly two maximizers

Use indices $(\pm,j)$ with $0\le j\le n$. Let $W$ have diagonal
one, weight $s$ joining the two roots $(\pm,0)$, and weight
$\eta>0$ joining successive vertices on either chain. Other
entries are zero for now. Use $s$ near $1/3$, and $\eta$ sufficiently
small **independently** of $n$. The symmetric matrix is positive
definite by strict diagonal dominance. By Cauchy–Schwarz in its
quadratic form, the bilinear norm at exponent $3/2$ is
$$
        \lambda=\max_{u\ge0,\ \sum u_i^3=1}
                       \sum_{ij} W_{ij}u_i^2 u_j^2 .
$$
All maximizers are positive by connectivity, since a perturbation
into a missing adjacent coordinate gains to order two and costs
only order three. Put $w=W/\lambda$. The equations for a maximizer
and its contact are
$$
       W u^2=\lambda u,\qquad
       P_{ij}=w_{ij}u_i^2 u_j^2,\quad P_X(i)=P_Y(i)=u_i^3.    \tag{3}
$$

We prove that, for all sufficiently large $n$, $s$ can be chosen
so that exactly two maximizers occur, interchanged by reflection,
with root log ratio
$$
                  t=\ln(u_{+,0}/u_{-,0})=\pm3\cdot 2^{-n}.   \tag{4}
$$
In the same construction any sufficiently small prescribed positive
value of $|t|$ works. We give details to make the uniformity in the
length of the chains explicit.

First set $\eta=0$. With roots alone and root sum of cubes one,
the value is
$$
 J_0(t,s)=\frac{2(\cosh(2t)+s)}{(2\cosh(3t/2))^{4/3}} .
$$
Its logarithmic derivative in $t$ is
$$
 \frac{2(\sinh(t/2)-s\sinh(3t/2))}
      {(\cosh(2t)+s)\cosh(3t/2)}.
$$
At $s=1/3$ the unique maximum is at zero, with value
$\lambda_0=4/(3\cdot2^{1/3})>1$, second derivative zero and
strictly negative fourth derivative. The second derivative at zero
changes sign from positive to negative as $s$ passes through $1/3$.
If the total cube mass of the tails is $v$, the objective is at
most $(1-v)^{4/3}J_0(t,s)+v^{4/3}$ at $\eta=0$. The perturbation
from the chain edges is at most $2\eta\sum u_i^4\le2\eta$.
Thus as $(s,\eta)\to(1/3,0)$ all maximizers have $v\to0$, $t\to0$
uniformly in $n$. This uses compactness of $[0,1]$ and the two
ends $t=\pm\infty$ where $J_0=1$.

Rescale so the roots alone have sum of cubes one and write
$$
   x_{\pm,0}=e^{\pm t/2}(2\cosh(3t/2))^{-1/3},\quad
   q=(x_{\pm,j}: j\ge1),\quad
   N=\sum W_{ij}x_i^2 x_j^2,\quad \Lambda=N/(1+\sum q_i^3).
$$
A maximizer satisfies the tail equations
$$
                  q=(W x^2)_{\rm tails}/\Lambda .             \tag{5}
$$
At these maximizers $\|q\|_\infty=o(1)$ and $\Lambda>1$ near
the indicated parameters. In fact $\|q\|_2=O(\eta)$ uniformly.
Take Euclidean norms in (5), bounding the right side by
$(1+2\eta)\|q\|_\infty\|q\|_2+2\eta$.

On a small ball in Euclidean norm around zero the right side
of (5) is a strict contraction into that ball, uniformly in $n$
for small $\eta$, $t$ and $|s-1/3|$. Indeed $\Lambda$ stays
bounded away from zero, its derivatives are uniformly bounded,
and the derivative of the numerator in $q$ has norm at most
$2(1+2\eta)\|q\|_2$. These bounds follow from
$\|ab\|_2\le\|a\|_2\|b\|_2$ for entrywise products,
$|\sum a_i b_i|\le\|a\|_2\|b\|_2$ and the uniform operator
bound on $W$. The same estimates bound derivatives of any fixed
order on this ball. The solution is nonnegative by iteration.
It depends smoothly on the parameters with uniformly bounded
derivatives through order five, by implicit differentiation using
the geometric series for the inverse of identity minus the
derivative. Consequently
$$
              J_n(t,s,\eta)=N/(1+\sum q_i^3)^{4/3}
$$
converges to $J_0(t,s)$ in $C^4$ in $t$ uniformly near $(0,1/3)$
as $\eta\to0$. It is even in $t$.

Take a small interval in $t$ around zero on which the fourth
derivative is strictly negative, then a sufficiently small closed
interval in $s$ about $1/3$ and finally a fixed sufficiently small
positive $\eta$. By the preceding bounds all maximizers are in
the interior of the $t$ interval, the fourth derivative stays
negative there and the second derivatives at zero have opposite
signs at the two endpoints in $s$. We may also require
$1<\lambda<1.07$. For $t>0$ in this interval,
$\partial_t J_n/t$ is strictly decreasing, since it is the
average of the strictly decreasing second derivative over $[0,t]$.
At the desired small positive $t$ its sign differs at the two
values of $s$. Choose an intervening $s$ where it vanishes.
Then zero is a strict local minimum and the only possible maximizers
are at $\pm t$. Reflection realizes both. This proves (4).

## 2. Amplification down the chain

Use the maximizer with positive $t$ and let $P$ be its contact,
$R$ its reflection. The uniform derivative bounds above give
$\|u-u^{\rm refl}\|_2=O(t)$. Since $\sqrt{P_{ij}}=\sqrt{w_{ij}}u_i u_j$
and $\|u\|_2$ is bounded, this implies $d\le C_1 t$. The difference
of the two root marginals gives $d\ge c_1 t$ by data processing.

In (3) hold $\lambda$ and the two roots fixed. The tail equations
are a monotone contraction near zero, by the same derivative bound
as for (5). Iterating from zero shows that
$$
           u_{+,j}\ge e^{2^j t} u_{-,j}\qquad(0\le j\le n).
$$
Indeed each summand in the next update involves the square
at level $j-1,j$ or $j+1$. Further,
$u_{\pm,j}\ge(\eta/\lambda)u_{\pm,j-1}^2$, so
$-\ln u_{\pm,n}\le C_2 2^n$. Conversely the maximum $v_j$
over the plus tail from $j$ onward satisfies
$\lambda v_j\le\eta u_{+,j-1}^2+(1+2\eta)v_j^2$ for $j\ge1$.
Thus $v_j\le 2\eta u_{+,j-1}^2$ and $-\ln u_{+,n}\ge c_2 2^n$.
All constants are uniform in $n$.

For example the log marginal ratio at $(+,n)$ is at least
$3\cdot 2^n t$, on an atom of probability at least
$\exp(-3C_2 2^n)$ under $P_X$. Its $L^{2^n}(P_X)$ norm is
therefore at least $c_3\,2^n d$. The same estimate holds at any
intermediate step with the corresponding moment order and
for joint log likelihoods using a diagonal cell. This rules out
a uniform subgaussian improvement to the log moment estimate
of [Coalescence](Coalescence.md).

## 3. A deterministic test

At $i=(+,n)$ put $x=m_X(i)=m_Y(i)$, $p=m_{ii}$, and
$z=u_{-,n}/u_{+,n}\le e^{-3}$. We have
$$
     \frac{p}{x^{4/3}}=\frac1\lambda
                 \frac{\pi+(1-\pi)z^4}{(\pi+(1-\pi)z^3)^{4/3}}
       =:a_0 .
$$
For $\pi=1/4$ this exceeds $1.47$ by the bounds above. In
particular $3\ln a_0-1>0$ uniformly. Let $U$ indicate the one
cell $(i,i)$. Its gain at the original weight is
$$
 \begin{aligned}
 2I(U;X)+2I(U;Y)-3H(U)
    &=h_2(p)-4x h_2(p/x)\\
    &=p(3\ln a_0-1+o(1)).
 \end{aligned}
$$
Here $h_2$ is binary entropy, $p/x\to0$ and
$\ln(1/p)=\Theta(2^n)$. Dividing by $2H(U)$ gives a lower
bound $c_4 2^{-n}$ on $b_{\rm hard}-3/2$. This proves (2)
using [Coalescence, equation (3)](Coalescence.md) for the upper
bound. The two contacts are the only contacts, since positive
definiteness forces equal arguments at equality in Cauchy–Schwarz.
In particular their nontrivial mixture is not itself a contact.

For equal weights one still has $a_0>1.17$, so the
hypercontractive test by the two singleton indicators requires
$p\le x^{2/b_{\rm soft}}$, giving the same order of lower bound
for $b_{\rm soft}-3/2$. To get a hard example with equal weights,
use two independent copies, whose four equally weighted product
contacts are optimal by tensorization. Require $\lambda<1.06$
in Section 1, possible since $\lambda_0<1.06$. Then
$a_0\ge 2^{1/3}/(1.06(1+e^{-9})^{4/3})>1.187$.
The ratio on the product cell is $a_0^2>e^{1/3}$ and the same
binary calculation applies. The diameter of the product contacts
is between $d$ and $\sqrt2 d$.

Finally one can take all matrices strictly positive. For each
fixed $n$ perturb all zero entries by a common positive number
tending to zero. Positive definiteness persists. Compactness and
Section 1 force all maximizers to approach the two displayed
vectors, and reflection supplies both orientations. For clarity,
there are still exactly two for sufficiently small perturbations.
The tail implicit equations persist in a neighborhood of each
solution, and the reduced function has strictly negative second
derivative at the two nonzero maxima. Uniqueness nearby follows
by the implicit function theorem. Choose the perturbation for each
$n$ small enough to retain the strict inequalities with any fixed
slight reductions of the constants. The deterministic gain in the
construction is $\exp(-\Theta(1/d))$, even though the necessary
exponent increase has order $d$.


## 4. A sharp strong data processing tradeoff

Now let $V$ index **any** finite common-contact mixture $m$ of
diameter $\delta>0$ at $3/2\le b<2$, with $\delta$ sufficiently
small. Couple a tested latent $U$ conditionally independently of
$V$ given $Z$, and put $J=I(U;Z)$. We have the dimension-free bound
$$
  \boxed{\displaystyle
  I(U;V)\le C J\min\{\delta,\ \delta^2(1+\ln_+(1/J))\}.}       \tag{6}
$$
Here $\ln_+(x)=\max(0,\ln x)$, with the bound read as zero at
$J=0$. Absolute constants may change between estimates. For the
linear estimate in $\delta$, use the proof of
[Coalescence, Section 3](Coalescence.md). The posterior averaging
operator $Kf=\mathbb E[f(V)|Z]$ contracts $L^2(\pi)$ into
$L^r(m)$ for an even $r$ of order $1/\delta$. Thus if $Q$ is
any law absolutely continuous with respect to $m$, lifting by the
posterior gives
$$
      D(Q_V\Vert\pi)\le(2/r)D(Q\Vert m).
$$
Indeed for $\mathbb E_\pi f^2=1$, $f>0$, one has
$2\mathbb E_{Q_V}\ln f\le2\mathbb E_Q\ln Kf\le(2/r)D(Q\Vert m)$.
Maximize and average over $Q=m(\cdot|U)$.

For the remaining range let $h_i=P_i/m-1$ for each contact in
the mixture. The likelihood moment estimate in
[Coalescence, Sections 1 and 3](Coalescence.md) gives
$\|h_i\|_{k,m}\le192 k\delta$ for integers $2\le k\le1/(768\delta)$.
Choose an integer $l$ in this range and clip $h_i$ at both signs
to absolute value $T=192 e^2 l\delta$. Write the clipped value
as $f_i$, the remainder as $g_i$. Then
$$
   \mathbb E_m g_i^2\le T^2e^{-2l},\qquad
   \|f_i-\mathbb E_m f_i\|_{k,m}\le C k\delta\quad(k\ge2).
$$
Use the $l$-th moment for the first estimate and boundedness
above that order for the second. For any $Q$ as before,
$D=D(Q\Vert m)$, it follows that
$$
   |\mathbb E_Q f_i-\mathbb E_m f_i|
     \le C\delta\min\{l,\sqrt D+D\}
     \le C\delta\sqrt{lD}.
$$
Indeed the exponential series and $k!\ge(k/e)^k$ bound the
centered log moment generating function by $C t^2\delta^2$
for $|t|\le c/\delta$. Test the relative entropy at
$|t|=c\min(1,\sqrt D)/\delta$, use the bound $2T$ as well,
and use continuity at zero. Now bound $D(Q_V\Vert\pi)$ by
$\sum_i\pi_i(\mathbb E_Q h_i)^2$. Use the centered clipped
estimate and Jensen on the difference of the two remainder means.
Averaging over the conditional laws for $U$ yields
$$
       I(U;V)\le C\delta^2(lJ+l^2 e^{-2l}).                   \tag{7}
$$
Take $l=\lceil 2+\ln_+(1/J)\rceil$ when allowed, and otherwise
use the linear estimate. This proves (6).

**Sharpness.** In Sections 1–2 set $t=\delta_0>0$ sufficiently
small and take any sufficiently large $n$ with
$L=2^n\le 3/\delta_0$. Then $\delta\asymp\delta_0$.
Use equal prior weights and let $U$ indicate $(+,n)$ in the
first coordinate alone. Its probability $q$ is
$\exp(-\Theta(L))$. The conditional log odds of the plus contact
on this event are at least $3 L\delta_0$, so
$$
        I(U;V)\ge c q L^2\delta_0^2,\qquad J\asymp q L.
$$
This follows by Pinsker's inequality and the binary logistic formula.
Consequently the logarithm in (6) is necessary up to the scale
$1/\delta$, even for two contacts and a binary statistic of just
one side. Beyond that scale, a single fixed $n$ near the largest
allowed one suffices for stochastic tests. Thin $U$ by an
independent erasure with the erasure flag recorded. Both
informations decrease in exactly the same proportion.

## 5. What a resplit can gain

By conditional hypercontractivity and the Markov coupling,
$$
 I(U;X)+I(U;Y)\le b J+(2-b) I(U;V).
$$
Indeed bound the left side first by
$2I(U;V)+I(U;X|V)+I(U;Y|V)$, and apply (1) in each contact.
Define
$$
        G_\epsilon(m)=\sup_U[I(U;X)+I(U;Y)-(b+\epsilon)J] .
$$
This is zero for $\epsilon\ge C\delta$ by (6). In the
intermediate regime we have
$$
    0\le G_\epsilon(m)\le C\min\{\delta^4,
                       \delta^2 e^{-c\epsilon/\delta^2}\}
                          \qquad(\epsilon\ge0).               \tag{8}
$$
The fourth power holds already at $\epsilon=0$ by optimality
of $V$ at $b$ and the merger bound in
[Coalescence](Coalescence.md). For $\epsilon$ larger than a big
constant times $\delta^2$ use (7) with
$l=\lfloor c_0\epsilon/\delta^2\rfloor$, choosing $c_0$ sufficiently
small. This absorbs the term in $J$ and proves (8). In particular
if $\epsilon$ is a fixed positive multiple of $\delta$, every
strict improvement is exponentially small in $1/\delta$. Section 3
achieves this order even for a deterministic test.

Here are matching examples up to constants **in the exponential**
throughout the range
$C_0\ln(1/\delta_0)\le L=2^n\le 1/\delta_0$.
The following construction at $b=3/2$ gives $\delta\asymp\delta_0$
and
$$
               G_{c\delta_0^2 L}(m)\ge e^{-C L}.             \tag{9}
$$
It uses a stochastic split. Modify the chains in Section 1 at the
last step. For the matrix ending at level $n-1$ denote its norm by
$\lambda_*(s)$, a continuous function of $s$. Set
$\gamma=\kappa(\delta_0 L)^2$ for a sufficiently small absolute
$\kappa>0$. Give each new terminal vertex diagonal
$(1-\gamma)\lambda_*(s)$ and join it to its predecessor with
weight $\gamma^2$. Choose $\kappa$ after fixing the small $\eta$
in Section 1. As before take $t=\delta_0$.

We justify that the same choice of maximizing shape is possible.
The norm lies between $\lambda_*$ and $\lambda_*+2\gamma^2$
by the quadratic bound on the new edges. At a maximizer with
total terminal cube mass $v$ the value is at most
$$
       \lambda_*[(1-v)^{4/3}+(1-\gamma)v^{4/3}]+2\gamma^2 .
$$
In particular $v^{4/3}\le 2\gamma/\lambda_*$, so $v=o(1)$
uniformly as $\kappa\downarrow0$. The normalized restriction to
the old chain has value within $o(1)$ of its maximum. Thus the
localization near the symmetric root in Section 1 is unchanged,
by the same strict gap estimate at $\eta=0$ for the old chain.
In (5) the diagonal entries are uniformly bounded, and for
fixed $s$ they do not depend on $t$. The contraction and the
uniform $C^4$ comparison in $t$ are unchanged, with errors tending
to zero as $\eta,\kappa\to0$. Only continuity in $s$ is needed
to tune the derivative at the prescribed $t$. Positive definiteness
still holds by diagonal dominance. This proves the claimed shape,
and the log amplification induction applies verbatim.
The lower bound on the terminal coordinate is now
$u_{+,n}\ge(\gamma^2/\lambda)u_{+,n-1}^2$, so its negative log
is still $O(L)$ in the displayed range.

Use equal mixing weights. For the terminal diagonal cell use $p,x,z$
as in Section 3. We have
$$
   \frac p{x^{4/3}}
     \ge (1-O(\gamma))\,
         \frac{(1+z^4)/2}{((1+z^3)/2)^{4/3}}
     \ge 1+c_5(\delta_0 L)^2 .
$$
Indeed the fraction exceeds one by strict power means for
$0\le z<1$. Its excess divided by $(1-z)^2$ has a positive limit
at one by Taylor expansion, and $z\le e^{-\delta_0 L}$. This
specifies how small $\kappa$ must be. Let $U$ be one on this cell
with probability $v_0=c_6(\delta_0 L)^2$ and zero otherwise.
Then
$$
   2[I(U;X)+I(U;Y)-\tfrac32 J]
     =h_2(pv_0)-4x h_2(pv_0/x)+3p h_2(v_0)
     =pv_0[3\ln(p/x^{4/3})+O(v_0)] .
$$
The linear terms from the three entropy expansions cancel. Choose
$c_6$ sufficiently small. Also $J\le pv_0\ln(1/p)+O(pv_0^2)$
and $-\ln p=O(L)$. Thus at
$\epsilon=c\delta_0^2 L$ a sufficiently small $c$ retains at
least $c_7 p(\delta_0 L)^4\ge e^{-C L}$ in the gain, proving (9).

These lower estimates quantify a local obstruction to simultaneous
merging and resplitting. They do not suggest that the rare test
alone yields a large ratio in the original problem.
