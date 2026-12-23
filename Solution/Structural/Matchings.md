# A matching representation for every finite problem

This gives a different exact formulation of the universal constant.
It also explains a subtlety with determinization on an auxiliary
sample space. The proof uses the classical Birkhoff–von Neumann
theorem. The noise label need not be recoverable from the observations.

## 1. The extra variable

Take a uniform $X$ on $n$ symbols, an independent finite label $N$,
and any family of permutations $\sigma_d$. Put
$Y=\sigma_N(X)$, $Z=(X,Y)$. Then $Y$ is uniform and also independent
of $N$. Use the three sides of this experiment to define
$$
 J(V)=I(X;Y|V)+I(X;N|V)+I(Y;N|V)+2I(V;N).
$$
For **any** further finite variable $V$ on an extension of this
experiment,
$$
 \boxed{J(V)=\mathcal E_{XY}(V)+2I(V;N|Z).}                   \tag{1}
$$
Indeed $I(X;N|V)+I(V;N)=I(V;N|X)$ by independence, and similarly
on the other side. Since $Y$ is specified by $X,N$, the right
side of this last identity equals $I(V;Y|X)+I(V;N|Z)$.
Use the inverse permutations for the other identity.

It follows that
$$
 \tau=\inf_{V\leftarrow (X,N)} J(V),\qquad
 T=\min_{g:X\times Y\to\mathcal L} J(g(X,Y)).                 \tag{2}
$$
The first optimization allows every finite channel, even one
seeing $N$. To show equality, any original channel can be used
without the extra information, and the second term in (1) is
nonnegative. By [Challenge.lean](Challenge.lean) this is the same
$\tau$ as in the problem with measurable latents. For the second
optimization the extra term vanishes. At a fixed $N=d$ a hard
label is uniform on a subset in the following precise sense.
Conditional on $N=d,g=i$, the input $X$ is uniform on the
corresponding fiber. The output $Y$ is uniform on its permuted
image. When two matching edges give the same observed pair their
hard labels must agree.

## 2. Why this is universal

If a joint law has uniform marginals on $n$ symbols, the array
$n p_{xy}$ is doubly stochastic. A convex decomposition into
permutation matrices gives just such an $N$. If the probabilities
are rational we can give $N$ a uniform distribution by allowing
repeated permutations. For example multiply by a common denominator
and remove a perfect matching from the regular bipartite multigraph
until no edge remains. Hall's condition holds by regularity at
each step.

Next, splitting a symbol into arbitrarily many copies by a local
channel that keeps the original symbol leaves **both optima
unchanged**. It suffices to split the first coordinate, replacing
$X$ by $(X,U)$ with $U$ independent of $Y$ conditional on $X$.
For a latent in the larger experiment the change in the error
relative to forgetting $U$ while keeping its induced joint law
on $X,Y,V$ is
$$
 I(U;Y|X,V)+I(V;U|X,Y)-I(V;U|X)=2I(U;Y|X,V)\ge0 .
$$
Here the equality uses $I(U;Y|X)=0$. Any original channel extends
with zero change, proving the stochastic assertion.

For the hard assertion a deterministic rule on the larger
experiment may forget to a randomized channel. To handle this,
generate all the copies as functions of $X$ and a common independent
finite seed $E$, for example by drawing one copy choice for each
possible symbol before seeing $X,Y$. For a rule $G$ on the split
experiment, use its deterministic score formula
$$
 I(X;Y)+2H(G|X,U)+2H(G|Y)-H(G).
$$
We have $H(G|X,U)=H(G|X,E)$ by the conditional independence
and determinism of the rule. The displayed cost minus the mean
cost on the original experiment with the seed fixed is
$2I(G;E|Y)-I(G;E)\ge0$, since $E$ is independent of $Y$.
At least one fixed seed suffices. Ignoring $U$ gives the reverse
inequality. This argument also applies to independent random
seeds on either coordinate.

For rational $p$, discard unused symbols, choose common denominator
$n$ and split $x$ and $y$ uniformly into $np_X(x)$ and $np_Y(y)$
copies respectively. The new law is rational and both marginals
are uniform. Finally the optimal scores are continuous on each
fixed finite simplex, as explained in [MassDual](MassDual.md).
Testing $T\le c\tau$ on rational sources suffices. Thus the least
constant in the question is exactly the least $c$ for which
$$
       \min_g J(g(X,Y))\le c\min_V J(V)
$$
for every finite list of permutations with uniform independent
choice of a list entry and input. This reduction includes singular
laws. There is no dependence on a bound for $n$ or on the number
of matchings.

## 3. What parallel edges do

Let $D_{\rm edge}$ denote the minimum of $J$ over arbitrary
deterministic functions of $(X,N)$, permitting the label to
distinguish parallel edges. In the notation of
[EntropyPath](EntropyPath.md),
$$
 f(2)\le D_{\rm edge}\le T=f(3).
$$
For a function of $(X,N)$, the extra information in (1) is exactly
$H(V|Z)$, proving the first inequality. If each list entry is
repeated $k$ times, $D_{\rm edge}$ tends to $f(2)$ as
$k\to\infty$. Round the posterior of an optimizer for $f(2)$
on each cell to multiples of $1/k$. On every copy of the original
matching allocate the $k$ repeats according to that rounded law.
This realizes it on the original cells and the score converges
by continuity. Conversely if $N$ is determined by $(X,Y)$,
then $D_{\rm edge}=T$.

This distinction is strict on a small example. First take the
rational two-by-two law with counts $(12,1,1,5)$ in row-major
order and total 19. Its unique minimizing partition isolates the
last cell. The following tiny exact calculation enumerates the
15 partitions. The product is the exponential of the sum of block
costs in [MassDual](MassDual.md) using unnormalized counts.

~~~python
from itertools import product
from fractions import Fraction
def cost(g):
    total = Fraction(1)
    for label in set(g):
        a,b,c,d = w = [v if u == label else 0
                       for v,u in zip([12,1,1,5],g)]
        total *= sum(w)**sum(w)
        for m in [a+b,c+d,a+c,b+d]:
            total /= m**(2*m)
    return total
values = sorted((cost(g),g) for g in product(range(4),repeat=4)
                if g[0] == 0 and all(g[i] <= max(g[:i])+1 for i in (1,2,3)))
assert len(values) == 15 and values[0][1] == (0,0,0,1)
assert values[0][0] < values[1][0]
~~~

Move $u=1/1000$ of the five counts in that cell into the other
label. In units of $1/19$ nats, the increase in
$2H(V|X)+2H(V|Y)$ is at most $4u\ln 5$ by the tangent inequality.
The increase in $-H(V)$ is at most $u\ln(15/4)$ by integrating the
derivative $\ln((14+x)/(5-x))$. The decrease due to
$-H(V|Z)$ exceeds $u\ln 5000$. Hence the new value of
$I(X;Y)+2H(V|X)+2H(V|Y)-H(V)-H(V|Z)$ is strictly below $T$.
This expression equals $\mathcal E+2H(V|Z)$.

Split the two symbols of each alphabet into 13 and 6 copies as
in Section 2. Extend this channel ignoring the copies. Both the
original hard optimum and this trial value are unchanged. Make
a uniform list of permutations for the split law and repeat each
entry 5000 times. The fractional choice on the last original cell
can now be implemented by changing just one repeat in 5000. By
(1), its $J$ is precisely that trial value. This proves
$D_{\rm edge}<T$ for a finite list with 19 input symbols.

## 4. Translation experiments

For a finite group one can take the permutations to be right
multiplication by the different group elements, with arbitrary
noise weights. Then $N=X^{-1}Y$ and any two of the three
coordinates determine the third. For every conditional component
$q$ define
$$
 \mathcal J(q)= I_q(X;Y)+I_q(X;N)+I_q(Y;N)
   =2[H_q(X)+H_q(Y)+H_q(N)]-3H_q(X,Y).
$$
In particular $\mathcal E(V)=\mathbb E_V\mathcal J(q_V)+2I(V;N)$.
One can average any component over all simultaneous left translations
of $X,Y$ without changing its noise law or the three mutual
informations, by retaining the translation in the latent. Thus the
soft optimization is exactly a mixture problem with **only the
noise law constrained**:
$$
 \tau(D)=\inf_{\sum_i\pi_i(q_i)_N=D}
 \left\{\sum_i\pi_i\mathcal J(q_i)
               +2\sum_i\pi_i D_{\rm KL}((q_i)_N\Vert D)\right\}.
$$
The infimum is attained by the finite reduction. In the hard
problem every nonempty matching fiber is uniform, and the fibers
must partition each matching. Separate translation symmetrization
can no longer be applied to each block freely. The corresponding
continuum inequality is developed in [Young](Young.md).
