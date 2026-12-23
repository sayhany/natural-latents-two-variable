# A nonasymptotic merging theorem

This result complements [the contact stability estimates](Coalescence.md).
The useful feature is the explicit threshold. There is no small-distance
assumption, and the component laws need not be contacts or even positive
on the same support. The proof is mathematical, outside Lean.

Suppose $Z=(X,Y)$ has law $P_i$ given a label $i$. Assume each component
has maximal correlation at most $\rho\in[0,1]$. For $A=X,Y$ put
$$
 h_A=\min_{i,j}\sum_a\sqrt{P_{iA}(a)P_{jA}(a)},\qquad
 h=\min(h_X,h_Y),\qquad I_A=I(i;A),\qquad I_Z=I(i;Z).
$$
These are minima over the two **marginal** affinities. Then for
every choice of mixing weights,
$$
          I_X+I_Y\le [2-(1-\rho)h^2] I_Z .                   \tag{1}
$$
In particular for common contacts at stochastic weight $t\ge1$
(with $\rho=t/(1+t)$) we have the following bounds
$$
        \frac{h^2}{1+t} I_Z
          \ \le\ I(i;X|Y)+I(i;Y|X)
          \ \le\ \frac1{1+t} I_Z .                           \tag{2}
$$
The upper bound follows from testing the constant latent, or
[the contact identity](Coalescence.md). These are
valid endpoints, without a claim that both are attainable at
every $h$. In particular there is a free merger at weight $t'$
whenever
$$
                        h^2\ge(1+t)/(1+t').                  \tag{3}
$$
Indeed the change of $M+t'B$ upon merging the labels is
$I_Z-(1+t')(2I_Z-I_X-I_Y)$. The result can be applied inside
each cluster, scaling each change by its mass.
For example at $t=1$ and $t'=4$, corresponding to race exponent
three, the threshold on $h$ is just $\sqrt{2/5}$. Since
marginalization increases affinity, the joint affinity alone
is also a valid sufficient test. In Section 5 of
[the clustering procedure](Coalescence.md) one can use (3)
instead of the small-distance bound. A sharper radius uses
the angular metric $\arccos\sum\sqrt{P_i P_j}$ on unit vectors
$\sqrt{P_i}$, or the maximum of the two marginal angular metrics
for the diameter test. When using joint angles throughout, replace
$\sqrt2 r$ in (7) there by $\sin r$ for $r\le\pi/2$ and require
$4r\le\arccos\sqrt{(1+t)/(1+t')}$. The inequality on total variation
follows by factoring $P_i-P_j$ into the sum and difference of square
roots and applying Cauchy–Schwarz.

## 1. How much variance remains within components?

Let $p_i$ be probability vectors with all pair affinities at least
$h>0$, and $p$ their mixture of weights $\pi_i$. Then
$$
       \sum_i\pi_i\operatorname{Var}_{p_i} f
                       \ge h^2\operatorname{Var}_p f .       \tag{4}
$$
Here is a short proof of this strong data processing bound.
Write $u_i=\sqrt{p_i}$ and let $m_i,\sigma_i$ be the mean and
standard deviation of $f$ under $p_i$. With $H=\langle u_i,u_j\rangle$
the expression $\langle u_i,f u_j\rangle-H m_i$ equals
$\langle(f-m_i)u_i,u_j-Hu_i\rangle$, of absolute value at most
$\sigma_i\sqrt{1-H^2}$. Exchange the labels and subtract. Thus
$$
 |m_i-m_j|\le\frac{\sqrt{1-h^2}}{h}(\sigma_i+\sigma_j).
$$
The intervals centered at $m_i$ with radii $\sigma_i\sqrt{1-h^2}/h$
intersect pairwise, hence all contain one point $m_0$. Use
$\operatorname{Var}_\pi m_i\le\sum\pi_i(m_i-m_0)^2$
and total variance to prove (4). For $h=0$ the assertion is immediate.
Equality in (4) is possible on a binary symmetric experiment.

## 2. A bound on a whole convex hull

In every mixture $P$ of the component laws and for any $f(X),g(Y)$,
$$
 2\operatorname{Cov}_P(f,g)\le
     [1-(1-\rho)h^2](\operatorname{Var}_P f+\operatorname{Var}_P g).
$$
To see this use the within-label bound by $\rho$ times the sum of
variances and the bound by one between the conditional means, followed
by (4). Thus **every** mixture has maximal correlation at most
$R=1-(1-\rho)h^2$. In particular for any centered function $z$ of
$Z$, the sum of squared norms of its projections onto $X$ and $Y$
is at most $(1+R)\|z\|_2^2$. Indeed if the projections are $f,g$
and this sum is $s$, then
$s=\mathbb E_P z(f+g)\le\|z\|_2\sqrt{(1+R)s}$.

Consequently the functional
$$
 (1+R)H(P)-H(P_X)-H(P_Y)
$$
is concave on this convex hull. On a segment take any interior point
$P$ and write the segment direction as $Pz$ on its support. The second
derivative is $s-(1+R)\|z\|_2^2\le0$. Entropy is continuous at the
endpoints. Its Jensen inequality is exactly (1).

A refinement is to use $1-(1-\rho)h_X^2$ and
$1-(1-\rho)h_Y^2$ separately on the variance terms in the covariance
bound. Rescaling the functions in opposite directions gives the
geometric mean of these two quantities as a possible smaller $R$.

## 3. Scope

This proof gives a concavity inequality only on the convex hull
of the specified components. A guarantee for every possible split
of a mixture would require a supporting inequality on the entire
simplex. Section 3 of [Coalescence.md](Coalescence.md) gives such
a guarantee for very small clusters using the contact equations.
The variance proof avoids likelihood-ratio tails entirely and
works for merging even if some symbols occur in just one component.

