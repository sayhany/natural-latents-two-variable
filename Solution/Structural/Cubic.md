# Why three copies appear

Write $Z=(X,Y)$, $T$ for the minimum deterministic score and $\tau$
for the minimum stochastic score. Use nats, or divide scores by $\ln 2$
for the challenge. Here are consequences of [Lorell's norm duality](IndependentCopies.md)
and the [row comparison](RowGame.md). The Lean results are linked next
to their statements. Other results are paper proofs.

## 1. A convex optimization in symmetric cubic forms

A soft dictionary has priors $\pi_i$ and conditional distributions $b_i$
on $Y$. Associate to it the homogeneous polynomial
$$
 M(t)=\sum_i\pi_i\left(\sum_y b_i(y)^{2/3}t_y\right)^3 ,
 \qquad t\in\mathbb R_+^Y.
$$
Let $\mathcal M$ be the convex hull of these single-atom cubics, including
boundary distributions. The dimension of the ambient space is
$d=\binom{|Y|+2}{3}$. For a probability vector $r$ on $Y$ define
$$
 J_M(r)=2H(r)+\sup_{t>0}
        \left(3\sum_y r_y\ln t_y-\ln M(t)\right).
 \tag{1}
$$
Let $r_x=p(Y\mid x)$, $m=p_Y$. Then
$$
 \tau(p)=\min_{M\in\mathcal M}\sum_x p_X(x)J_M(r_x)-H(m).        \tag{2}
$$
The objective is convex in the coefficients of $M$. All observations
on the $X$ side use the same polynomial. This minimizes over a space
whose dimension depends on just one of the two alphabets.

**Proof.** In (2) of the row comparison, set
$C_{iy}=\pi_i^{1/3} b_i(y)^{2/3}$ and
$z_y=\sum_i u_i^{2/3} C_{iy}$ for a probability vector $u$. For every
$t>0$, Hölder gives $t\cdot z\le M(t)^{1/3}$ with equality at
$u_i\propto(C_i\cdot t)^3$. Thus
$$
 \max_u \sum_y r_y\ln z_y
 \le \tfrac13\ln M(t)-H(r)-\sum_y r_y\ln t_y
$$
by Jensen. At a maximizer with positive $z$ on the support of $r$, take
$t_y=r_y/z_y$ there and zero elsewhere. The achievable $z$ and their
nonnegative minorants form a convex set, by concavity of the power $2/3$.
The directional derivative of the objective gives $t\cdot z'\le1$
for all achievable $z'$. Thus Hölder gives equality in the bound since
$M(t)^{1/3}=\max_{z'}t\cdot z'=1$. Approximate $t$ by strictly positive
vectors. If a positive coordinate of $r$ is uncovered, both sides of (1)
as a formula for the row cost are infinite. The row comparison now proves
(2). In logarithmic $t$ coordinates the inner objective is concave by
the log-sum-exp inequality.

The same $M$ works for every source using this dictionary. An ordinary
Carathéodory argument would first give $d+1$ atoms. In fact an optimal
latent needs **at most $d$ atoms** on any finite rectangle, including
non-full and disconnected supports. One can simultaneously require
at most $|X||Y|$ and linearly independent component laws.
[Cardinality.lean](Cardinality.lean) proves this in
`Cubic.small_optimum`. Swap $X,Y$ to use the smaller side.

## 2. Two cubic forms in duality

For a feasible kernel $w$ extended by zero off the support define
$$
 N(t)=\sum_x(w_x\cdot t)^3,\qquad
 P(t)=\left(\sum_y t_y^{3/2}\right)^2.
$$
Feasibility is exactly $N(t)\le P(t)$ for all $t\ge0$, by maximizing
over the first test vector. Here and below pair symmetric tensors using
**all ordered indices**. For instance
$\langle v^{\otimes3},u^{\otimes3}\rangle=(u\cdot v)^3$.
The contact conditions at an optimal mixture give
$$
 \langle N,M\rangle=1,\qquad
 p(x,y)=\frac{w_{xy}}{3}\,\partial_y M(w_x),\qquad
 p_X(x)=M(w_x).
 \tag{3}
$$
Conversely a dictionary and a nonnegative $w$ with
$N\le P$ and $\langle N,M\rangle=1$ generate an optimal latent
for the law in (3). One may discard unused cells, rows and columns.

Indeed put $t_i=b_i^{2/3}$. Each active term has $N(t_i)=1$ since
their average is one. The joint component must be
$$
 q_i(x,y)=w_{xy} t_i(y)(w_x\cdot t_i)^2.                       \tag{4}
$$
Its first marginal is $(w_x\cdot t_i)^3$ and its second is
$t_i(y)\partial_y N(t_i)/3=b_i(y)$.
At a positive coordinate, $\partial_y N(t_i)=\partial_y P(t_i)$
by equality at a maximum. Zero coordinates give zero mass directly.
Thus these are contact laws, their mixture is exactly (3), and the
common kernel certifies optimality. Conversely (4) follows from
the norming equations. [Cubic.lean](Cubic.lean) proves the polynomial
inequality for normalized inputs, the marginal cube and (4).
In particular for a fixed optimal $w$ every contact is a common
linear image of $t_i^{\otimes 3}$. A convex representation using
affinely independent contacts consists of linearly independent
probability vectors. Their cubic lifts must also be linearly independent,
proving the size bound.

For fixed $M$, (3) determines every row $w_x$ of an optimal kernel
on the positive coordinates, provided the dictionary covers the
used alphabet. Indeed (1) is strictly concave in $\ln t$ modulo
a common additive constant on a positive row support. The pure
monomials $t_y^3$ have positive coefficients, which gives the
strictness. After discarding zero coordinates, scale the optimizer
to $M(t)=p_X(x)$ to recover $w_x$. This is also a way to test a
proposed polynomial using only the bound $N\le P$.

## 3. An exact Markov extension of every optimal latent

Take any optimal finite latent $V$. Given $(X,V)$ sample conditionally
independent copies $Y_1,Y_2,Y_3$ from the true conditional distribution.
Then
$$
 X\ \perp\ V\mid (Y_1,Y_2,Y_3).
 \tag{5}
$$
There is also the transposed statement with $X$ and $Y$ interchanged.
This holds on arbitrary supports. [Triple.lean](Triple.lean) proves
the probability normalization, preservation of the original marginal,
factorization, and (5) as the conditional-independence cross-product
identity.

To see the mechanism, condition on $V=i$. By (4), the conditional
law of a single $Y$ at $x$ is proportional to $w_{xy}t_i(y)$.
Its normalizer is the cube root of the mass of $x$ under component $i$.
The three denominators cancel that mass exactly. Thus
$$
 \Pr[V=i,X=x,Y_1=a,Y_2=b,Y_3=c]
    =\pi_i t_i(a)t_i(b)t_i(c)\ w_{xa}w_{xb}w_{xc}.
$$
If the mass of $x$ in component $i$ vanishes, every product
$w_{xy}t_i(y)$ vanishes and the same formula holds. The triple has
law equal to the entrywise product of the two symmetric tensors
$M,N$ in (3). Posterior draws of $V$ can consequently be implemented
from the triple alone after forming this extension. The extension
does require the latent to generate the conditional copies.

For any $k$ independent draws given $(X,V)$ the residual factor is
$(w_x\cdot t_i)^{3-k}$. With full support and distinct components it
cannot be removed for $k=1,2$. In fact if $X$ and $V$ were conditionally
independent for such a $k$, the matrix of residual factors would have
rank one. Its positive entrywise power inverse gives rank one of
$(w_x\cdot t_i)_{x,i}$. All columns have unit cubic norm, so all are
identical. By the other norming equation all second marginals are
then identical, forcing all component laws to coincide. Thus three
is the first such number for nontrivial full-support optimizers.

## 4. Larger alphabets and a converse test

Fix $Y$ and $M$. Consider varying the measure whose atoms are the
directions $s$ of the rows $w_x$, taken for example with $\sum s_y=1$.
A row of length $\lambda^{1/3}$ in direction $s$ contributes mass
$\lambda M(s)$ and has row distribution
$r_y(s)=s_y\partial_y M(s)/(3M(s))$. To keep the selected soft
dictionary optimal on the new source it suffices to have
$$
 \sum_x\lambda_x s_x^{\otimes 3}=N,\qquad
 N\le P,\qquad \langle N,M\rangle=1 .
$$
The mass constraint $\sum_x\lambda_x M(s_x)=1$ is automatic, and the
marginal $m$ is fixed by the two tensors. In these variables the
soft value is a linear functional of the representing measure plus
a constant. The hard value is the infimum of such functionals over
hard dictionaries by (3) of the row comparison. This gives a
concave maximization for the excess $T-c\tau$ over the representing
measure of a fixed admissible pair of tensors. A minimum support
bound for optimal soft labels does not by itself control the support
size of the maximizing row measure.
