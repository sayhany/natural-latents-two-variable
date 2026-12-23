# A dimension-free stability theorem for the tensor inequality

For a distribution on a product of bipartite alphabets there is
a simple auxiliary variable that makes the coordinate pairs close
to conditionally independent. Its information cost and the remaining
dependence are both bounded by the defect of the tensor inequality.
The construction is **one independent redraw of each coordinate from
its predictive law given the true past**. It does not use a choice
of contact, uniqueness, a bound on any alphabet or a spectral gap.

One consequence is a logarithmic lower bound on the deterministic
excess for *every* fixed finite law with strict separation, even on
support graphs with no cycles. See Section 4. The coefficient supplied
by this argument is modest. [Rate](Rate.md) proves a sharp coefficient
when the cycle test succeeds.

Section 6 details the Lean results. We use nats in the paper proofs. The input is the
kernel formulation of Lorell and its tensor inequality, as in
[IndependentCopies](IndependentCopies.md).

## 1. Statement

Let $1<b<2$, $k=2b$, $b'=b/(b-1)$. Let $w_j$ on $X_j\times Y_j$
be nonnegative matrices of $\ell^b\to\ell^{b'}$ norm at most one.
Write $W=\bigotimes_j w_j$ and let $Q$ be **any** law of
$Z^n=(X^n,Y^n)$ supported where $W>0$. Put
$$
 \begin{aligned}
 G_W(Q)&=k\sum_z Q(z)\ln\frac{Q(z)}
                      {W(z)[Q_X(x)Q_Y(y)]^{1/b}},\\
 \delta&=G_W(Q),\qquad K_b=\frac{b+2b'}{k(2-b)} .
 \end{aligned}
$$
Here $Q_X,Q_Y$ denote the two string marginals. The quantity $G$ is
nonnegative by the tensor norm inequality and Gibbs. For the original
problem $b=3/2$, $k=3$, $K_b=5$. For [the constrained rate curve](Rate.md)
$k=3+\lambda$.

Conditional on the whole string, draw $U_1,\ldots,U_n$ independently,
with $U_j$ distributed as $Q(Z_j|Z_{<j})$. Use $U=(U_j)_j$ and
$R_j=Q(Z_j|U_{<j})$, a random probability vector. Then
$$
 \boxed{\begin{aligned}
 L:=I(U;Z^n)&\le K_b\delta,\\
 \mathbb E D(Q(Z^n|U)\Vert\bigotimes_j R_j)&=2L,\\
 \sum_j\mathbb E G_{w_j}(R_j)&\le \delta+(4-k)L.
 \end{aligned}}                                               \tag{1}
$$
In particular, at $b=3/2$ the three upper bounds are
$5\delta,10\delta,6\delta$, respectively. In the second line
one may replace $R_j$ by the true conditional marginals given $U$
to get an inequality. Thus the total correlation given $U$, the sum
of conditional marginal entropies minus the joint conditional entropy,
is at most $10\delta$ at this exponent.

## 2. Proof

First consider any single-coordinate $w$, any supported law $q$
and any marginal candidate $a$ on the first side with $q_X\ll a$.
Set $s_y=\sum_x w_{xy}a_x^{1/b}$, $m=\sum_y s_y^{b'}\le1$,
$\widehat b_y=s_y^{b'}/m$. If $m>0$, define a probability law
$$
          R_a(x,y)=\widehat b_y\,w_{xy} a_x^{1/b}/s_y
$$
on the positive columns, zero otherwise. The law predicts the
whole pair from just one marginal. For any second marginal candidate
$d$ dominating $q_Y$,
$$
 \begin{aligned}
 D(q\Vert w(ad)^{1/b})
 &=\mathbb E_{q_Y}D(q_{X|Y}\Vert R_{a,X|Y})
    +\frac1{b'}D(q_Y\Vert\widehat b)+\frac1b D(q_Y\Vert d)
       -\frac1{b'}\ln m\\
 &\ge\frac1{b'}D(q\Vert R_a).
 \end{aligned}                                                \tag{2}
$$
In the left side the second argument can be a subprobability.
This is direct factorization. The stipulated support and dominance
ensure $m>0$. There is a transposed prediction from $d$ as well.

Now let $q_j=Q(Z_j|Z_{<j})$, $a_j=Q(X_j|X_{<j})$,
$d_j=Q(Y_j|Y_{<j})$. Multiplying the conditional densities along
the path gives
$$
       \delta/k=\sum_j\mathbb E D(q_j\Vert w_j(a_j d_j)^{1/b}).
                                                                  \tag{3}
$$
The $U_j$ are conditionally independent given $Z^n$. The product
of the predictions $R_{a_j}$ depends only on $X^n$. Its expected
KL cost for predicting $U$ given the whole string upper bounds
the conditional information:
$$
 I(U;Z^n|X^n)\le\sum_j\mathbb E D(q_j\Vert R_{a_j})
                         \le b'\delta/k.                       \tag{4}
$$
Indeed subtracting the conditional information leaves the mean KL
divergence from the true law given $X^n$ to this product predictor.
Repeat for $Y^n$.

There is also an exact identity for **every** auxiliary $V$:
$$
 \begin{aligned}
 \mathbb E G_W(Q(\cdot|V))
 &=\delta+k I(V;Z^n)-2I(V;X^n)-2I(V;Y^n)\\
 &=\delta-(4-k)I(V;Z^n)+2[I(V;Z^n|X^n)+I(V;Z^n|Y^n)] .
 \end{aligned}                                                \tag{5}
$$
This follows by expanding the three entropies, with the log kernel
averaging out. The left side is nonnegative. Taking $V=U$ and
using (4) yields $L\le(1+4b'/k)\delta/(4-k)=K_b\delta$.

For the two remaining assertions note that $U_{<j}$ is generated
using $Z_{<j}$ alone. The laws of $Z_j$ and $U_j$ given $U_{<j}$
coincide. Hence
$$
 L=H(U)-H(U|Z^n)=\sum_j H(Z_j|U_{<j})-H(Z^n)
   =\sum_j I(Z_j;Z_{<j}|U_{<j}).
$$
But $\sum_j H(Z_j|U_{<j})-H(Z^n|U)$ is precisely the divergence
in the second line of (1), proving equality there. Finally,
$$
 \sum_j H(X_j|U_{<j})
 \le \sum_j H(X_j|Z_{<j})+L\le H(X^n)+L
$$
by marginalization of the last conditional informations. The same
holds on the other side. Expanding the entropies in $G_{w_j}(R_j)$
proves the third line of (1).

## 3. A two-sided description

For an auxiliary $V$ write $q_j^V=Q(Z_j|V)$ and
$C_V=\mathbb E D(Q(Z^n|V)\Vert\bigotimes_j q_j^V)$. At $k=3$
one obtains, with no additive term,
$$
 \delta\le \inf_V\left[I(V;Z^n)+3C_V+
                     \sum_j\mathbb E G_{w_j}(q_j^V)\right]
                         \le 41\delta.                        \tag{6}
$$
The infimum is over arbitrary finite auxiliaries. For the first
inequality apply (5), then expand the defect given $V$ into the
sum of marginal defects plus three times the total correlation
of the pairs minus twice each of the two endpoint total correlations.
For the reverse inequality take $U$ from (1).
By (5) applied within each prefix $U_{<j}$,
$$
 \sum_j\mathbb E G_{w_j}(q_j^U)
 \le \delta+L+3\sum_j I(Z_j;U|U_{<j})
     =\delta+L+3(2L-C_U).
$$
The last identity follows by expanding the divergence on the
second line of (1) around the true conditional marginals. Thus
the expression in brackets is at most $\delta+8L\le41\delta$.

At exact equality $\delta=0$ the first two lines in (1) imply $Q$
is a product: $U$ is independent of $Z^n$, and $Q(\cdot|U)$ is
a product for almost every $U$. The third line forces each factor
to be a contact. This is also a proof of product rigidity with no
connectivity hypothesis on the factors. When $\delta\to0$, the
average squared Hellinger distance from $Q$ to the product
$\bigotimes_j R_j$ is $O_b(\delta)$ by both divergence estimates
and the triangle inequality. Thus a single product suffices in
this metric, though many may be needed in relative entropy.


## 4. A logarithmic obstruction without a cycle test

Let $p$ be a fixed finite connected law, $w$ a normalized kernel
positive on its support, and suppose $G_w(p)>0$. Let
$Q=p^n(\cdot|A)$ for any event of positive mass. Then
$$
 \boxed{\displaystyle
 G_{w^{\otimes n}}(Q)\ \ge\
       \frac1{4K_b}\ln n-O_{p,w,b}(\ln\ln(n+3)).}              \tag{7}
$$
In particular the leading lower coefficient here is $1/20$ at
$b=3/2$. The constant in the remainder is allowed to depend on
the law. This is a statement about every restriction individually.

**Proof.** Every zero of $G_w$ on the support simplex is a contact,
by the equality condition in Gibbs. These zeros have full support
there by connectivity and the norming equations. None is $p$.
The log likelihood $\ln(q/p)$ under such a zero $q$ therefore has
positive variance. By compactness and continuity there are constants
$\gamma,c>0$ such that $G_w(q)\le\gamma$ implies variance at least
$c$. The functions $x(\ln x)^j$ extend continuously at zero for
$j=1,2,3$, so all the third absolute centered moments are bounded
uniformly on the entire simplex.

Apply (1) with $\delta=G_{w^{\otimes n}}(Q)$. Except on a set of
$U$-probability $O_{p,w,b}(\delta/n)$, at least $n/2$ of the
$R_j$ have $G_w(R_j)\le\gamma$ by Markov. For each remaining
$U=u$ set $R=\bigotimes R_j$. Under $R$ the random variable
$$
                    T=\ln(R/p^n)+\ln p^n(A)
$$
has total variance at least $cn/2$ and summed third absolute centered
moments $O(n)$. Thus every unit interval has $R$-probability
$O(1/\sqrt n)$ by Berry–Esseen, uniformly in the shift.

For $0<s\le1/2$ one has
$$
 \sum_z Q(z)^s R(z)^{1-s}
       =\mathbb E_R[\mathbf1_A e^{-sT}]
       \le (1+C/s)n^{-(1-s)/2}.
$$
Indeed split at $t_0=-\frac12\ln n$. Below $t_0$ use
$e^{-sT}\le e^{-T}e^{(1-s)t_0}$ and
$\mathbb E_R[\mathbf1_A e^{-T}]\le1$. Above $t_0$ sum over
unit intervals with weights $e^{-s(t_0+j)}$.
For $Q^u=Q(Z^n|u)$, Gibbs with this geometric product gives
$$
 sD(Q^u\Vert Q)+(1-s)D(Q^u\Vert R)
       \ge (1-s)\tfrac12\ln n-\ln(1+C/s).
$$
The left side is nonnegative also on the exceptional set.
Its average is $(2-s)L$ by (1). Thus, assuming without loss of
generality that $\delta=O(\ln(n+1))$, take $s=1/\ln(n+e^2)$
and use $L\le K_b\delta$. This proves (7).

**Consequence for all finite sources.** If $T(p)>\tau(p)$ then
$$
 \tfrac1{20}\ln n-O_p(\ln\ln(n+3))
  \ \le\ T_f(p^n)-n\tau(p)
  \ \le\ T(p^n)-n\tau(p)
  \ \le\ \tfrac32\ln n+O_p(1).                               \tag{8}
$$
Here $T_f$ is the fractional partition value. For a connected law
use an optimal kernel. Since $G_w(p)=I(X;Y)-\tau>0$, the lower
bound follows by averaging (7). The upper bound is the
[general flattening bound](IndependentCopies.md). For a disconnected
law take a connected component on which there is strict loss.
Passing to a restriction within a specified component can be done
by adjoining its common component label, which can only lower the
score and preserves the fractional restriction property. The
stochastic optimum is the average of the component optima.
In the product, condition on the whole component string. With
probability $1-e^{-\Omega_p(n)}$ there are at least $c_p n$
coordinates of the selected kind. Use the same proof of (7) with
the individual component laws and kernels. Only the selected
coordinates need the variance lower bound and at least half
of those satisfy it except on a set of probability $O_p(\delta/n)$.
The finitely many component laws give a common third moment bound.
Average over the component string to obtain (8).

## 5. Small blocks and positive rates

In (7) the assumption $G_w(p)>0$ can be replaced by the size
condition $p^n(A)\le e^{-cn}$ with any fixed $c>0$, allowing
constants depending on $c$. Indeed by compactness and full support
of the contacts, if both $G_w(q)$ and the variance of $\ln(q/p)$
are sufficiently small then $D(q\Vert p)\le c/4$. The only
possible zero-variance contact is $p$ itself. Since $D(q\Vert p)$
is bounded on this simplex, off the same exceptional set of
$U$-probability $O(\delta/n)$, either there are linearly many
coordinates with variance bounded below, or
$\sum_j D(R_j\Vert p)\le cn/2$. In the latter case $T$ above has
mean at most $-cn/2$ and variance $O(n)$ under $R$.
The part $T\ge t_0$ has probability $O(1/n)$ by Chebyshev.
This suffices for the same geometric product estimate.

Now take a connected law with a strict gap, and a fixed positive
rate as in [Rate](Rate.md). The weighted defect formula (8) there
and (7) here already give an order $\ln n$ lower bound if
$G_w(p)>0$. Otherwise $\lambda>0$ (the unweighted constant
channel is suboptimal), and every code meeting the entropy cap
with excess $O(\ln n)$ has $H(G)\ge nR-O(\ln n)$ by the same
weighted formula. The block surprisal lies in $[0,C_p n]$
on the source support. Consequently a positive fraction of the
probability is in blocks of mass at most $e^{-nR/2}$, so the
small-block form of (7) still yields an order $\ln n$ lower
bound. Under the cardinality cap this fraction is
$1-O_{p,R}((\ln n)/n)$ since
$\mathbb E(-\ln p_G-nR)_+\le1$ by the number of labels and
tail integration. Thus the coefficient $1/(4K_b)$ in (7) works
for $T_n(R)-nD(R)$ even when the source itself is a contact
at this weight.

In summary, at fixed positive rate on a connected finite law
with strict gap, *both* deterministic constraints have excess
$\Theta_{p,R}(\ln n)$. This assertion only uses the order of
growth. The precise leading coefficient on sparse supports is
a further question.


## 6. Intrinsic defect and the Lean proof

At the original exponent the information and total correlation
bounds have also been proved in Lean with the intrinsic defect
$$
 \Delta=\sum_j\operatorname{cav}F(Q_{Z_j})-F(Q).
$$
Here $F(Q)$ is computed for the two strings. This is the infimum
of $\delta$ over feasible choices of the coordinate kernels since
each coordinate term in $\ln W$ uses only its own marginal.
The intrinsic inequality implies the above bounds and requires
no fixed kernel. The finite formalization uses bits, which rescales
every term equally.

The main theorem is
[Redraw.stability](RedrawStability.lean). It constructs the joint
law explicitly in [RedrawLaw.lean](RedrawLaw.lean), taking harmless
marginals on zero-mass prefixes. The first marginal and the defect
are unchanged. It proves $I(U;Z^n)\le5\Delta$ and
$C_U\le10\Delta$. [Redraw.lean](Redraw.lean) also proves the exact
entropy identity behind $2L$, first from four entropy properties of
the redraw. These properties are verified in the final module.
[RedrawEnvelope.lean](RedrawEnvelope.lean) and
[SeqEntropy.lean](SeqEntropy.lean) supply the unconditional and
conditional chain rules and the one-coordinate envelope comparison.
The weighted version and the anti-concentration application are
outside this Lean proof.

Here is the shorter proof used there in place of (2). At each
coordinate, the envelope dominates $F$ conditioned on $X_{<j}$,
meaning the average of the conditional values. By the entropy
chain rule,
$$
 H(Z_j|X_{<j})-H(Z_j|Z_{<j})
          \ \ge\ H(Y_j|X_{<j})-H(Y_j|Y_{<j}).
$$
Indeed first condition the last entropy on the whole past too,
then use data processing for the projection $Z_j\mapsto Y_j$.
After summing, the preceding two bounds give
$$
  I(U;Z^n|X^n)\le
  \sum_j H(Z_j|X_{<j})-H(Z^n)\le\Delta,
$$
and likewise for $Y$. For any auxiliary, applying the
one-coordinate envelope comparison conditioned on that auxiliary
and the full past, then dropping the opposite past in the two
marginal entropies, gives the same information inequality as
nonnegativity of (5) with $\Delta$ in place of $\delta$.
This yields the constant five.

