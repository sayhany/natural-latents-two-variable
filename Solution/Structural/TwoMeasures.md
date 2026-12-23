# Two measures, calibration and a convex test on posterior simplexes

This is a paper proof. The formulation is useful for making
pointwise tests that involve no joint source probabilities. The
hard optimization admits a linear representation using two measures,
the observed law $P$ and the product $Q$ of its marginals. Keeping
their roles distinct makes it possible to relax the independence in
$Q$ by conditional moment constraints. There is an important limitation
to that relaxation in Section 4.

Use natural logs. The stochastic and deterministic gains are
$S=I(X;Y)-\tau$ and $D=I(X;Y)-T$.

## 1. Two linear representations

Choose arbitrary probability-valued functions $f(x),g(y)$ on the
same finite output alphabet and arbitrary positive prior weights
$\pi$ summing to one. Put
$$
 \begin{split}
 L&=\sum_i f_i(x)g_i(y)/\pi_i,\\
 H_s&=\left(\sum_i (f_i(x)g_i(y))^{2/3}\pi_i^{-1/3}\right)^3,\qquad
 H_d=\max_i (f_i(x)g_i(y))^2/\pi_i.
 \end{split}
$$
We have $H_d\le H_s\le L$ by Hölder. The same three quantities
occur in the [operator comparison](Operators.md) in different
coordinates. Then
$$
 \boxed{\begin{aligned}
 S&=\sup_{f,g,\pi}\{\mathbb E_P\ln H_s+1-\mathbb E_Q L\},\\
 D&=\sup_{f,g,\pi}\{\mathbb E_P\ln H_d+1-\mathbb E_Q L\}.
 \end{aligned}}                                               \tag{1}
$$
One may replace $1-\mathbb E_Q L$ by $-\ln\mathbb E_Q L$ in
either expression, at positive $\mathbb E_Q L$. The suprema
are attained on finite inputs.

**Proof.** Write $a_i=\mathbb E_P f_i$, $b_i=\mathbb E_P g_i$.
Normalize the marginal densities $f_i/a_i,g_i/b_i$ with respect
to the true marginals, and use prior
$(a_i b_i)^{2/3}\pi_i^{-1/3}/N$ where
$N=\sum_i(a_i b_i)^{2/3}\pi_i^{-1/3}$. Drop indices with zero
product. If $N=0$ the proposed log gain is negative infinity.
Otherwise this is an admissible dictionary as in
[Compact, Section 2](Compact.md). Its log gain is
$\mathbb E_P\ln H_s-3\ln N$ or the corresponding hard expression.
Hölder applied to
$(a_i b_i/\pi_i)^{1/3}a_i^{1/3}b_i^{1/3}$ gives
$N^3\le\sum_i a_i b_i/\pi_i=\mathbb E_Q L$. Use $\ln u\le u-1$.
Conversely at fitted posterior marginals $f,g$ and prior
$\pi$ of any candidate latent, $a=b=\pi$, the log gain is
at least the candidate gain and $\mathbb E_Q L=1$. This proves
(1). In particular the linear penalty is exact after optimization.
It can also be written
$$
 \mathbb E_Q L-1=\mathbb E_Q\sum_i
          (f_i-\pi_i)(g_i-\pi_i)/\pi_i .
$$

## 2. A test involving only the posterior coordinates

Take an optimal finite latent with positive priors $\pi$ and
both observations replaced by their posterior vectors $u,v$,
as justified in [Core, Section 4](Core.md). Henceforth $P$
is the law of $(u,v)$ and $Q$ the product of its marginals.
Use $H_s^*$ for $H_s$ at $f=u,g=v$. At used pairs the posterior
and gain are
$$
 r_i=\frac{(u_iv_i)^{2/3}\pi_i^{-1/3}}{(H_s^*)^{1/3}},\qquad
 S=\mathbb E_P\ln H_s^*,\quad
 \mathbb E_P[r|u]=u,\quad\mathbb E_P[r|v]=v.                 \tag{2}
$$
This follows by equality in the fitted log-sum comparison.
A second set of moment equations is
$$
 \mathbb E_{P_X}(u_i/\pi_i)^{1/3}(u_j/\pi_j)^{2/3}
   =\mathbb E_{P_Y}(v_i/\pi_i)^{2/3}(v_j/\pi_j)^{1/3}.       \tag{3}
$$
In fact the contact equations imply
$\mathbb E_{P_i}[(P_{jY}/P_{iY})^{2/3}|X]
=(P_{jX}/P_{iX})^{1/3}$, where $P_i$ denotes the law
of $(X,Y)$ given label $i$. Integrate and interchange the
names of the two indices. One can work on a connected component,
so these ratios are defined. In (3), $P_X$ denotes the law
of $u$ and $P_Y$ the law of $v$.

Take some functions $F_X,F_Y$ on the coordinate spaces whose
respective expectations are zero. These may be vector valued,
for example using the known means $\pi$, and the moments in
(3) centered at their shared values. The shared values can
be treated as parameters. Let $c>1$, $d=c-1$. Choose a
probability mixture of hard trials $(f_j,g_j,\pi^j)$ from
Section 1 and use overbars for averages over the trials.
Choose arbitrary real potentials $s(u),t(v)$ and arbitrary
vectors $a(u),b(v),h(u),k(v)$ of the appropriate dimensions.
Define on the two simplexes
$$
 \begin{aligned}
 A&=c\ln H_s^*-\overline{\ln H_d}
       +a(u)\cdot(r-u)+b(v)\cdot(r-v)+s(u)+t(v),\\
 B&=\overline{L}-1-s(u)-t(v)
       +h(u)\cdot F_Y(v)+k(v)\cdot F_X(u)+J(u,v).
 \end{aligned}                                               \tag{4}
$$
Here $J$ is any extra term with $\mathbb E_Q J\ge0$ for
the class in question. On zero soft entries take $A=-\infty$.
Use strictly positive hard probabilities if needed. Then
$$
        T-c\tau\ \le\
        \mathbb E_Q\left[d(\exp(A/d)-1)+B\right].             \tag{5}
$$
Indeed $T-c\tau=cS-D-dI$. Inserting the trials in (1)
and using (2) bounds this by
$\mathbb E_P A+\mathbb E_Q B-dD_{\rm KL}(P\Vert Q)$.
The remaining inequality is the scalar conjugate of
$x\ln x-x+1$. This proves (5) without approximation.
In particular, an upper bound of zero on the bracket
pointwise suffices. The constraints are convex in the
potentials and mixing weights at a fixed family of templates.

A useful choice of $J$ controls the effect of retaining too
few moments. Let $\phi(u),\psi(v)$ be real functions and
suppose their two means have average in $[m-e,m+e]$. For
arbitrary $\lambda\ge0$ we can use
$$
            J=\lambda[e^2-(\phi(u)-m)(\psi(v)-m)].            \tag{6}
$$
Indeed the product of the two centered means is at most
the square of their average, and $Q$ is a product. Likewise
one may add positive multiples of either defining inequality
on the mean. If a pair of means is known to agree, then
$J=\lambda(\phi(u)-m)(\psi(v)-m)$ works without any range
condition. The matrix version uses a positive semidefinite
quadratic form on any list of matched means from (3).

## 3. The finite convex relaxation and its exact dual

Fix finite lists of possible posterior vectors and any chosen
moments in (4). Relax $Q$ to an arbitrary joint law with the
same two marginals as $P$, satisfying the two conditional
moment equations
$$
     \mathbb E_Q[F_X|v]=0,\qquad \mathbb E_Q[F_Y|u]=0,
$$
and finitely many inequalities $\mathbb E_Q J_i\ge0$.
Constrain $P$ by (2) for the posterior, excluding cells with
zero soft entries. Retain a finite list of strictly positive
hard trials. The resulting upper bound for $T-c\tau$ is the
supremum over these $P,Q$ of
$$
 c\mathbb E_P\ln H_s^*-dD_{\rm KL}(P\Vert Q)
        -\max_j\big(\mathbb E_P\ln H_{d,j}+1-\mathbb E_Q L_j\big).
                                                               \tag{7}
$$
It is a concave maximization with linear constraints. Its exact
value is the infimum of the pointwise supremum in (5) over the
mixtures and potentials in (4), with $J$ a nonnegative sum
of the specified $J_i$.

To see exactness take $Q$ in the simplex and $P$ initially an
arbitrary nonnegative vector on the allowed cells. Use
$\sum_z [P_z\ln(P_z/Q_z)-P_z+Q_z]$ for the divergence off the
simplex. The marginal constraints will set the mass of $P$ to
one. Optimizing $P$ at fixed multipliers gives the exponential
in (5), then optimizing $Q$ gives the maximum over cells. To
justify the order of optimization, the simultaneous supremum
over nonnegative $P$ and simplex $Q$ with the linear constraints
has a closed concave value function in the right sides of those
constraints. Indeed mixing $P,Q$ gives concavity, and near fixed
right sides the row sums keep $P$ bounded. Upper semicontinuity
follows by taking subsequences and using lower semicontinuity
of divergence. Include one epigraph variable for the maximum
of the hard gains, with individual inequality perturbations.
It too stays bounded for values bounded below. Separation of
the hypograph gives the infimum of affine majorants, or
equivalently finite-dimensional concave biconjugacy. Finite
dual values require nonnegative multipliers for the hard
inequalities summing to one, and nonnegative multipliers for
the $J_i$. The equality multipliers are precisely the other
potentials in (4). This proves the assertion whenever at least
one feasible pair has finite divergence, without a requirement
that all its entries be positive.

## 4. Two labels

In the common-support case let the priors be $1-\pi,\pi$,
$0<\pi\le1/2$, and write
$$
 U=(P_{1X}/P_{0X})^{1/3},\quad W=(P_{1Y}/P_{0Y})^{1/3},
 \quad a=\mathbb E_0 U=\mathbb E_0 W^2,\quad
 b=\mathbb E_0 U^2=\mathbb E_0 W.
$$
Here the equalities follow from (3), and $a^2\le b,b^2\le a$.
Take $b\le a$ by interchanging the observations if necessary.
Use the coordinates $x=(1-U)/(1+U)$, $y=(1-W)/(1+W)$ and functions
$$
 \begin{split}
 w(x)&=(1-\pi)(1+x)^3+\pi(1-x)^3,\\
 R(x,y)&=(1-\pi)(1+x)^2(1+y)^2+\pi(1-x)^2(1-y)^2,\\
 u(x)&=(1-\pi)(1+x)^3/w(x),\qquad
 r(x,y)=(1-\pi)(1+x)^2(1+y)^2/R(x,y).
 \end{split}
$$
Use the scalar probabilities for label zero in (4), taking
$v(y)=u(y)$. Then $\ln H_s^*=3\ln R-2\ln(w(x)w(y))$ and
$$
 \left(\mathbb E_P\frac{x^j}{w(x)}\right)_{j=0}^3=
       \tfrac18(2+3a+3b,a-b,2-a-b,3(b-a)),                 \tag{8}
$$
with $a,b$ interchanged on the other side. Indeed
$w(x)=(1+x)^3\,dP_X/dP_{0X}$, and
$\mathbb E_0 U^3=1$. Thus we can use the three centered moments
of orders $0,1,3$ in (4), the remaining one being fixed by total
probability. The same identities hold for standard Borel inputs
by [Compact](Compact.md).

The product hypothesis on $Q$ is significant. Even if (8) holds
conditionally on either coordinate and the two marginal laws are
the same, $x^4/w(x)$ and $y^4/w(y)$ can be correlated under the
relaxation. For a simple general construction let $\mu$ put
positive mass on five distinct nodes. Take any nonzero function
$\phi$ orthogonal in $L^2(\mu)$ to the first four functions
$x^j/w(x)$, $0\le j\le3$. It is orthogonal to one and has
nonzero inner product with $x^4/w(x)$ by Vandermonde
invertibility. For small positive $t$ the density
$1+t\phi(x)\phi(y)$ relative to $\mu\otimes\mu$ preserves
the first four conditional moments while giving positive covariance
of the fourth-order functions. When $\pi=1/2$ and $\mu$ is symmetric,
(8) holds for $a=b=(8\mathbb E_\mu[1/w]-2)/6$.
The example concerns the moment restriction on $Q$ in isolation.
Equation (6) can exclude this spurious covariance.

Two additional ways to work with these tests are as follows.

* At fixed marginal moments and fixed trials and potentials,
  if the bracket in (5) extends continuously to the two compact
  coordinate spaces, the exact maximum of its **product** expectation
  over the laws with those moments occurs with each marginal on at
  most its number of linearly independent moment constraints including
  mass. Maximize over both marginals by compactness and replace first
  one and then the other by an extreme maximizer of the corresponding
  linear problem. An extreme law for $l$ moments cannot charge $l+1$
  disjoint sets positively, by taking a nontrivial linear dependence
  among their moment integrals and perturbing the weights both ways.
  This support reduction applies to testing (5), without any support
  conclusion on the actual extremizing source.
* On grids in $x,y$, the two hard matrices $\ln H_d,L$ can be
  extended exactly by bilinear interpolation after mixing the
  trials. With two shared independent uniform random seeds, round
  each coordinate to its neighboring grid nodes with its linear
  barycentric weights and use the corresponding hard predictor
  throughout that side. For each seed pair this is a single
  admissible trial. The averaged tables have the asserted
  interpolation. For any fixed finite source only finitely many
  rounding patterns occur. For general inputs use integration
  of bounded log scores. This avoids a nonsmooth maximum inside
  each grid cell. One still has to control the soft terms and
  all the potentials between nodes.

These tests do not by themselves provide a numerical upper bound
on $B_2$.

