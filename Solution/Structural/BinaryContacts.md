# Two distinct contacts when one observation is binary

Here are some exact invariants and a reduction that preserves
the two binary marginals of an optimal latent. The inequalities
below are mathematical proofs for arbitrary finite alphabets of
the other observation. They use the cubic contact test in
[RowGame](RowGame.md). The notation $H$ in the affinity
formulas below is avoided to distinguish affinity from entropy.

Suppose $Y$ is binary and the source has connected support.
Discard unused letters. If a stochastic optimizer is nonconstant
after identifying equal component laws, it has exactly two
contacts $Q_0,Q_1$. After ordering them, write
$$
 Q_0(Y=1)=f,\qquad Q_1(Y=1)=1-g,\qquad 0<f<1-g<1 .
$$
Define
$$
 a=\left(\frac{1-f}{f}\right)^{1/3},\qquad
 b=\left(\frac{g}{1-g}\right)^{1/3},\qquad
 s=a+b,\quad p=ab,\quad d=1-f-g .
$$

**Theorem.** The following statements hold independently of the
number of rows.

1. The two conditional maximal correlations agree, and the
   joint affinity is also determined solely by $f,g$:
   $$
       \rho_{\max}(Q_i)^2=\frac{ab}{(a+b)^2},\qquad
       \sum_{x,y}\sqrt{Q_0(x,y)Q_1(x,y)}
                       =1-d\,\frac{a-b}{a+b}.                 \tag{1}
   $$
2. The possible parameters are exactly $ps\ge1$, $p^2\le s$.
   Each such pair of binary marginals can already occur on two
   rows. Up to labeling the rows the two-row contacts are
   $$
       Q_0^*=\begin{pmatrix}A&e\\ k&D\end{pmatrix},\qquad
       Q_1^*=\begin{pmatrix}D&e\\ k&A\end{pmatrix},
       \quad D=\frac{d b^2}{a^2-b^2},\quad
       A=d+D,\quad e=f-D,\quad k=g-D.                         \tag{2}
   $$
3. Among **all** such contacts, both values $I_{Q_i}(X;Y)$
   are simultaneously minimized by (2). If either value
   attains this minimum, the original pair comes from (2)
   just by splitting rows into indistinguishable copies,
   with the same splitting probabilities for both contacts.
   The assertion also holds for any fixed positive mixture of
   the two conditional mutual informations.

The third assertion is about one part of the stochastic score.
It does not claim minimization of the entire score. The
[three-row example](binary_rows/README.md) shows that restricting
the original ratio to two rows would lose information.

## 1. The moment identities and the two-row realization

Write the common norm-one kernel as rows $w=(u,v)$. Sums over
$w$ mean sums over the rows with their actual scales. At the
contact with parameter $t=a$ or $b$, put $L_t=t^2u+v$.
The joint masses, row mass and row conditional are
$$
 Q_t(x,\cdot)=\frac{L_t^2}{(1+t^3)^2}(t^2 u,v),\quad
 Q_t(x)=\frac{L_t^3}{(1+t^3)^2},\quad
 R_t(x)=Q_t(1|x)=\frac{v}{L_t}.
$$
This is Lorell's contact identity and equality in the norming
Hölder step. By the polynomial factorization of
[RowGame, Section 3](RowGame.md),
$$
 \left(\sum u^3,\sum u^2 v,\sum u v^2,\sum v^3\right)
 =\left(1-\frac1{s^3},\frac{s^2-p}{s^3},
           \frac{p(s^2-p)}{s^3},1-\frac{p^3}{s^3}\right).     \tag{3}
$$
Cauchy–Schwarz applied to each consecutive triple of moments gives
$ps\ge1$ and $p^2\le s$ after cancellation.

Conversely, these inequalities give $e,k\ge0$ in (2). In detail
the signs of $e,k$ are the signs of $s-p^2,ps-1$, respectively,
using $d=(a^3-b^3)/((1+a^3)(1+b^3))$. They cannot both be zero.
The matrices in (2) have exactly the required column marginals.
Their row marginals are $(1-g,g)$ and $(f,1-f)$. On positive
off-diagonal cells, the products of row and column marginals
are unchanged between the matrices. On the two diagonal cells
the ratios of the products are $(a/b)^{\pm3}$, while the joint
ratios are $(a/b)^{\pm2}$. Thus dividing each joint cell by the
two-thirds power of the product of its marginals gives the same
matrix $w$ in both cases. Each matrix has the row and column
normalizations required of a contact. In particular the polynomial
$(1+t^3)^2-\sum (t^2u+v)^3$ vanishes and has derivative zero at
$a,b$ by the marginal identities. The factorization proves
nonnegativity for every $t\ge0$ and hence the kernel norm bound.
So both are contacts, including when one off-diagonal cell is
zero. Any positive mixture realizes the claimed optimizer.

## 2. Exact overlap, correlation and quadrature

Under $Q_t$ the first three moments, as well as the zeroth, of
$R_t$ are completely fixed by (3):
$$
              \mathbb E_{Q_t}R_t^j=
        \frac{\sum v^j L_t^{3-j}}{(1+t^3)^2},
                         \qquad j=0,1,2,3.                   \tag{4}
$$
Since $Y$ is binary, the squared maximal correlation is just the
variance of $R_t$ divided by the variance of $Y$. Equation (4)
gives
$$
   \frac{t^2 p(s^2-p)-p^3}{s^3 t^3}=\frac{p}{s^2},
$$
using $t^2-st+p=0$. For the joint affinity the numerator after
multiplication by $(1+a^3)(1+b^3)$ is
$\sum (pu+v)L_a L_b$. This is another cubic, so it suffices to
evaluate on (2). The result is $2\sqrt{AD}+e+k$,
which gives (1).

Let $r_0<r_1$ be the two conditional values of $R_t$ for (2).
They are distinct by the positive variance. If either endpoint
is zero or one the moment conditions force exactly the same
two-point distribution, since $R_t(R_t-r_1)^2$ or
$(1-R_t)(R_t-r_0)^2$ then has expectation zero. Otherwise
take the cubic Hermite interpolant to binary entropy $h$,
matching values and first derivatives at $r_0,r_1$. It majorizes
$h$ strictly off those points, since the interpolation remainder
is
$$
 \frac{h^{(4)}(\xi)}{24}(r-r_0)^2(r-r_1)^2,\qquad
 h^{(4)}(x)=-2x^{-3}-2(1-x)^{-3}\le-32 .
$$
The same bound holds at the endpoints by continuity. By (4) the
interpolant has the same expectation under all the contact laws
with the stated parameters. In fact we have the quantitative
inequality
$$
 I_{Q_t}(X;Y)-I_{Q_t^*}(X;Y)
       \ \ge\ \tfrac43\mathbb E_{Q_t}
                          [(R_t-r_0)^2(R_t-r_1)^2].          \tag{5}
$$
Equality in the minimum forces the distribution on the two
nodes with their prescribed weights. Since $R_t$ determines
the ray of $(u,v)$, every row is then proportional to one of
the rows in the two-row kernel. Its weight in either contact
scales by the cube of the proportionality constant. This proves
the simultaneous equality statement.

In particular every possible row structure for the two contacts
can be parameterized by a probability measure on $[0,1]$ with
the first **three** prescribed moments of $R_a$. Given a finite
such measure, choose the rays by $R_a$ and set their scales
using $Q_a(x)$ as above. The four polynomials
$v^jL_a^{3-j}$ span the binary cubics, so (4) implies (3).
Consequently the norm bound and both contacts hold. This
parameterization precedes the free choice of the mixing weight.

## 3. The binary posterior curvature has a single peak

Fix any strictly positive soft dictionary on binary $Y$ having
two distinct templates. Let $\theta$ be the conditional probability
of the higher label on a row of mean $r$, at the row optimum in
[RowGame](RowGame.md). Let $K(r)$ be the squared maximal correlation
of label and $Y$ on that row. It increases then decreases strictly
as $r$ runs from zero to one. This does not assume that the dictionary
is optimal for any particular row measure.

Indeed write its cubic as
$M(t)=(A+Bt)^3+(C+Dt)^3$ with $AD>BC$. As $t$ increases from
zero to infinity the row mean $r=t M'(t)/(3M(t))$ increases from
zero to one by the variance identity in
[binary_rows](binary_rows/README.md). The two label weights are
proportional to the two cubed terms, and the conditional probabilities
of $Y=1$ are $Bt/(A+Bt)$ and $Dt/(C+Dt)$ respectively. Computing
the variance ratio and setting $z=(A+Bt)/(C+Dt)$ gives
$$
      K(r)=\frac{z(A-Cz)(Dz-B)}
                   {(Az^2+C)(Bz^2+D)},\qquad B/D<z<A/C.
$$
The logarithm of the right side is strictly concave in $\ln z$,
since the logarithms of the two positive differences are strictly
concave and the logarithms of the two sums are convex. The value
vanishes at the endpoints. This proves the claim.

For example, fix the soft dictionary and the mean $m$ and compare
just the constant and the coordinate $Y$ with that dictionary,
at any $c>1$. Over all row measures the maximum of
$$
    \min\{h(m)-\mathbb E h(r),\mathbb E h(r)\}
                 - c[\mathbb E J_C(r)-h(m)]
$$
is attained on at most **two** rows. In fact allow the two hard
choices to mix with weight $y$ on $Y$. By minimax on the compact
convex set of row measures with mean $m$, an optimal measure must
maximize the integral of $g_y=(2y-1)h-cJ_C$ at an optimal $y$.
The sign of $g_y''$ is the sign of
$1-c-2y+6cK/(1+2K)$ by differentiating the cubic formula.
Thus $g_y$ is strictly concave, or it has a single strictly convex
interval between two strictly concave portions. The contacts of
any affine majorant number at most two. Apply the supporting line
to the concave envelope at $m$ for $0<m<1$, with trivial endpoint
cases. This reduction concerns only those two hard choices,
which need not control the original ratio.


## 4. A sharp binary uncertainty estimate for rounding

For an arbitrary binary label $V$ (both priors positive), let
$h_Y=\sum_y\sqrt{\Pr(y|0)\Pr(y|1)}$. Neither $X$ nor $Y$
needs to be binary in this section. With natural logarithms set
$$
    k(h)=\frac{\ln((1+1/h)/2)}{\ln 2},\qquad
    e=\Pr\{V\ne g(X,Y)\}
$$
where $g$ chooses the more likely posterior label at each cell.
For $0<h_Y\le1$ we have
$$
      I(X;Y|V)+I(V;Y|X)\ \ge\ 2(\ln2) k(h_Y)\, e .           \tag{6}
$$
There is a rowwise version of (6) with the first information
replaced by its row divergences. The coefficient in this rowwise
statement is the best possible function of $h_Y$ alone.

Here is the proof. Put $u=2^{k(h_Y)}\ge1$. For $v,w\ge0$ and
$0\le t\le1$, the bound
$$
       [e^{h(t)}v^{1-t}w^t u^{\min(t,1-t)}]^2
                    \le v^2+w^2+(4u-2)vw                    \tag{7}
$$
follows by assuming $v\ge w$. The maximum is on $t\le1/2$
and equals $(v+uw)^2$ if $v\ge uw$, otherwise $4uvw$.
The extra coefficient needed in the first case is at most
$3u-1/u\le4u-2$. This also proves the endpoint cases by continuity.

For a row $x$ let $Q$ be the conditional law of $V,Y$,
$\pi_i=Q(V=i)$ and $b_i(y)=\Pr(Y=y|V=i)$ the original
conditional distributions. The row contribution to the left
side of (6) equals
$$
       D_{\rm KL}(Q\Vert\pi b)+I_Q(V;Y).
$$
For each $y$ use (7) with $t=Q(V=1|y)$,
$v=\pi_0\sqrt{b_0(y)}$, $w=\pi_1\sqrt{b_1(y)}$. The sum over $y$
of the right side in (7) is one since $(4u-2)h_Y=2$.
The log-sum inequality therefore gives (6) at this row.
Explicitly, the row cost minus $2\ln(u)$ times its prediction
error is the divergence of $Q_Y$ from the subprobability given
by the left side of (7). Averaging proves (6).

For sharpness of the row inequality take $b_0,b_1$ with disjoint
atoms of mass $1-h_Y$ and a common atom of mass $h_Y$. Use equal
row priors and the distribution on $Y$ given by the right side
of (7), so the common atom has mass $u h_Y$. Take $t$ equal to
$1/2$ there and the forced label elsewhere. There is equality
throughout. This row can be realized as a sufficiently small
part of a source with the stated conditional marginals.

For two optimal contacts the Gibbs formula gives
$$
   T-\tau\le3\mathbb E[-\ln\max_i\Pr(V=i|Z)]\le6(\ln2)e ,
$$
first using the fitted parameters before refitting the hard code,
then the chord of the negative log on $[1/2,1]$. Consequently
$$
          T\le(1+3/k(h_Y))\tau\qquad(0<h_Y<1).
$$
The analogous bound using $h_X$ holds as well. Zero affinity
already implies a deterministic latent. In particular a binary
optimizer with ratio above $c>1$ requires
$$
            \min(h_X,h_Y)>\frac1{2^{1+3/(c-1)}-1}.
$$
This separates a genuine overlap requirement from the opposite
one given by [Merging](Merging.md), which implies
$\min(h_X,h_Y)^2<2/(1+c)$ for a ratio above $c$. These tests
alone leave a substantial middle range.

