# Coupled posterior draws and a finite subset theorem

A cost for a whole posterior vector can be obtained by optimizing
over couplings of its draws. For a general affinity matrix the
cost need not be concave. Even so, a sharp comparison with the log
of the largest posterior probability reduces to **uniform laws
on subsets**. The test has an extension to groups of labels and a
sharp row constant for any number of separated labels.

The [overlap inequality](Posterior.lean) is in Lean. The optimization
and subset theorems below are mathematical proofs. We use natural
logarithms. See also the earlier [binary inequality](BinaryContacts.md),
Section 4.

## 1. An information budget allowing arbitrary dependence

Let $Z=(X,Y)$ and let $U,V$ be any two labels, with possibly different
alphabets. For a label $V$ put $M_V=I(X;Y|V)$ and
$B_{X,V}=I(V;Y|X)$. Put $b_i=\Pr(Y=\cdot|U=i)$ and
$d_j=\Pr(Y=\cdot|V=j)$. If $A_{ij}>0$ satisfies
$$
              A_{ij}\sum_y\sqrt{b_i(y)d_j(y)}\le 1 ,
$$
then
$$
 \mathbb E\ln A_{UV}\le
 \tfrac12(M_U+B_{X,U}+M_V+B_{X,V})+I(U;V|Z).                \tag{1}
$$
The proof applies Gibbs' inequality on $(U,V,X,Y)$ with the
subprobability
$$
 p(x)\Pr(U=i|x)\Pr(V=j|x)A_{ij}\sqrt{b_i(y)d_j(y)}.
$$
The normalization follows by summing first over $y$. There is no
conditional independence or contact hypothesis. In particular
conditioning on a single row in the log-sum proof yields the
corresponding rowwise inequality with conditional mutual information
and row divergences.

For two copies of the same latent, write $r=r(Z)$ for their
common posterior law and $\eta_Z$ for the coupling we choose at the
cell. For a symmetric positive-entry matrix $A$ define
$$
  \Phi_A(r)=\max_{\eta\in\Pi(r,r)}
       \left[\mathbb E_\eta\ln A_{ij}-D(\eta\Vert r\otimes r)\right].
$$
With $A_{ij}=1/\sum_y\sqrt{b_i(y)b_j(y)}$ or any positive lower
bound, (1) gives
$$
                   M+B_X\ge\mathbb E\Phi_A(r(Z)).             \tag{2}
$$
Zero affinities allow any finite entry. Such a pair never occurs
at positive posterior weights on the same cell. The independent
coupling gives the simpler expectation $\sum r_i r_j\ln A_{ij}$.

**A joint version.** Use the same coupling and let $P_i$ denote
the conditional law of $Z$ given $V=i$. Put
$$
   K_{ij}=\| (P_i P_j)^{1/4}\|_{2\to2}
$$
for the matrix on $X,Y$ with entrywise powers. Write
$B=B_X+B_Y$. For any positive $A_{ij}\le1/K_{ij}$,
$$
                    M+B\ge 2\mathbb E\Phi_A(r(Z)).            \tag{3}
$$
Indeed writing $Q$ for the conditional law given $(U,V)=(i,j)$,
$$
 \mathcal J_{ij}(Q)=\frac{D(Q\Vert P_i)+D(Q\Vert P_j)}2+
                          I_Q(X;Y)\ge-2\ln K_{ij}.
$$
Apply Gibbs with the subprobability proportional to
$(P_iP_j)^{1/4}\sqrt{Q_X Q_Y}$ divided by $K_{ij}$,
as in the [joint charge](../JointPrice.lean). Expanding by the
chain rule gives exactly
$$
 \mathbb E\mathcal J_{UV}(Q)=M+B+2I(U;V|Z)-I(U;V|X)-I(U;V|Y).
$$
This extends the [independent replica calculation](../Olson/Replica.lean)
of Olson. Dropping the last two terms gives (3).

## 2. Variational and concavity properties

For any probability vector $r$,
$$
  \boxed{\displaystyle \Phi_A(r)=
    \min_{v\in\Delta}\{\ln(v^\top A v)+2D(r\Vert v)\}.}        \tag{4}
$$
For fixed $v$ the gap between the right objective and the
coupling objective is
$D(\eta\Vert (v_i A_{ij}v_j/(v^\top Av))_{ij})$. Conversely, a
minimizer exists by lower semicontinuity. It is supported precisely
on the support of $r$, since removing other coordinates and rescaling
strictly improves the value. The objective is invariant under positive
rescaling of $v$ if $D$ is interpreted as the sum of log ratios.
Stationarity gives $r_i=v_i(Av)_i/(v^\top A v)$, so the displayed
matrix has the required marginals and gives equality. Equivalently
(4) is symmetric matrix scaling or entropy-regularized transport.
The formula is continuous also on faces. For the upper limit
approximate any trial $v$ by a positive one and use continuity in
$r$. For the lower limit use compactness and lower semicontinuity.

One has the exact criterion
$$
 \Phi_A\text{ concave}\ \Longleftrightarrow\
 (v^\top A v)^{1/2}\text{ concave on the positive cone}
 \ \Longleftrightarrow\ A\text{ has one positive eigenvalue}.  \tag{5}
$$
For the first reverse implication, a concave homogeneous function
is the infimum of its tangent linear forms $c\cdot v$. These
have positive coefficients here. For every such form
$\inf_v(\ln(c\cdot v)+D(r\Vert v))=\sum r_i\ln c_i$
by Gibbs with equality at $v_i\propto r_i/c_i$. Thus (4)
becomes an infimum of affine functions. Conversely for every
positive $v$,
$$
 \ln\sqrt{v^\top A v}=\max_r\{\Phi_A(r)/2-D(r\Vert v)\},
$$
by taking $r_i=v_i(Av)_i/(v^\top A v)$. Joint convexity of
relative entropy shows log concavity if $\Phi_A$ is concave.
Positive homogeneity of degree one upgrades log concavity to
concavity by normalizing the two vectors to level one. For the
eigenvalue criterion the Hessian sign is the sign of
$(v^\top A v)A-(Av)(Av)^\top$. A second positive direction
would give a positive vector of the quadratic form on
$(Av)^\perp$ in the sense of positive value, violating that
sign. With a single positive eigenvalue, the form is nonpositive
on that hyperplane and projection along $v$ gives the result.

For example take unit vectors $(1,0),(4/5,3/5),(3/5,4/5)$
in the nonnegative quadrant. Squaring entries gives three laws.
For their reciprocal affinities the determinant is negative,
so the positive-entry matrix of positive trace has two positive
eigenvalues. Thus (5) is a real restriction.


## 3. Sharp uniform subset test

Suppose $A_{ii}=1$ and $A_{ij}\ge 1$ for all pairs. Write
$u_S$ for the uniform law on $S$ and $n$ for the number of
coordinates.

**Theorem.** If $1/(m+1)\le a\le1/m$, $m<n$ and
$\|r\|_\infty\le a$, there are $|S|=m$ and $j\notin S$ with
$$
 \Phi_A(r)\ \ge\ t\Phi_A(u_S)+(1-t)\Phi_A(u_{S\cup\{j\}}),
 \qquad t=m((m+1)a-1).                                      \tag{6}
$$
Thus for $n\ge2$ the largest constant in
$\Phi_A(r)\ge\chi_A\ln(1/\|r\|_\infty)$ is exactly
$$
 \chi_A=\min_{|S|\ge2}\frac{\Phi_A(u_S)}{\ln |S|},\qquad
 \Phi_A(u_S)=\ln\inf_{v>0}
      \frac{v^\top A_{SS}v}{|S|^2(\prod_{i\in S}v_i)^{2/|S|}}.   \tag{7}
$$
The last infimum is on the coordinates of $S$. The formula for
$\chi_A$ follows from (6), convexity of $-\ln a$, nonnegativity
of $\Phi_A$ and testing each uniform distribution. Formula (4)
gives the capacity expression in (7).

**Proof of (6).** Choose a minimizing pair $(r,v)$ for the
objective in (4) under the cap on $r$, with as few partially
filled coordinates ($0<r_i<a$) as possible. If $i,j$ are both
partially filled, differentiating in $r$ gives
$r_i/v_i=r_j/v_j$. Transfer mass between the two coordinates of
$v$, changing $r$ in this same ratio, up to the cap or zero.
The divergence is constant. The quadratic form is concave along
this segment since $A_{ii}+A_{jj}-2A_{ij}\le0$. An endpoint
is at least as good, contradicting minimality of the count.
Reciprocal integer caps are now settled. Otherwise $r$ equals
$a$ on a set $S$ of size $m$ and has one remaining mass on $j$.

Write $v=(\theta w,1-\theta)$ on $S,\{j\}$ with $w$ a positive
probability on $S$, and write
$D=w^\top A_{SS}w$, $B=w^\top A_{Sj}$. For $i\in S$,
moving mass of $r$ from $i$ to $j$ cannot improve the objective.
Thus $r_i/v_i\le r_j/v_j$. The stationarity identity in (4)
gives $(Av)_i\le(Av)_j$. Averaging this over $w$ shows
$$
 \theta D+(1-\theta)B\le\theta B+(1-\theta).
$$
So $D\le B\le B^2$. The reduced matrix
$A'=\left(\begin{smallmatrix} D&B\\ B&1\end{smallmatrix}\right)$
has just one positive eigenvalue. By (5) the function
$$
  L(\lambda)=2\lambda D_{\rm KL}(u_S\Vert w)
                 +\Phi_{A'}((\lambda,1-\lambda))
$$
is concave. This gives an upper bound on
$\Phi_A((\lambda u_S,1-\lambda))$, by restricting the trials in
(4) to those proportional to $w$ on the first group. There is
equality at $\lambda=ma$ by our choice of $v$. Taking the chord
of $L$ through $m/(m+1)$ and $1$ proves (6). This proof of (6)
also works for varying positive diagonals with
$A_{ij}\ge\max(A_{ii},A_{jj})$. Replace $1$ in the reduced
matrix by $A_{jj}$, so that $D A_{jj}\le B^2$.

**Grouped labels.** For any partition of the coordinates into groups,
let $R$ denote the pushforward of $r$ to the groups. For each
fixed $R$,
$$
    \min_{r\mapsto R}\Phi_A(r)=
       \min_{J\text{ transversal}}\Phi_{A_{JJ}}(R).          \tag{8}
$$
In fact for fixed $v$ the best divergence in (4) is the divergence
of $R$ from the group masses of $v$, by using the same conditionals.
For fixed group masses, transfer within a group as above to minimize
$v^\top A v$ at a vertex. Thus one representative per group
suffices. In particular (6) and (7) apply to the uncertainty of
the group label with the minimum over subsets meeting each group
at most once. The distribution on members within a group may
depend arbitrarily on the cell.

## 4. A sharp bound for separated dictionaries

Suppose the affinities in (1) between different labels are all
at most $h\in(0,1]$. Use the comparison matrix with diagonal one
and off-diagonal $\lambda=1/h$. By symmetry the uniform law on
$k$ entries has cost
$$
  \ell_k=\ln\left(\lambda-(\lambda-1)/k\right).
$$
Indeed the coupling proportional to $A$ on the square has uniform
marginals and gives equality for uniform $v$ in (4). The function
$\ln(\lambda-(\lambda-1)e^{-x})$ is concave and vanishes at zero.
Consequently $\chi=\ell_n/\ln n$ for $n\ge2$, and
$$
  M+B_X\ \ge\
  \mathbb E[\text{linear interpolation of }\ell_k
                  \text{ at }1/k\text{ evaluated at }\max r_i]
  \ \ge\ \chi\,\mathbb E[-\ln\max_i r_i].                     \tag{9}
$$
Here the interpolating variable runs from $1/n$ to $1$. With
separation only between groups this applies with $n$ the number
of groups and the maximum taken over group masses. With separation
of the $K_{ij}$ in (3), the right side of (9) can be doubled when
the left is replaced by $M+B$. For instance, for an optimal latent
with $n$ distinct labels, taking the largest posterior label gives
$T\le(1+3/\chi)\tau$ for $\chi>0$ in the one-sided case, and
$T\le(1+3/(2\chi))\tau$ in the joint case. This uses the
fixed-predictor comparison
$T\le\tau+3\mathbb E[-\ln\max r_i]$ from
[the operator formulation](Operators.md).

**Sharpness of the one-sided coefficient.** For $0<h<1$ give
each conditional law $b_i$ a common point of mass $h$ and a
different private point of mass $1-h$. In one exceptional row
let $Q$ be the joint law of the label and $Y$ obtained as follows.
With probability $p=(n-1+h)/n$ observe the common point and
use the uniform posterior. At each private point put mass
$(1-h)/n^2$ and the corresponding point posterior. The label
is uniform on this row. Couple the two draws at the common point
proportionally to $A_{ij}$, and identically at every other point.
This gives exactly the reference law in (1) within this row, and
the coupling is optimal in (4). The row cost is $p\ell_n$ and the
row expectation of negative log maximum is $p\ln n$.

To attain the coefficient as a limit with the *true* conditional
laws $b_i$, assign mass $\varepsilon$ to this row and give each
of $n$ other rows mass $(1-\varepsilon)/n$, fixed label $i$ and
conditional law
$(b_i-\varepsilon Q_{Y|i})/(1-\varepsilon)$.
These are probability vectors for small $\varepsilon>0$ and
their divergences to $b_i$ are $O(\varepsilon^2)$ by Taylor's
formula on the same support. This proves sharpness for (9).
No assertion of optimality of these labels in the natural latent
problem is needed or implied. When $h=1$ independent labels
already give sharpness.


## 5. More draws and real exponents

For integer $k\ge2$ take $k$ coupled draws given each cell, with
each marginal $r$. Write
$$
 h_{i_1\ldots i_k}=\sum_y\prod_{\nu=1}^k b_{i_\nu}(y)^{1/k},
 \quad Z_A(v)=\sum_{i_1,\ldots,i_k} A_{i_1\ldots i_k}
                 \prod_{\nu=1}^k v_{i_\nu}.
$$
If $A$ is symmetric in its slots with $0<A\le1/h$ entrywise,
the exact analogue of (2) is
$$
 \begin{split}
 M+(k-1)B_X&\ge\mathbb E\Phi_A^{(k)}(r),\\
 \Phi_A^{(k)}(r)&=\max_{\eta\in\Pi_k(r)}
  \big(\mathbb E_\eta\ln A-D(\eta\Vert r^{\otimes k})\big)
  =\min_v\big(\ln Z_A(v)+kD(r\Vert v)\big).                  \tag{10}
 \end{split}
$$
Use the product of the $k$ row priors, times $A$ and the geometric
mean of the $k$ conditional laws in the reference subprobability.
Expanding gives the same calculation as (1). The gap identity in (4)
holds with $k$ coordinates, and the stationary condition sets the
common marginal to $r$. The criterion by concavity of $Z_A^{1/k}$
in (5) works verbatim.

For a bound $h\in(0,1]$ on **all nonconstant tuples** take
$\lambda=1/h$, $Z(v)=\lambda(\sum v_i)^k-(\lambda-1)\sum v_i^k$.
This has concave $k$th root on the simplex, hence on the cone by
homogeneous extension. Therefore the capped minimum is at a vertex,
and the chord argument uses ordinary concavity. The analogue of (9)
holds with the budget in (10) and
$$
                 \ell_j=\ln(\lambda-(\lambda-1)j^{1-k}).     \tag{11}
$$
As before the uniform cost follows by symmetry, and the quotient
by $\ln j$ decreases. Sharpness holds with the same erasure
dictionary by putting mass $1-(1-h)n^{1-k}$ on the common point
in the exceptional row, and $(1-h)/n^k$ on each private point.
At the common point couple the draws proportionally to the tensor
with constant tuples weighted by 1 and all others by $1/h$.

In fact a direct criterion works for **every real $k>1$**.
It suffices that for all $s_i\ge0$ one has
$$
 \sum_y\left(\sum_i s_i b_i(y)^{1/k}\right)^k-\sum_i s_i^k
     \ \le\ h\left[(\sum_i s_i)^k-\sum_i s_i^k\right].       \tag{12}
$$
To see this let $s$ be the row prior, $t_i(y)=s_i b_i(y)^{1/k}$
and $p_y$ the row law. Then $\sum_y Z(t(y))\le1$ by (12).
The row cost for $M+(k-1)B_X$ is the row expectation of
$$
     \ln p_y+k\sum_i r_i(y)\ln\frac{r_i(y)}{t_i(y)}
    \ \ge\ \ln\frac{p_y}{Z(t(y))}
                  +\min_v(\ln Z(v)+kD(r(y)\Vert v)).
$$
The log ratio has nonnegative expectation. Concavity of the
minimum follows from the tangent argument of (5), since $Z^{1/k}$
is positive and concave on the simplex, homogeneous on the cone and
has positive partial derivatives at interior points. The uniform
cost on $d$ coordinates is
$$
 \ell_d^*=\ln\min_{v\in\Delta_d,\ v>0}
      \frac{\lambda-(\lambda-1)\sum_i v_i^k}
           {d^k(\prod v_i)^{k/d}}.                            \tag{13}
$$
The sharp coefficient is $\min_{2\le d\le n}\ell_d^*/\ln d$ by
concavity and the same chord argument as in (6).

For $k\ge2$ one has $\ell_d^*=\ell_d$ from (11). Indeed
$\ln Z(\exp x)$ is convex. To see this, with $u_i=\exp x_i$ and
$U_i=\sum_{j<i}u_j$, use the identity
$$
 (\sum_i u_i)^k-\sum_i u_i^k
  =k(k-1)\sum_{i>1}u_i U_i
       \int_0^1\!\!\int_0^1(a u_i+b U_i)^{k-2}\,da\,db.       \tag{14}
$$
Every integrand times its prefactor is log convex, as is any
positive sum or integral by Hölder. Now symmetrize the $x_i$ in
(13). For $1<k<2$ one can evaluate (13) by a single variable.
At any minimizer,
$$
       v_i[\lambda-(\lambda-1)v_i^{k-1}]=Z(v)/d.            \tag{15}
$$
This follows by differentiating the scale-invariant expression
$\ln Z(v)-(k/d)\sum_i\ln v_i$ on the cone at $\sum v_i=1$.
There are at most two roots and the larger, if distinct, occurs
only once. Indeed varying two equal larger coordinates by
multiplicative factors $e^t,e^{-t}$ gives second derivative
$2k v_i[\lambda-k(\lambda-1)v_i^{k-1}]/Z(v)<0$.
Thus try $v=(x,(1-x)/(d-1),\ldots)$ with $x\ge1/d$.
Equality $\ell_d^*=\ell_d$ need not hold below 2. For instance
$d=2$, $k=3/2$ and $\lambda=20$ make the uniform point a
strict local maximum along this variation.

Sharpness under (12) holds for all $k>1$ with the erasure dictionary,
for which (12) is an identity. In the exceptional row use a
minimizing $v$ in (13) as the prior on the selected $d$ labels.
Give the common point mass $h Z(v)$ and uniform posterior, and
the private points masses $(1-h)v_i^k$ and point posteriors.
These choices reproduce $v$ by (15), and every inequality in
the row argument is tight. Embed this row with weight
$\varepsilon$ and complete with single-label rows exactly as
in Section 4, using proportions $v_i$ in place of $1/n$.
If $d<n$, extra unused labels can be omitted, or given additional
single-label rows of fixed total mass and their usual $b_i$.

**From pair affinities.** If $\sum_y\sqrt{b_i(y)b_j(y)}\le H$
for distinct $i,j$, then for **all real $k\ge2$** condition
(12) holds with $h=H^{2/k}$. In (14) substitute
$u_i=s_i b_i(y)^{1/k}$ and expand $u_i U_i$ as a sum of
$u_i u_j$ for $j<i$. Sum in $y$ and use Hölder with exponents
$k/2,k/(k-2)$, then Minkowski. Each term with the affine power
is bounded by
$$
  s_i s_j H^{2/k}\big(a s_i+b\sum_{l<i}s_l\big)^{k-2}.
$$
The case $k=2$ is immediate. An entrywise erasure bound on
mixed tuples or (12) itself can be stronger.

For $1<k<2$ an elementary sufficient choice is
$h=H^{2(k-1)^2/k}$. Set $p=k-1$ and $g(x)=(1+x)^p-1$.
The left side of (12) is
$$
 \sum_{i:s_i>0}s_i^k\mathbb E_{y\sim b_i}\,
 g\!\left(\sum_{j\ne i}\frac{s_j}{s_i}
                         (b_j(y)/b_i(y))^{1/k}\right).
$$
By Hölder the expected likelihood power is at most $H^{2p/k}$
(interpolate exponents $1/2,1$). Use Jensen for $g$ and
$g(\delta x)\le\delta^p g(x)$ for $0\le\delta\le1$, since
$g(x)/x^p$ is increasing, to get the claim. Sharpness for (12)
does not settle the best implication from pairwise constraints.

