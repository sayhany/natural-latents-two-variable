# Rényi radii and entropy-regularized transport

Here is a different form of the universal comparison on one alphabet.
It separates a part depending only on inner products from a part that
depends on orientations of the vectors. There is a simple explicit
upper bound when the inner products are bounded away from zero.
The statements here are paper proofs.

## 1. The two radii

Work in nats. Use $m=p_Y$, $r_x=p(Y\mid x)$ and average the rows
with weights $p_X(x)$. Choose any finite family of probability vectors
$u_y$ on the same label alphabet. Put
$$
 K_{yz}=\sum_i\sqrt{u_y(i)u_z(i)},\qquad
 L_{yzt}=\sum_i (u_y(i)u_z(i)u_t(i))^{1/3}.
$$
For a law $r$ on $Y$ let
$$
 \begin{aligned}
 A(r)&=\min_v\sum_y r_y D_{1/2}(v\Vert u_y),\\
 F(r)&=\min_v\sum_y r_y D_{2/3}(v\Vert u_y),\\
 D(r)&=\min_v\sum_y r_y[-\ln\max_i v_i^2u_y(i)] .
 \end{aligned}
$$
Here $D_\alpha(v\Vert u)=(\alpha-1)^{-1}\ln\sum_i v_i^\alpha u_i^{1-\alpha}$.
The letter $F$ in this note denotes a row cost, distinct from the
entropy functional of a joint law. The radii minimize in the **first**
argument. The last minimum is equivalently over assignments $f:Y\to\{i\}$
of $2H_r(f)+\sum_y r_y[-\ln u_y(f(y))]$, by fitting $v$.
One has $A\le F\le D$ and $F\le2A$. The first inequality is monotonicity
of Rényi divergence in its order, the second is sum versus maximum, and
the last follows by Jensen applied to the $4/3$ power of
$\sqrt{v_i/u_i}$ under $u$. All three radii are finite on the simplex.

The exact optima satisfy
$$
 \tau=I(X;Y)-\max_{\{u_y\}}\left[A(m)-\mathbb E_x F(r_x)\right],
 \qquad
 T=I(X;Y)-\max_{\{u_y\}}\left[A(m)-\mathbb E_x D(r_x)\right].
 \tag{1}
$$
For the proof start with the dictionary $C$ of [RowGame.md](RowGame.md).
For used $y$ its entries have the unique form
$C_{iy}=s_y^{2/3}u_y(i)^{1/3}$ with $s_y>0$ and $\sum_i u_y(i)=1$.
The normalization is $s^\top K s=1$. The row objectives become
$-H(r)-2\sum_y r_y\ln s_y$ plus $F(r)$ or $D(r)$ respectively.
The best common scale has cost
$$
 \min_{s^\top K s=1} -2\sum_y m_y\ln s_y =2H(m)-A(m).
 \tag{2}
$$
In fact let $v$ minimize $A(m)$, $a_y=\sqrt{u_y}$ and $z=\sqrt v$.
Maximizing $\sum m_y\ln\langle a_y,z\rangle$ over the nonnegative
unit ball gives
$z=\sum_y m_y a_y/\langle a_y,z\rangle$. This follows by taking the
directional derivative toward each point in the ball and using equality
in Cauchy–Schwarz. All inner products on the used coordinates are positive.
Now $s_y=m_y/\langle a_y,z\rangle$ has $\sum s_y a_y=z$ and attains
(2). For any other feasible $s'$, the weighted arithmetic-geometric
mean inequality applied to $s'_y/s_y$ gives
$\sum m_y\ln(s'_y/s_y)\le\ln\langle z,\sum s'_y a_y\rangle\le0$.
This proves (1). Positive homogeneous scales on unused letters can be
replaced by zero.

One can equivalently write the quantity minimized in the soft problem as
$$
 \underbrace{(H-A)(m)-\mathbb E_x (H-A)(r_x)}_{\text{depends only on }K}
       +\mathbb E_x [F(r_x)-A(r_x)] .                         \tag{3}
$$
Only the second term changes in the hard problem. The first is always
nonnegative, as shown below. For unit basis vectors $u_y=e_{g(y)}$
we have $A=H(g)$ and $F=D=2H(g)$, recovering the exact score of
a code depending only on $Y$. Allowing the full templates in (1)
is essential for the two-coordinate problem.

## 2. Transport between copies of a row

Let $\Pi_j(r)$ denote joint laws of $j$ letters having every marginal
equal to $r$. Then
$$
 \begin{aligned}
 A(r)&=\min_{\gamma\in\Pi_2(r)}
       \big[D_{\rm KL}(\gamma\Vert r^{\otimes2})-\mathbb E_\gamma\ln K\big],\\
 F(r)&=\min_{\eta\in\Pi_3(r)}
       \big[D_{\rm KL}(\eta\Vert r^{\otimes3})-\mathbb E_\eta\ln L\big].
 \end{aligned}                                               \tag{4}
$$
For $A$, the optimal transport is $\gamma_{yz}=s_y K_{yz}s_z$
with the scale of (2) at $m=r$. Its marginals are $r$. The objective
of any other finite-cost coupling exceeds its value by the KL divergence
to this optimizer. Its value is exactly $A(r)$ by (2).

For $F$, maximize the average log of
$z_y=\sum_i v_i^{2/3}u_y(i)^{1/3}$ over $v$. As in the proof of
[(1) for cubic forms](Cubic.md), set $t_y=r_y/z_y$ on positive
coordinates and zero elsewhere. Equality in Hölder implies
$v_i=(\sum_y t_y u_y(i)^{1/3})^3$ and $\sum_{yab} L_{yab}t_y t_a t_b=1$.
Consequently $\eta_{yab}=L_{yab}t_y t_a t_b$ has marginal $t_y z_y=r_y$.
The same divergence subtraction gives optimality and value
$3\sum r_y\ln(t_y/r_y)=F(r)$.

A useful lower bound involves only pairs. Write $A_{K^s}$ for the
two-marginal expression in (4) with entrywise $K^s$, without assuming
positive semidefiniteness of that power. Then
$$
 F(r)\ \ge\ 2 A_{K^{1/2}}(r)\ \ge\ A_K(r).                    \tag{5}
$$
Indeed Hölder gives $L_{yab}\le(K_{ya}K_{yb}K_{ab})^{1/3}$.
The optimal triple is symmetric. Its relative entropy from the iid law is
at least twice that of its two-letter marginal from $r^{\otimes2}$
by the chain rule and nonnegativity of conditional mutual information.
Apply (4). The final inequality follows by doubling the two-marginal
objective with half the potential. The diagonal coupling bounds
$A_K(r)\le H(r)$.

At the optimum in (1), the pair in (4) for $m$ can be sampled by
drawing two independent observations of $Y$ given the latent. In fact
$s_y a_y(i)=\sqrt{\pi_i} b_i(y)$ in the fitted dictionary. At each
row $x$, the triple in (4) for $r_x$ is exactly the conditional iid
triple of [the Markov identity](Cubic.md). These interpretations
follow either by substitution or by the two factorizations above.

## 3. A bound using the smallest affinity

Let $\kappa=\min_{y,z}K_{yz}$ on the used alphabet, with the minimum
taken at an optimal soft dictionary for (1). Then
$$
 \tau\ \ge\ \kappa\,I(X;Y)+\mathbb E_x(F-A)(r_x),
 \qquad
 T\ \le\ I(X;Y).
 \tag{6}
$$
For $\kappa>0$ the constant code alone therefore proves the ratio
bound $1/\kappa$ for this law. In particular any source with ratio
above two must have a pair of normalized columns with inner product
below $1/2$ at **every** optimal soft dictionary. One may delete
unused letters or apply the result within connected components.

Here is the differential form of the proof. Write
$P_{yz}=\gamma_{yz}/r_y$ on an interior law $r$ with $\gamma$ as
in (4). It is a reversible positive semidefinite Markov matrix by the
Gram representation. Differentiating $r_y=s_y(Ks)_y$ along the linear
path $r_y(1+tf_y)$ with $\mathbb E_r f=0$ gives
$d\ln s=(I+P)^{-1}f$. The inverse exists by positive semidefiniteness,
so this differentiation is justified by the implicit function theorem.
The solution $s$ is unique by strict concavity of $\sum r_y\ln s_y$
on the convex region $s^\top Ks\le1$. Since $\sum r_y\,d\ln s_y=0$,
the Hessian of the left side of (2) is $-2\langle f,(I+P)^{-1} f\rangle_r$
along this path. Thus
$$
 -d^2(H-A)[rf,rf]
  =\left\langle f,\frac{I-P}{I+P}f\right\rangle_r.            \tag{7}
$$

For $\kappa>0$, any two rows of $P$ have likelihood ratio with
maximum divided by minimum at most $\kappa^{-2}$. Indeed the factors
$s_z$ cancel and the entries of $K$ are in $[\kappa,1]$.
If this ratio ranges from $a$ to $b$, its mean under the second
row is 1. Convexity bounds the total variation by
$(b-1)(1-a)/(b-a)\le(\sqrt{b/a}-1)/(\sqrt{b/a}+1)$, using
$a+b\ge2\sqrt{ab}$. Identical rows are immediate. The oscillation
of $Pf$ is therefore at most $(1-\kappa)/(1+\kappa)$ times the
oscillation of $f$. Applying this to nonconstant eigenvectors puts
every eigenvalue on the mean-zero subspace below or equal to that
factor. For $\kappa=0$ the trivial bound 1 suffices.
It follows from (7) that $H-A-\kappa H$ is concave. The formula
extends to the boundary by continuity. For example $A$ is the minimum
of a lower semicontinuous objective on a compact simplex, and one can
approximate its minimizing center by positive centers for upper
semicontinuity. Jensen in (3) proves (6). The spectral constant in
(7) reaches $\kappa$ for two equal masses with off-diagonal affinity
$\kappa$.

This criterion only uses the fitted vectors, and the bound on the
ratio becomes weak when a single pair is almost orthogonal. In that
regime a useful universal theorem must also capture the improvement
from a nonconstant deterministic code.
