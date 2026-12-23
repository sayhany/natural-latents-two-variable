# Geometry at a continuum of error weights

In the original problem write $Z=(X,Y)$ and
$$
 M=I(X;Y|V),\qquad B=I(V;X|Y)+I(V;Y|X).
$$
We use natural logs. Define for $t\ge1$
$$
 f(t)=\min_{V\text{ finite}}(M+tB),\qquad
 \rho=\frac{t}{1+t},\quad b=1+\rho.
$$
Thus $f(1)=\tau$ by the finite reduction. Only the auxiliary
stochastic optimum changes with $t$. Throughout, $T$ is the
deterministic optimum for the original error $M+B$.
The results here are paper proofs building on the contact and
replica methods of [Lorell, Benson, Gillen and Olson](../../README.md).
The new ingredients include a common reference measure for two
contacts, a Dirichlet estimate for its second moments and the
combination of bounds at different weights.

## 1. The weighted envelope and its contacts

Work on a connected support $S$, dropping unused symbols. One has
$$
 f(t)=t\Psi(p)-\operatorname{cav}_S F_t(p),\qquad
 F_t(q)=(1+2t)H(q)-(1+t)[H(q_X)+H(q_Y)].                     \tag{1}
$$
Here $\Psi=2H(p)-H(p_X)-H(p_Y)$. Indeed
$M+tB=I(X;Y)+(1+2t)I(V;Z)-(1+t)(I(V;X)+I(V;Y))$.
The concave envelope on the support simplex is the maximum
of average $F_t$ over probability mixtures. Compactness of
the convex hull of the graph gives attainment. Affine
dependences of active components allow reducing to $|S|$
positive weights. Merge duplicates.

There is a common $w>0$ on $S$, zero elsewhere, such that
$$
 \sum_{xy}w_{xy}u_x^{1/b}v_y^{1/b}\le1
           \quad (u,v\text{ probability vectors}),\qquad
               P=w P_X^{1/b}P_Y^{1/b}                        \tag{2}
$$
for every active component $P$. To see this take an affine
majorant supporting the concave envelope at the relative
interior point $p$, and write it as
$-(1+2t)\sum q_z\ln w_z$. The first inequality follows by
maximizing
$H(q)+\mathbb E_q\ln(wu^{1/b}v^{1/b})$ over $q$ supported on
$S$, since the maximizing $u,v$ for fixed $q$ are the marginals.
For the active components equality must hold in the majorant.
The Gibbs formula gives the contact equation in (2). Conversely
every mixture of contacts of one such $w$ is optimal.

All contacts have full support on $S$. In a maximizing pair
$P_X,P_Y$ for (2), any missing marginal coordinate adjacent
to a positive one could be given mass $\epsilon$ by dilution
of the old marginal. This gains order $\epsilon^{1/b}$
and costs order $\epsilon$. Connectivity and (2) finish the proof.
The component satisfies
$\mathbb E_P fg\le\|f\|_{b,P_X}\|g\|_{b,P_Y}$
for nonnegative $f,g$, by normalizing their $b$th powers in
(2). The second-order expansion around constants gives maximal
correlation at most $\rho$, as in [the tree argument](../Trees.md).
In particular for every pair of real fields on the two sides
$$
   2\operatorname{Cov}_P(U,V)\le
                   \rho(\operatorname{Var}_P U+\operatorname{Var}_P V).
                   \tag{3}
$$

## 2. A common reference measure

Let $P,R$ be distinct contacts. Set
$$
 f=(R_X/P_X)^{1/(2b)},\qquad g=(R_Y/P_Y)^{1/(2b)},\qquad
 U=f-1,\quad V=g-1
$$
within the pair calculations. The two fields $f,V$ here are
unrelated to the weighted value function and the latent. Then
$$
 R=P f^2g^2,\qquad
 \mathbb E_P[g^2|X]=f^{2\rho},\quad
 \mathbb E_P[f^2|Y]=g^{2\rho}.                               \tag{4}
$$
Use lowercase $x,y$ for the following functions of $X,Y$:
$$
 x=\frac{f^2-1}{f^2+1},\quad y=\frac{g^2-1}{g^2+1},\qquad
 dP=(1-x)(1-y)d\nu,\qquad dR=(1+x)(1+y)d\nu.
$$
On $(-1,1)$ put
$$
 T_x=\tanh(\rho\operatorname{atanh}x),\quad
 L_x=1-\sqrt{1-x^2},\quad z=\frac{L_x}{x}
       =\tanh(\tfrac12\operatorname{atanh}x)
$$
with $z=0$ at zero, and define $T_y,L_y,v$ in the same way.
The function $T_x$ is distinct from the hard optimum $T$.
By (4), taking conditional means under the common finite measure
$\nu$ gives
$$
      \mathbb E_\nu[y|X]=T_x,\qquad \mathbb E_\nu[x|Y]=T_y,
      \qquad \int(x+y)d\nu=0 .                                \tag{5}
$$
For example $(1+\mathbb E_\nu[y|X])/(1-\mathbb E_\nu[y|X])
=f^{2\rho}$. Swapping $P,R$ just negates $x,y,z,v$.

Omit $d\nu$ in integrals and write an overbar for the average
over the two orientations of the pair, using the corresponding
fields in each orientation. Define
$$
 s_P=-\mathbb E_P(U+V),\quad s_R=-\mathbb E_R(f^{-1}+g^{-1}-2),
 \quad k=2-\mathbb E_P(f^2+g^2),\quad
 s=\overline{\mathbb E_P(U^2+V^2)},\quad J=\mathbb E_P U^2 V^2.
$$
Then $k,J$ are symmetric, and direct expansion gives
$$
 \begin{aligned}
 s&=s_P+s_R-k=2\int(L_x+L_y),& k&=4\int xy,\\
 J&=4\int L_xL_y,&s_P-s_R&=-2\int(L_x T_x+L_y T_y),\\
 4\mathbb E_P UV&=J+k+2(s_P-s_R),&
 h:=\sum\sqrt{PR}&=1-(2s+k-J)/4.                             \tag{6}
 \end{aligned}
$$
In particular $\int1=1-k/4$. For these identities use
$(1-x)U=x-L_x$ and $(1-x)U^2=2L_x$. Distinctness gives $s>0$,
since equal marginals would give identical contacts.
We normalize the variables as follows:
$$
 r=k/s,\qquad j=J/s^2,\qquad e=J/s=sj,\qquad d=(s_P-s_R)/s.
$$
The two orientations have
$\mathbb E_P(U^2+V^2)=s(1+d)$ and $\mathbb E_R$ of the
reversed sum equals $s(1-d)$.

## 3. A uniform fourth-moment estimate

**Theorem.** Write $\theta=2\rho-1$ and
$\epsilon=\theta/(5+2\rho)$. For every such pair,
$$
 \begin{gathered}
 0<s\le2,\quad 0<e\le1,\quad
 2\rho-\theta e\le r\le2\rho,\qquad
 d^2\le\epsilon^2 e(2-e),\\
 j\le\frac{(1+r)^2+d^2}{8},\qquad
 r^2\le (16-4sr)j(1-e/2)^2 .                               \tag{7}
 \end{gathered}
$$
Equivalently $J\le(s_P^2+s_R^2)/4$. At $\rho=1/2$ one has
$r=1$ and $s_P=s_R=s$, giving the familiar estimate $J\le s^2/2$
for the unweighted problem.

**The Dirichlet estimate.** The upper bound $k\le2\rho s$ follows
from $|T_x|\le 2\rho |z|$ by concavity of $\tanh$ on the positive
half-line. Also $e\le1$ since $2L_xL_y\le L_x+L_y$.
The key inequality for the other direction is
$$
 x(T_x-z)\ \ge\ \theta\left[L_x(1-L_x)
                         +(x-T_x)(\operatorname{atanh}x-x)\right].
                         \tag{8}
$$
By evenness take $u=\operatorname{atanh}x\ge0$. Subtract the right
side and use $L_x(1-L_x)=x(x-z)$. The result is
$(1-\theta)x(T_x-z)-\theta u(x-T_x)$. Clearing positive factors
reduces nonnegativity to
$$
 2(1-\theta)\sinh(u/2)\sinh(\theta u/2)
       \ge\theta u\sinh((1-\theta)u/2),
$$
which follows from $\sinh v\ge v$ and monotonicity of
$\sinh(v)/v$ for $v\ge0$.

Set $A(x)=\operatorname{atanh}x-x$. Since
$A'(x)=L'(x)^2$, Cauchy–Schwarz along an interval gives
$$
       (x-y)(A(x)-A(y))\ge(L_x-L_y)^2.
$$
Sum (8) over both sides and integrate. By (5) the sum of the
terms involving $A$ integrates to the integral of the left side
of this last inequality. Hence
$$
 (k-s)/2\ \ge\ \theta\int
 [L_x(1-L_x)+L_y(1-L_y)+(L_x-L_y)^2]
       =\theta(s-J)/2 .
$$
This proves $r\ge 2\rho-\theta e\ge1$. The two expectation formulas
in (6) and $s=s_P+s_R-k$ give $s\le4-k$, so $s\le2$.

**Asymmetry.** We use the scalar squeeze
$$
 (1-\rho)L_x T_x\le T_x-\rho x
       \le\tfrac23(1-\rho^2)L_x T_x,\qquad x\ge0.             \tag{9}
$$
For the first inequality substitute $x=\tanh u$ and clear
denominators. It becomes
$(1-\rho)\sinh(\rho u)\ge \rho\sinh((1-\rho)u)$.
For the other inequality the corresponding expression is
$$
 \begin{split}
 &(2\rho-1)(1-\rho)\sinh((1+\rho)u)\\
 &\quad +(2\rho+1)(1+\rho)\sinh((1-\rho)u)
                   \ge4(1-\rho^2)\sinh(\rho u).
 \end{split}
$$
Use Jensen on $v\mapsto\sinh(\sqrt v\,u)/\sqrt v$, convex on
$[0,\infty)$ by the power series, with weights
$(2\rho-1)/(4\rho),(2\rho+1)/(4\rho)$ on
$(1+\rho)^2,(1-\rho)^2$. Their mean is $\rho^2$.

Thus $T_x-\rho x=\kappa_x L_x T_x$ with $\kappa_x$ between the
two coefficients in (9), valid also at negative $x$ by symmetry.
By (5), $\int(\kappa_x L_x T_x+\kappa_y L_y T_y)=0$.
Divide by the midpoint of the two coefficients and subtract from
the unweighted expression. The remaining multipliers have absolute
value at most $\epsilon$. Under the probability weights $2L_x/s$
and $2L_y/s$ on the two copies of $\nu$, the mean of the absolute
$T$ values is at most $\sqrt{e(2-e)}$. In fact
$L(T_x)\le\mathbb E_\nu[L_y|X]$ by convexity. The weighted mean
of $L(T_x),L(T_y)$ is at most $J/s=e$, so the assertion follows
by concavity and monotonicity of $\sqrt{l(2-l)}$ on $[0,1]$.
Equation (6) now proves the estimate on $d$.

**Fourth moments.** By (3),
$$
 2\mathbb E_P UV \le \rho\mathbb E_P(U^2+V^2)
                       +(1-\rho)s_P^2/2.
$$
Average this and its reverse, then use (6) to get
$J+k\le2\rho s+(1-\rho)(s_P^2+s_R^2)/2$.
Substitute $k\ge 2\rho s-\theta J$ and cancel $1-\rho>0$
to obtain the upper estimate on $J$.

For the last inequality, $k\ge s>0$ implies $J>0$.
The identities $x^2=L_x(2-L_x)$ and
$(2-L_x)(2-L_y)\le(2-\sqrt{L_x L_y})^2$ imply
$$
                     \int x^2 y^2\le J(1-e/2)^2 .            \tag{10}
$$
Indeed under weights $4L_xL_y/J$ the expectation of
$1/\sqrt{L_xL_y}$ is at most $s/J$. Apply Jensen to
$(1-1/(2t))^2$, increasing and concave on $[1,\infty)$.
Cauchy–Schwarz gives $k^2\le16(1-k/4)\int x^2y^2$ and finishes
the proof of (7). $\square$

## 4. Separation of the two marginal laws

Use the marginal quantities of [the harmonic comparison](../../README.md)
$$
 V_X=\sum_i\frac{(P_X(i)-R_X(i))^2}{2(P_X(i)+R_X(i))},
 \qquad S=\frac{V_X}{1+V_X}+\frac{V_Y}{1+V_Y}.
$$
By (5), $V_X=\int(x+T_x)^2/(1+xT_x)$.
Since $xT_x\in[0,1]$, this gives both
$$
 V_X\ge 2\int x T_x=k/2,\qquad
 V_X\ge 4\int \frac{xT_x}{1+xT_x}
       \ge \frac{k^2}{k+4J(1-e/2)^2}.                       \tag{11}
$$
The final step is Cauchy–Schwarz and
$\int x^2 T_x^2\le\int x^2y^2$ followed by (10).
Both bounds apply also to $V_Y$, and hence $S\ge2v/(1+v)$
with $v$ the larger of the two lower bounds in (11).
