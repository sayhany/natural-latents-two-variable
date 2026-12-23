# Tilting the race while keeping the predictors fixed

Work with distinct positive contacts $P_i$ of a common weighted
optimum at $t\ge1$, on a connected support. Use [the weighted
rounding proof](../weighted/README.md) and its references for the
exponential race, the two powered predictors and the harmonic
inequality. Here $M=I(X;Y|V)$, $B=I(V;X|Y)+I(V;Y|X)$, $I=I(X;Y)$,
$Z=(X,Y)$, $r_i(z)=\Pr(V=i|Z=z)$, $u_i(x)=\Pr(V=i|X=x)$,
$v_i(y)=\Pr(V=i|Y=y)$ and $\pi_i=\Pr(V=i)$. All logarithms are
natural. We keep $u,v,\pi$ fixed while **changing the law used to
select the winner**. The point of this freedom is to improve the
contact-pair price. The following derivation is a paper proof.

## 1. A free parameter in the rounding proof

Choose $a\ge3$ and $g\ge a\ln\Gamma(1-1/a)-\gamma_{\rm Euler}$.
Let $\kappa$ be $3/25$ when $a<4$ and $39/275$ otherwise. Use
any strictly positive trial posterior $r'(z)$ in the shared
exponential race. Write
$d(r)=\mathbb E_Z(1-\sum_i r_i^2)$, $S_{\rm av}=\mathbb E_{Z,i,j} S_{ij}$
where $i,j$ are drawn independently from the **original** $r(Z)$,
and $S_{ij}$ is the marginal separation in
[Geometry](../weighted/Geometry.md), including $S_{ii}=0$.

The seed-averaged score, hence also the optimal deterministic
score $T$, satisfies
$$
 T+\kappa S_{\rm av}
 \le I+\mathbb E_Z\sum_i r'_i
  \left[3a\ln r'_i-\tfrac{3a+1}{2}\ln(u_i v_i)+\ln\pi_i\right]
                    +3g\,d(r').                              \tag{1}
$$
Here and below all trial posteriors and predictors are evaluated
at the corresponding observations. To check the scope of this claim,
consider the $X$ part of the proof in Section 1 of the
[weighted argument](../weighted/README.md). In its notation the cost
uses $-(3/2)\ln Q_A(u)+(1/2)\ln(\pi_A/u_A)$. The difference from
$2H(A|X,E)-H(A|E)/2$ is an integral of
$(3/2)D(q,f)+(1/2)D(q,b)$ with respect to the **original** measure
$\pi_i P_{iX}(x)d\Pr(E)$, where
$$
 q=\Pr(A=i|X=x,E)/u_i(x),\quad
 b=\Pr(A=i|E)/\pi_i,\quad f=Q_i(u(x))/u_i(x).
$$
This identity requires no assumption on the law of the label $A$:
sum the logarithmic terms, use $p_X(x)u_i(x)=\pi_i P_{iX}(x)$
and note that each of $q,b,f$ integrates to one after summation.
The harmonic lower bound for the integral only uses $f$ and the
original measure. It still gives $\kappa S_{\rm av}$ after both
sides are added. In the expected log loss the comparison of the
race with $Q(u)$ now gives
$aD(r'\Vert u)+g(1-\sum (r'_i)^2)$ at each cell, since the race
uses $r'$. Finally $A$ has law $r'$ at that cell. These substitutions
give (1).

Put
$$
 \eta=\frac{3a-1-2t}{6a(1+t)},\qquad \delta=\frac{2g}{a},\qquad
 W_i=-\eta\ln(P_i(z)/p_z)+\delta r_i(z),\qquad
 r'_i=\frac{r_i e^{W_i}}{\sum_j r_j e^{W_j}}.                \tag{2}
$$
Our parameters have $\eta>0$. With $r'=r$ the right side
of (1) is $M+(3a-1)B/2+3g\,d(r)$. For general $r'$ expand
$\sum r'_i\ln r'_i$ around $r$, retaining $D(r'\Vert r)$.
Bound $1-\sum(r'_i)^2$ above by its tangent at $r$. The resulting
change divided by $3a$ is at most
$D(r'\Vert r)-\sum_i(r'_i-r_i)W_i$ per cell. Indeed
$\ln r_i=\ln\pi_i+\ln(P_i/p)$, and
$\ln(u_i v_i)=2\ln\pi_i+(1+\rho)\ln P_i+\mathrm{const}(z)$
by the [contact equation](../weighted/Geometry.md).
The latter uses $\rho=t/(1+t)$. With (2) the change is exactly
$-\ln\mathbb E_r e^W+\mathbb E_r W$ in this upper bound.

## 2. A sharp pair estimate for the log moment

For $x\ge0$ put $\phi(x)=x-1+e^{-x}$. If $W,W'$ are independent
with the same finite law, then
$$
       \ln\mathbb E e^W-\mathbb E W
            \ \ge\ \tfrac12\mathbb E\phi(|W-W'|).             \tag{3}
$$
First, $\phi(|x|)\le e^x-1-x$ by equality for $x\le0$ and
$\sinh x\ge x$ for $x\ge0$. Apply this with $x=W-\ln\mathbb E e^W$.
For the second step the kernel $e^{-|x-y|}$ is positive semidefinite:
the unit vectors
$\xi_x(s)=\sqrt 2 e^{s-x}\mathbf 1_{s\le x}$ in $L^2(\mathbb R)$
have exactly this Gram matrix. Put $f(x)=\int_0^x \xi_s\,ds$.
Then $\|f(x)-f(y)\|^2=2\phi(|x-y|)$ by integrating the kernel twice.
The variance around the mean is at most the second moment around
$f(\ln\mathbb E e^W)$. This gives (3).
The factor $1/2$ cannot be increased even for a fixed positive
difference of the two possible values. Take $W=-b$ with probability
$\epsilon$ and zero otherwise, then let $\epsilon\downarrow0$.
Both sides are asymptotic to $\epsilon\phi(b)$.

Consequently for any $\alpha>0$ and $z_*=3g/\alpha$, (1) gives
$$
 T+\kappa S_{\rm av}
 \le M+\tfrac{3a-1}{2} B+z_*
     \left[\alpha d(r)-\mathbb E_{Z,i,j}
                    \tfrac{\alpha}{\delta}\phi(|W_i-W_j|)\right].
                                                                  \tag{4}
$$

## 3. Spending the diagonal

Assume there are at least two contacts. The one-contact case has
$T\le M$ directly. Write $I_i=I_{P_i}(X;Y)$.
The information budget has the following exact expression:
$$
 M=\mathbb E_{Z,i,j}
  \mathbf 1_{i\ne j}
  \left[\frac{I_i+I_j}{2}
   +\frac{I_i r_i}{2(1-r_i)}+\frac{I_j r_j}{2(1-r_j)}\right].
                                                                 \tag{5}
$$
This follows by summing over $j\ne i$ at each cell. In particular
the terms normally lost on dropping the diagonal can be used to
absorb part of the change in mismatch.

Condition on a distinct pair $i,j$ with components $P,R$ and let
$Q'$ be the conditional law of $Z$. For any $0\le\mu\le\min(I_i,I_j)$
define
$$
 x_z=\eta|\ln(P_z/R_z)|,\qquad
 F_\mu(x)=\inf_{0\le m<1}
 \left\{\tfrac{\alpha}{\delta}\phi((x-\delta m)_+)
            +\tfrac{\mu m}{2(1-m)}\right\}.                   \tag{6}
$$
This function is nonnegative and nondecreasing. Apply (6) with
$m=|r_i-r_j|$. One of $r_i,r_j$ is at least $m$ and
$|W_i-W_j|\ge (x_z-\delta m)_+$. Thus the last two terms in
(5) together with $(\alpha/\delta)\phi(|W_i-W_j|)$ pay at
least $F_\mu(x_z)$. Two usable lower bounds are
$$
 \frac{\delta}{\alpha}F_\mu(x)\ge
 \max\!\left\{\phi((x-\delta)_+),\
  \phi(x)-\delta\left(\sqrt{1-e^{-x}}-
                          \sqrt{\mu/(2\alpha)}\right)_+^2\right\}.
                                                                  \tag{7}
$$
The first follows by $m\le1$. The second uses the tangent
of $\phi$ at $x$ to bound its decrease by $\delta m(1-e^{-x})$.
Maximizing $A m-Bm/(1-m)$ over $0\le m<1$ gives
$(\sqrt A-\sqrt B)_+^2$ for $A,B\ge0$ as a supremum.

## 4. The resulting pair price

Take $\lambda>0$, $\xi\ge0$. For each distinct pair it suffices to
verify
$$
 \boxed{\displaystyle
 \tfrac{I_i+I_j}{2}+\xi S_{ij}+\lambda
      \max\!\left\{-\ln h-\ln(1-\delta_{\rm spec}),\
                 -\ln\sum_z\sqrt{P_zR_z}\,e^{-F_\mu(x_z)/\lambda}
             \right\}\ge\alpha .}                            \tag{8}
$$
Here $h=\sum \sqrt{PR}$, $\delta_{\rm spec}$ is $\delta$ from
(8) of [Mixed](Mixed.md), and one may choose a different $\mu$
for each pair. Indeed both prices inside the maximum are at most
$$
 \mathcal J(Q')+\tfrac1\lambda\mathbb E_{Q'}F_\mu(x_Z),
 \qquad
 \mathcal J(Q')=\tfrac12[D(Q'\Vert P)+D(Q'\Vert R)]+I_{Q'}(X;Y).
$$
For the first use the singular value inequality in [Mixed](Mixed.md).
For the second use Gibbs with reference measure
$\sqrt{PR}\exp(-F_\mu/\lambda)$ and $I_{Q'}\ge0$.
The averaged joint price, including identical labels, is
$M+B-I(V_1;V_2|X)-I(V_1;V_2|Y)\le M+B$ by the
[replica identity](../../Olson/Replica.lean).
Multiply (8) by pair probabilities and sum, using (4)–(6). Provided
$z_*\xi\le\kappa$ we have proved
$$
 \boxed{\displaystyle
 T\le A M+D B,\qquad
 A=1+(1+\lambda)z_*,\qquad D=(3a-1)/2+\lambda z_* .}           \tag{9}
$$
The combination over $t$ is unchanged from Section 3 of
[the weighted argument](../weighted/README.md). This proof also
bounds the best outcome of the tilted races over those weights.

## 5. How to check the exponential sum

Write $z,v$ for the two half-angle coordinates of the pair as in
[Mixed](Mixed.md), and $d\omega=d\nu/[(1+z^2)(1+v^2)]$.
Here the letter $z$ has switched from a cell to a scalar coordinate.
Define
$$
 \begin{aligned}
 N&=(1+z^2)(1+v^2)+4zv,&
 U_s&=4(z^2+v^2+2z^2v^2),\\
 U_k&=16zv,& U_J&=16 z^2v^2,\qquad
 M_0=(1-z^2)(1-v^2).
 \end{aligned}
$$
Their $\omega$ integrals are respectively $1,s,k,J,h$.
The log ratio has absolute value $L=4|\operatorname{atanh}z+
\operatorname{atanh}v|$. For a polynomial
$B(z)=\sum_{l=0}^5 b_l z^{2l+1}$ with $b_l\ge0$ set
$$
 D(z,v)=B(z)\left(v-\frac{\rho z(1+v^2)}{1+\theta z^2}\right).
$$
Then $\int D(z,v)d\omega\ge0$, by conditional regression and
$T_x/z\ge 2\rho/(1+\theta z^2)$. The same holds with $z,v$ reversed.
Consequently any pointwise inequality
$$
 M_0(1-e^{-F_\mu(\eta L)/\lambda})\ge
 a_0N+a_1 U_s+a_2 U_k+a_3 U_J+D(z,v)+D(v,z)                 \tag{10}
$$
certifies the upper bound $h-a_0-a_1s-a_2k-a_3J$ on the sum in
(8). It suffices to check (10) on $z\ge |v|$ by exchange and
simultaneous negation. It is enough to work on the open square
since the two contacts are strictly positive on their common
support. The verifier checks closed boxes covering this domain.
Several inequalities with different polynomials and different
values of $\mu$ can be used, taking the best applicable bound
for each pair. The zero reduction is always available.

