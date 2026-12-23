# The sharp constant for pairs of binary variables

**Result.** The exact two-by-two constant is the number $C$ defined by
(4) below. It is
$$
 1.8183762015524457718490741800938021\quad\text{within }10^{-34}.
$$
Up to swapping symbols and transposition there is just one maximizing law
among those with positive stochastic score. It is approximately
$$
 \begin{pmatrix}
 0.46981339397169457 & 0.05490390489675563\\
 0.05490390489675563 & 0.42037879623479417
 \end{pmatrix}.
$$
Exactly four partitions minimize the deterministic score at this law. They
are the constant partition, the partition isolating the lighter diagonal
cell, and the two coordinate partitions. In fact **these four choices
suffice everywhere** after relabeling to put the more strongly associated
pair of cells on the diagonal.

This is a computer-assisted proof, with a one-variable interval certificate
using Python integers. It is separate from the Lean submissions. Reproduce
from the repository root with

~~~sh
python3 -B Solution/Structural/binary/prove.py
~~~

The proof builds on Alexis Olson's
[exact stochastic optimum](https://github.com/AlexisOlson/stochastic-to-deterministic-latents/blob/a35ae22836c09c400c4b071cb752187a94f88237/docs/binary-stochastic-optimum.md)
and [binary factor two](https://github.com/AlexisOlson/stochastic-to-deterministic-latents/blob/a35ae22836c09c400c4b071cb752187a94f88237/docs/binary-factor-two.md).
Here we reduce the sharp comparison to a short list of univariate
inequalities by varying the asymmetry of the off-diagonal entries at a
fixed contact ratio. This step and the sharp optimization are new in this
work. The binary constant does not bound the general problem from above.

## 1. The contact coordinates

Use natural logs and extend entropy homogeneously. Thus
$H(x_1,\ldots,x_j)=\sum x_i\log(\sum x_i/x_i)$ and the two-argument version
is denoted $H(x,y)$. Let $p=(a,b,c,d)$ be in row-major order. Relabel to
achieve $ad\ge bc$, $a\ge d$ and $b\ge c$. If the constant latent is
stochastically optimal, the comparison is immediate. The perfectly
diagonal case has both costs zero. In every remaining case Olson's formula
gives an optimal chord with endpoints $(A,b,c,D)$ and $(D,b,c,A)$, where
$A+D=a+d$, $D<d$, and $u=\sqrt{AD}>0$ satisfies
$$
 u^3-(b+c)u^2-bc(u+a+d)=0.
$$
The stochastic optimum is $\tau=\Psi(p)-F(A,b,c,D)$ with
$\Psi(p)=2H(p)-H(p_X)-H(p_Y)$ and $F=2\Psi-H$. These statements include
the case $c=0$. One can also obtain that case by continuity from positive
laws. An optimal decomposition needs at most four terms by the envelope
theorem. Compactness gives lower semicontinuity of the minimum, and using
the same finite channel at nearby laws gives upper semicontinuity.

Divide all masses by $D$. Thus $A=k^2$, $D=1$, $u=k>1$. Set
$$
 s=A+1,\quad m=s/2,\quad h=A/(s+k),\quad v=b+c,\quad
 bc=h(k-v),\qquad 1\le d\le m,\quad a=s-d .
 \tag{1}
$$
The possible range of $v$ is $[2y,k]$ where
$y=k/(1+\sqrt{k+2+1/k})$. Indeed $v^2\ge4h(k-v)$, with equality at
$b=c=y$. Conversely these coordinates give the claimed cubic root by
substitution. It is the unique positive root, and $ad>k^2$ in the interior
of the chord. Write
$$
 \begin{split}
 L(t)&=H(t,b)+H(t,c),\\
 J(t)&=H(t,v)+H(b,c)-L(t)\\
     &=(t+v)\log(t+v)+t\log t-(t+b)\log(t+b)-(t+c)\log(t+c).
 \end{split}
$$
Equivalently $J(t)=\int_0^b\int_0^c (t+x+z)^{-1}\,dz\,dx$.
In particular $0\le J(t)\le bc/t$ and $J$ is convex. Entropy chain rules give
$$
 \begin{split}
 \Psi &= L(a)+L(d),\\
 F_* &= L(A)+2L(1)-J(A)-H(1,A+v),\qquad \tau=\Psi-F_*,\\
 I &= H(d,a+v)+J(a)-L(d),\\
 S &= J(a)+L(d),\qquad R=\Psi/2 .
 \end{split} \tag{2}
$$
Here $I$ is the constant score (mutual information), $S$ is the score
of isolating $d$, and $R$ is the average of the two coordinate scores.
The smaller coordinate score is at most $R$, with equality when $b=c$.
For example the block complementary to $d$ has $\Psi=L(a)$ and entropy
$L(a)+J(a)$, proving the formula for $S$.

For each $U$ in $\{I,S,R\}$ put $M_U=C\tau-U$. It suffices to prove
$$
 \max(M_I,M_S,M_R)\ge0 .                                  \tag{3}
$$

## 2. Definition of the sharp number

Set $v=2y$, $d=(1-t)m$. Define $(K,T_0)$ as the unique solution of
$$
 I=R,\qquad S=R,\qquad C:=I/\tau\ \text{at this solution}.      \tag{4}
$$
Here uniqueness is required only within distance $10^{-40}$ in each
coordinate from
$$
 \begin{split}
 K_c&=4.32290914808793834543291771676762378232185333,\\
 t_c&=0.05553249992614916765446494878557611256221149 .
 \end{split}
$$
Section 6 certifies existence, uniqueness in this box, the values quoted
above and strict inferiority of the other eleven partitions. Hence this
law gives the lower bound. It remains to prove (3) everywhere.

## 3. Moving along a chord

Each margin is at least the lesser of its values at the endpoints of
any closed subinterval of $[1,m]$ in $d$.

* $M_S=CL(a)+(C-1)L(d)-J(a)-CF_*$ is concave.
* $M_R=(C-\tfrac12)\Psi-CF_*$ is strictly increasing up to $m$, since $L$
  is strictly concave.
* $M_I=(C+1)\Psi-H(p)-CF_*$ has derivative
  $(C+1)(L'(d)-L'(a))-\log(a/d)$. For $d<m$ divide by $\log(a/d)>0$.
  With $z=\tfrac12\log(a/d)$ and $\lambda=\sqrt{ad}=m/\cosh z$, each
  summand coming from $b$ or $c$ in the quotient of the $L'$ terms has
  the form
  $$
  \frac{\log(1+b/d)-\log(1+b/a)}{\log(a/d)}
    = \frac1{2z}\int_{-z}^z \frac{b e^r}{\lambda+b e^r}\,dr .
  $$
  It increases weakly with $z$. Indeed $\lambda$ decreases, and for fixed
  $\lambda$ the integrand at $r$ plus its value at $-r$ increases for
  $r\ge0$ since $b\le k\le\lambda$ (differentiate in $\cosh r$).
  Thus as $d$ increases the derivative can only switch from positive to
  negative. This proves the assertion.

Also $M_I(1)=(C-1)I(1)>0$ since the endpoint is a contact and
$bc\le k-v<k^2$. Here $I(1)$ refers to $d=1$, not an alphabet size.

## 4. Moving between chords

We now prove the reduction to the symmetric case at selected cuts.
All $v$ derivatives in this section hold $k,d$ fixed. Work first on
$2y<v<k$, then use continuity for the values at the ends. Define
$$
 B(t)=(t+b)(t+c)=t^2+vt+h(k-v),\qquad
 g(t)=\frac{t-h}{B(t)}.
$$
Then $L'(t)=\log(B(t)/t^2)$ with prime here denoting $t$ derivative.
In particular
$$
 L_v(t)=\int_0^t g(x)\,dx,\qquad
 \partial_v g(t)=-g(t)^2.
$$
Put $\Delta=\Psi(d)-\Psi(1)$. The key cancellation is
$$
 \Delta_v=\int_1^d[g(x)-g(s-x)]\,dx,\quad
 g(x)-g(s-x)=
 \frac{(s-2x)(x(s-x)-k^2)}{B(x)B(s-x)}\ge0
 \quad (1\le x\le m).                                    \tag{5}
$$
The factor $k^2$ arises precisely from the optimal contact cubic in (1).
As $v$ increases, both denominators increase. Consequently $\Delta_v$
is smallest at $v=k$.

**First, $M_I$ strictly increases with $v$ at every cut.** We have
$\tau=I(1)+\Delta$ and $I(d)=I(1)+H(d,a)-H(1,A)-\Delta$.
It remains to show $I_v(1)>0$. Write
$$ f_t(x)=\log(t+x)+(x+h)/(t+x), $$
and let $\overline f_t$ denote its uniform average over $[c,b]$.
Differentiating the roots $b,c$ of the quadratic in (1) gives
$b_v=(b+h)/(b-c)$ and $c_v=-(c+h)/(b-c)$. Hence
$$
 L_v(t)=\overline f_t-\overline f_0,\quad
 J_v(t)=\log(t+v)-\overline f_t,\quad
 I_v(1)=\log(s+v)-\overline f_A-\overline{(f_1-f_0)} .
$$
Both $f_A$ and $f_1-f_0$ are concave on $(0,k]$. For the latter the
derivative is $[h+(2h-1)x]/[x^2(1+x)^2]$, which is decreasing. If the
linear coefficient is negative use nonnegativity of the numerator at
$x=k$, where it equals $(k^3-k)/(s+k)$.
With $z=v/2$, Jensen's inequality and $\log r>1-1/r$ for $0<r<1$ give
$$
 \begin{split}
 I_v(1)&\ge
 \log\frac{z(s+2z)}{(A+z)(1+z)}
 +\frac{(z+h)(A-z^2)}{z(1+z)(A+z)}\\
 &>\frac{A-z^2}{z}
    \left[\frac{z+h}{(1+z)(A+z)}-\frac1{s+2z}\right]\ge0 .
 \end{split}
$$
The final numerator is $z^2+2hz-hk=z^2-bc\ge0$.
Together with (5) this proves the first assertion.

**Uniform quantitative bounds for the other margins.** Put
$$
 U(t)=f_t(y),\qquad G(t)=(1+h/k)\log(t+k)-(h/k)\log t,
 \qquad P=U(1)-U(0),\quad W=-P-h/(2k^3).
$$
Thus $U'$ is $g$ at $v=2y$ and $G'$ is $g$ at $v=k$. Since $g$ decreases
with $v$, $L_v(1)\le P$ and $\Psi_v(1)\le U(A)+U(1)-2U(0)$.
Moreover
$$
 J_v(t)=\int_t^\infty\left[g(x)-\frac1{x+v}\right]dx
       =-\int_t^\infty\frac{h(x+k)}{B(x)(x+v)}\,dx\le0.
$$
This follows by integrating the derivative of the formula for $J$ and
using $J_v(\infty)=0$. For $t=A$ the last integral in absolute value is
at most $h(1/A+k/(2A^2))$. Since
$\log(1+1/(A+v))\ge1/(s+v)\ge h/A$, we get $I_v(1)\ge W$.
Consequently
$$
 \begin{split}
 (M_S)_v&\ge CW-P+(C-1)[G(d)-G(1)]-C[U(A)-U(a)] =: B_S,\\
 (M_R)_v&\ge CW-\tfrac12[U(A)+U(1)-2U(0)]\\
   &\qquad +(C-\tfrac12)[G(d)+G(a)-G(1)-G(A)] =: B_R .
 \end{split}                                             \tag{6}
$$
For the first line use $\Delta_v=\int_1^d g-\int_a^A g$ and
$S_v=L_v(1)+\int_1^d g+J_v(a)$. The second uses (5).
$B_R$ increases weakly with $d$ by (5). Finally
$$
 (M_S-M_R)_v=\tfrac12\int_d^a g(x)\,dx-J_v(a)\ge0.        \tag{7}
$$
All the bounds in (6) are functions of just $k$ once a cut $d(k)$
is specified.

## 5. A finite list of checks

In the table, signs for $M_U$ are taken at $v=2y$. A dot means total
derivative in $k$ along the specified cut. Use
$$
 d_0=(1-T_0)m,\qquad d_L=(1-T_0-3.6(k-K))m .
$$

| Range of $k$ | Cut | Strictly positive expressions |
|---|---|---|
| $[1,4.315]$ | $m$ | $M_I$ |
| $[4.315,4.321]$ | $d_L$ | $M_I,M_R$ |
| $[4.321,K]$ | $d_L$ | $-\dot M_I,-\dot M_R$ |
| $[4.315,4.5]$ | $d_0$ | $B_R$ |
| $[K,4.5]$ | $d_0$ | $\dot M_S,\dot M_R$ |
| $[K,128]$ | $5$ | $M_I,M_S,B_S$ |
| $[4.5,128]$ | $m$ | $M_S,B_S$ |

The certificate of Section 6 verifies every entry. At $K$ the first
three margins vanish at $d_L=d_0$ by (4). Thus the derivative signs give
nonnegative margins on the indicated intervals, strict away from $K$.
Over the range of $d_L$ we have $d_L\ge d_0$ and $d_L<m$.
Sections 3 and 4 now prove (3) as follows.

* For $k\le4.315$ use $I$ on the whole chord.
* From $4.315$ to $K$, use $I$ up to $d_L$ and $R$ thereafter.
* From $K$ to $4.5$, use $I$ up to $5$, $S$ from $5$ to $d_0$, then $R$.
  Both $S$ and $R$ benefit at $d_0$ from (6) and (7).
* From $4.5$ to $128$, use $I$ up to $5$ and $S$ thereafter.

All these choices are strict except possibly at $k=K$, $v=2y$,
$d=d_0$. Indeed the third rule at $K$ gives strictness below $d_0$ by
concavity of $M_S$ and above it by strict increase of $M_R$.

For $k\ge128$ use $S$ alone. Equation (1) implies
$(1+b)(1+c)=k(1+b/A)(1+c/A)$. Hence
$v\ge2(\sqrt{k}-1)$ and $\log k\le L(1)\le\log k+2+1/k$.
Also $H(1,A+v)\ge2\log k+1$, giving
$$
 I(1)\ge\log k-1-1/k,\qquad S(1)-I(1)\le3+2/k.
$$
Thus $M_S(1)>0$. At $m$ we have $L(m)\ge v\log(k/2)$,
$J(m)\le bc/m\le 2/k$, and
$F_*\le L(m)+v\log 2+3+2/k$ since $L'(x)\le v/x$.
Therefore
$$
 M_S(m)\ge (C-1)v\log(k/2)-C(v\log 2+3+2/k)-2/k>0.
$$
Both strict estimates already follow from $1.81<C<1.82$ and
$0.69<\log2<0.70$. Concavity finishes the proof.

## 6. The certificate

[intervals.py](intervals.py) represents closed intervals by integers in
units of $2^{-192}$. Additions are exact. Products, reciprocals and square
roots round outward by integer division and integer square roots. To take
a log, remove a power of two and then a table factor $j/128$ below the
normalized argument. For the table and the residual use
$$
 \log x=2\sum_{i=0}^{n-1}\frac{t^{2i+1}}{2i+1}+E,\quad
 t=(x-1)/(x+1),\qquad 0\le E\le3t^{2n+1},\quad 0\le t\le1/3 .
$$
The code verifies the tail is at most one unit before each use. Rounding
the ratio and successive powers down costs less than three units per
power by induction, hence less than $8n$ units after summation and
doubling. The only floating-point operations are for displaying
diagnostics on failure.

[prove.py](prove.py) first verifies a contraction on the box of Section 2.
For $F=(I-R,S-R)^\top$ it uses the map
$$
 (k,t)^\top\longmapsto(k,t)^\top-
 10^{-3}\begin{pmatrix}424&-129\\-6&-414\end{pmatrix} F .
$$
The matrix is invertible, the derivative has infinity norm below $1/4$
throughout the box, and the center displacement is less than one quarter
of the radius. The contraction theorem applies to the closed box.
The four ties follow from (4) and symmetry. The program evaluates
$F(p)-\sum_B F(p\,1_B)$ with the entropy functional of Section 1 for the
other eleven partitions, checking it is strictly positive in each case.

For the univariate signs, the program bisects closed intervals, using
the product and chain rules to enclose derivatives. Either it verifies
the sign directly, or it uses the value at the midpoint plus the interval
derivative times the displacement interval. For derivative signs it uses
the direct interval derivative. This covers the table in 312 terminal
intervals. The program aborts on an unresolved interval or an invalid
operation. A successful run ends with **PASS**.

