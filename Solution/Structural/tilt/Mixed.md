# The mixed correlation test

This is a paper proof with a scalar certificate in [verify.cpp](verify.cpp).
Use the notation and identities of [Geometry](../weighted/Geometry.md)
and [Field](../weighted/Field.md), with $\beta=0$. In particular
$P,R$ are distinct contacts of the same weighted optimizer. Write
$A=(1+r)/4$, $B_0=(r+e)/4$ and $L=A^2+D/16$. The symbols
$D,\theta,\epsilon$ are those of the geometry note, so
$D=\epsilon^2e(2-e)$, $d^2\le D$, $\theta=2\rho-1$.
To shorten expressions, write $\Sigma$ for a sum over the two
coordinates inside a common integral, for example
$s=2\int\Sigma L_x\,d\nu$.

In the earlier estimate two fields were tested separately. Here we
use the off-diagonal entry of the same quadratic form. The useful
parameter is
$$
 q=K/s^2,\qquad K=\int\Sigma L_x z T_x\,d\nu,\qquad
 Y_2=s^2\ell=2\int\Sigma L_x z^2\,d\nu .
$$
The letter $q$ in this note is a scalar. Define
$$
 H_X=U^2/(1+f),\quad H_Y=V^2/(1+g),\quad H=H_X+H_Y,
 \quad D_6=\int L_x L_y zv\,d\nu.
$$
The second coordinate uses $v=(g-1)/(g+1)$. We have
$$
 \bar{\mathbb E}_P H_X H_Y=J/4+D_6,\quad
 \bar{\mathbb E}_P H=m=s/2+K,\quad
 n=(\mathbb E_R H^{\rm rev}-\mathbb E_P H)/2
   =\int\Sigma L_x(z+T_x)\,d\nu .                              \tag{1}
$$
These follow from $(1-x)H_X=L_x(1-z)$. An overbar averages an
expression for $P$ and its reversal for $R$.

## 1. A bound at degree six

For $z\ne0$ put $\Lambda=T_x/z$, extended by continuity at zero.
By the convexity argument in Section 2 of [Field](../weighted/Field.md),
using $1+\theta=2\rho$,
$$
  1\le\frac{2\rho}{1+\theta z^2}\le\Lambda\le 2\rho.
$$
Thus $\ell/2\le q\le\rho\ell$. Also $q\le j$ since
$zT_x\le T_x^2\le\mathbb E_\nu[y^2\mid X]
\le2\mathbb E_\nu[L_y\mid X]$. As $xT_x=L_x\Lambda$, it follows that
$$
     Z_0=\frac{2\rho-r}{2s}\le\theta q,\qquad
     Z_0\le\theta j/2.                                       \tag{2}
$$
For the first inequality integrate
$2\rho-\Lambda\le\theta z^2\Lambda$ against $L_x$ on both sides.
The second is the Dirichlet estimate of [Geometry](../weighted/Geometry.md).

The following strengthened moment inequality is useful at large $t$:
$$
 \boxed{\displaystyle
   \rho\ell-\frac{2D_6}{s^2}\le[1+(\theta-2/5)_+]\,q .}      \tag{3}
$$
In fact, put $d\omega=d\nu/[(1+z^2)(1+v^2)]$ and
$J_6=\int\Sigma z^5T_x(1+v^2)d\omega$. Conditional regression gives
$J_6=2\int(z^5v+v^5z)d\omega$ and $J_6\ge\int(z^6+v^6)d\omega$.
Use the polynomial inequality
$$
 50z^3v^3-28(z^5v+v^5z)+9(z^6+v^6)\ge0 .
$$
For $zv<0$ this follows from $|z^5v+v^5z|\ge2|zv|^3$.
For $zv>0$ divide through by $(zv)^3$ and set
$w=z/v+v/z-5/2\ge-1/2$. The result is
$33/8+7w/4+(79/2+9w)w^2>0$. The axes are immediate.
Integration gives $D_6=4\int z^3v^3d\omega\ge 2J_6/5$.
In the other direction
$$
  0\le\rho Y_2-K=\int\Sigma L_xz^2(2\rho-\Lambda)d\nu
                  \le 2\theta J_6 .
$$
When $\theta>0$, subtract $2D_6$ and use
$0\le \rho Y_2-K\le\theta K$ to obtain (3). For $\theta=0$,
use $D_6\ge0$.

## 2. Bounding a signed mean

Let
$$
 l_0=(1-\rho)/2,\quad h_0=\frac{4\rho(1-\rho^2)}{3(1+2\rho)},\quad
 h_m=\frac{(1+2\rho)^2}{8}
          \left(\frac{h_0-l_0}{h_0+l_0}\right)^2 .
$$
Then
$$
                n^2/s^2\le 4h_m s q.                         \tag{4}
$$
Indeed the asymmetry proof in [Geometry](../weighted/Geometry.md)
gives $\int\Sigma \kappa_x L_x T_x\,d\nu=0$ where
$1-\rho\le\kappa_x\le 2(1-\rho^2)/3$.
The multiplier $\kappa_x T_x/(z+T_x)$ lies between $l_0$ and
$h_0$ by $1\le\Lambda\le 2\rho$, assigning any allowed multiplier
at zero. Divide this zero integral by the midpoint and subtract
it from $n$. Cauchy–Schwarz gives
$n^2\le 2h_m sY_2$ and $\ell\le2q$ proves (4).
In particular $n=0$ at $\rho=1/2$.

## 3. Two fields in one quadratic form

For two scalar fields $F(X),G(Y)$ the maximal correlation bound implies
$$
 0\le \rho\mathbb E_P(F^2+G^2)-2\mathbb E_P FG+
                   \tfrac{1-\rho}{2}(\mathbb E_P(F+G))^2 .
$$
The weaker right side here comes from discarding a negative
multiple of the squared difference of the means. Apply this to
$F=H_X-bU$, $G=H_Y-bV$ and average the orientations for any $b\ge0$.
Define
$$
\begin{aligned}
 w&=-j/2+2(1-\rho)L,\qquad
 \mathcal A(q)=w+\min(Z_0,\theta q),\\
 \mathcal B(q)&=(1+(\theta-2/5)_+)q-j/2+
 \tfrac{1-\rho}2[(1/2+sq)^2+4h_m s q],\\
 C_0&=j/2-(1-\rho)(A/2+D/8),\qquad
 C_1=\theta+(1-\rho)s(A+h_m/2),\qquad \mathcal C(q)=C_0-C_1 q .
\end{aligned}
$$
Then a necessary condition is
$$
  0\le\mathcal A(q),\qquad 0\le\mathcal B(q),\qquad
            \mathcal C(q)_+^2\le\mathcal A(q)\mathcal B(q).     \tag{5}
$$
For verification, the diagonal entry for $U,V$, divided by $s^2$,
is at most $\mathcal A(q)$ by (2) and the identities in [Geometry](../weighted/Geometry.md).
The other diagonal entry is
$$
 \mathcal H=\rho\ell-j/2-2D_6/s^2+
                 \tfrac{1-\rho}{2s^2}(m^2+n^2)\le\mathcal B(q)
$$
by (3),(4). For the off-diagonal entry use
$$
 \bar{\mathbb E}_P(UH_X+VH_Y)=-2K,\qquad
 \bar{\mathbb E}_P(UH_Y+VH_X)=-K-J/2,
$$
the identities in Section 3 of [Field](../weighted/Field.md).
The entry before division by $s^2$ is
$$
 J/2-\theta K+\tfrac{1-\rho}2
           \overline{\mathbb E_P(U+V)\cdot\mathbb E_P H}.
$$
Here the averaged product is $-2sA m+sdn/2$, so division by $s^2$
gives at least $\mathcal C(q)$ by
$|dn|/(4s)\le D/8+h_m s q/2$. We have proved
$\mathcal H\ge 2b\mathcal C(q)-b^2\mathcal A(q)$ for all $b\ge0$.
This implies (5) including zero diagonal cases.

For fixed parameters the two upper bounds on the diagonal entries
increase with $q$ and the off-diagonal lower bound decreases. The
verifier obtains a lower endpoint $q_0$ by bisection in $[0,j]$.
It uses upper enclosures throughout for $\mathcal A,\mathcal B$ and
a lower enclosure for $\mathcal C$. Thus even a coarse enclosure
is sufficient for soundness.

## 4. The projection with the mixed term retained

In the notation of [Field](../weighted/Field.md), retain its
$W=(U+c)(V+c)$, $c=sC$, $P_u$, $D_-,D_+$, $b_0,b_1,R_c$.
Given any upper bound $A_*$ for $w+Z_0$ and $b\ge0$ set
$$
 G_0=2b C_0-b^2 A_*,\qquad G_1=2b C_1,\qquad
            \mathcal H\ge G_0-G_1 q.
$$
Consequently
$$
\begin{aligned}
 \bar{\mathbb E}_{P_u} W(H-m)/s^2&\ge P_1 q+P_0,\\
 \bar{\mathbb E}_{P_u}(H-m)^2/s^2&\le V_1 q+V_0,\\
 P_1&=b_1-b_0s-2(1-u)s\frac{\rho^2}{1+\rho}R_c,\quad
 P_0=-ucj/2-b_0/2,\\
 V_1&=(1+u\rho)(2-s/2)+2(1-u\rho)h_m s+u G_1,\quad
 V_0=-(1+u\rho)/8-u G_0 .
\end{aligned}                                                \tag{6}
$$
For the first line substitute $m=s/2+K$ in the proof of (7)
of the field note, using $Y_2\le2K$ in the subtracted error term.
For the variance use the same proof as (5) of the field note
while retaining the term $-u\mathcal H$. This gives
$$
  (1+u\rho)(\ell-m^2/(2s^2))+(1-u\rho)n^2/(2s^2)-u\mathcal H .
$$
Use $m^2/s^2\ge1/4+sq$, (4) and $\ell\le2q$.

Equations (8)–(10) of [Field](../weighted/Field.md) now apply with
the coefficients (6) and $q_0$ in place of $\ell_0$. In particular
the slope restriction $z_0 V_1\le 2P_1$ is still required for a
positive projection. The zero projection is always available.
These equations bound $(I_P+I_R)/2$.

## 5. Two additional bounds

**Each orientation.** Put
$$
 m_0=B_0-\sqrt D/2,\quad l=s(1+r+\sqrt D)^2/16,\quad
 a_0=(m_0+2l)/3,\qquad v_0=[(1+\sqrt D)^2/2+j]/3-a_0^2 .
$$
For any $k\ge0$ with $2ka_0/3\le1$,
$$
               \min(I_P,I_R)\ge k(m_0-l)-k^2 v_0/2.          \tag{7}
$$
Indeed use the single panel $[0,1]$ in entropy interpolation,
with test $k(UV/s-a_0)$. At $P$ the mean of $UV/s$ is at least
$m_0$ and its second moment is $j$. At $Q=P_XP_Y$ its mean is at
most $l$ and its second moment at most $(1+\sqrt D)^2/4$ by the
arithmetic-geometric mean inequality. The coefficient of the
first mean in the test is $k+k^2a_0/3$ and that of the second
is $-k+2k^2a_0/3$. The first is nonnegative since $m_0\ge0$
by (7) of the geometry note. The signs justify the substitutions,
giving (7) in either orientation.

**Joint price.** Let $M_{xy}=\sqrt{P_{xy}R_{xy}}$, $h=\sum M$.
The singular value correction from [the Lean proof](../../Singular.lean)
gives, for any probability $Q'$ on the support,
$$
\begin{aligned}
 \mathcal J(Q')&=\tfrac12[D(Q'\Vert P)+D(Q'\Vert R)]+I_{Q'}(X;Y)
         \ge -\ln h-\ln(1-\delta),\\
 \delta &= \frac{\big[r/4-e-s(\sqrt{h_m e}+e/4)^2/h\big]_+^2}
                      {2[(1-e)^2/4+hj]} .                   \tag{8}
\end{aligned}
$$
To see this let $\sigma$ be the top singular value of $\sqrt M$
(entrywise square root). Gibbs with the product of the marginals
of $Q'$ gives $\mathcal J\ge-2\ln\sigma$ as in
[JointPrice.lean](../../JointPrice.lean). Use
$F=2z,G=2v$ in the singular value test. Write
$x_0=\sum MFG$, $d_0=\sum M(F+G)/2$, $n_0=\sum M(F^2+G^2)/2$,
$J'=\sum MF^2G^2$. By the test, for every $b\ge0$,
$$
 1-\sigma^2/h\ge2b(x_0-d_0^2/h)-2b^2(n_0^2+hJ').
$$
The needed estimates are
$$
 x_0=k/4-K+D_6,\qquad |d_0|\le |n|/2+J/4,\qquad
 0\le n_0\le(s-J)/2,\qquad J'\le J .
$$
In detail $M=(1-z^2)(1-v^2)\omega$ and
$K=4\int(z^3v+v^3z)d\omega$ by regression.
For $d_0$ subtract the zero integral of $(z+v)(1+zv)$, then
use regression to get
$d_0=-n/2+2\int z^2v^2(z+v)d\omega$.
For $n_0$ set $a=z^2,b=v^2$. The integrand of
$(s-J)/2-n_0$ relative to $\omega$ is
$2(a^2+b^2-ab(a+b))\ge0$. The last estimate follows immediately
from the formula for $M$. Now apply $q\le j$, (4) and $D_6\ge0$,
and optimize the quadratic in the test. This proves (8).
All the estimates outside the cited Lean results are paper proofs.

