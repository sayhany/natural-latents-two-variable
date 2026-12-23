# A weighted entropy estimate for two contacts

This note continues [Geometry.md](Geometry.md) with the same
notation, including averaging over the orientations of a pair.
To avoid confusion we write $\beta$ for a shape parameter here.
It is independent of the error weight $t$.
We prove a finite scalar test for lower bounds on
$(I_P(X;Y)+I_R(X;Y))/2$. Like [Olson's charge C](https://github.com/AlexisOlson/natural-latents/blob/f67a1a5f622dfa91f3a147db5c95fa2cf4c8591c/docs/pair-charge.md),
it uses interpolation of a component with the product of its
marginals. The fields below use a deformation of the bounded
secants in [the harmonic comparison](../../README.md).

## 1. A positive mixed moment

Take $0\le\beta\le\min(1/4,2\rho-1)$, and put
$$
 \phi(z)=1/(1+\beta z^2),\qquad
 H_X=\phi(z)\frac{U^2}{1+f},\qquad
 H_Y=\phi(v)\frac{V^2}{1+g},\qquad H=H_X+H_Y .
$$
Here $z=(f-1)/(f+1)$ and $v=(g-1)/(g+1)$ are the half-angle
coordinates in the geometry note. Then
$$
             \overline{\mathbb E_P H_X H_Y}\ge J/4 .          \tag{1}
$$
To prove this write
$d\omega=\phi(z)\phi(v)d\nu/[(1+z^2)(1+v^2)]$.
The mixed moment equals
$\int L_xL_y\phi(z)\phi(v)(1+zv)d\nu$ since
$(1-x)H_X=L_x\phi(z)(1-z)$.
Thus we need
$$
 \int z^3 v^3 d\omega\ge
 \int [\beta(z^4 v^2+z^2 v^4)+\beta^2z^4v^4]d\omega .
$$
From $\mathbb E_\nu[y|X]=T_x$ and $y=2v/(1+v^2)$,
$$
 \int z^5v(1+\beta v^2)d\omega
   =\tfrac12\int z^5 T_x(1+v^2)(1+\beta v^2)d\omega .
$$
Use $z^5T_x\ge z^6$ and
$2z^5v^3\le z^6v^2+z^4v^4$ to get
$$
 \int z^5v\,d\omega\ge
             \tfrac12\int[z^6(1+v^2)-\beta z^4v^4]d\omega .
$$
Use also the version with $z,v$ exchanged. Now
$$
 z^3v^3-\tfrac14(z^4v^2+z^2v^4)
 -\tfrac12\left[z^5v+v^5z-\tfrac12(z^6+v^6)\right]
        =\tfrac14(z-v)^4(z+v)^2 .
$$
After integration and $z^6v^2+z^2v^6\ge2 z^4v^4$, this gives
the desired inequality since $(1-\beta)/2\ge\beta^2$.

## 2. Moments of the additive field

Let
$$
 \begin{gathered}
 Y_2=\overline{\mathbb E_P(H_X^2+H_Y^2)}=s^2\ell,\qquad
 K=\int (L_x\phi(z)zT_x+L_y\phi(v)vT_y)d\nu,\\
 m=\overline{\mathbb E_P H},\quad
 h_*=(\mathbb E_P H-\mathbb E_R H^{\rm rev})/2,\quad
 g_*=(2\rho-\beta)(1+\beta)/2,\qquad k_*=(1+2\rho)^2/8.
 \end{gathered}
$$
Then
$$
 \begin{aligned}
 (1+\beta)Y_2/2&\le K\le \rho(1+\beta)Y_2,\\
 s/2&\le m\le s/2+g_*Y_2,\qquad h_*^2\le 2k_* sY_2.          \tag{2}
 \end{aligned}
$$
Indeed $Y_2=2\int (L_x z^2\phi(z)^2+L_y v^2\phi(v)^2)d\nu$.
For $z\ge0$ one has
$$
         (1+\beta)z/(1+\beta z^2)\le T_x\le 2\rho z.         \tag{3}
$$
For the lower bound put $w=\operatorname{atanh}z$. The function
$r\mapsto r\coth(rw)$ on $[1,2]$ for $w>0$ is convex, as its
second derivative is $2w\,\operatorname{csch}^2(rw)(rw\coth(rw)-1)$.
Interpolate between one and two at $r=1+\beta$, then use
$2\rho\ge1+\beta$. At $z=0$ use continuity. The signs reverse
at negative $z$. This proves the bounds on $K$.
The contribution of $X$ to $m$ is
$\int L_x\phi(z)(1+zT_x)d\nu$ and to $h_*$ it is
$-\int L_x\phi(z)(z+T_x)d\nu$. Thus the bounds on $m$
follow from $z^2\le zT_x\le2\rho z^2$ and
$\phi\le(1+\beta)\phi^2$. Use Cauchy–Schwarz on the two
copies of $\nu$ to bound $h_*^2$.

By the maximal correlation estimate in the two orientations
and (1),
$$
 J/2\le \rho Y_2+(1-\rho)(m^2+h_*^2)/2 .
$$
In fact $2\mathbb E H_XH_Y\le
\rho\mathbb E(H_X^2+H_Y^2)+(1-\rho)(\mathbb E H)^2/2$.
Consequently $\ell$ satisfies
$$
 \left[\rho+\tfrac{1-\rho}{2}(g_*+2k_*)s\right]\ell
       +\tfrac{1-\rho}{2}g_*^2 s^2\ell^2
       \ge j/2-(1-\rho)/8.                                   \tag{4}
$$
We will only need a lower bound $\ell_0\ge0$ from this inequality.
For example put $a,b$ for the respective coefficients of
$\ell,\ell^2$, $c=[j/2-(1-\rho)/8]_+$ and take
$\ell_0=c/(a+bc/a)$. Indeed if $\ell<c/a$ then
$a+b\ell\le a+bc/a$, and otherwise the bound is immediate.

Write $Q=P_XP_Y$, $P_u=(1-u)Q+uP$, $0\le u\le1$.
The single-side distributions have not changed, and the
maximal correlation is at most $u\rho$.
Averaging the second-moment bound above and subtracting $m^2$
gives
$$
 \overline{\mathbb E_{P_u}(H-m)^2}/s^2
      \le (1+u\rho)(\ell-1/8)+(1-u\rho)k_*s\ell.              \tag{5}
$$

## 3. Cross moments against a shifted product

Put
$$
 A=(1+r)/4,\quad B_0=(r+e)/4,\quad L=A^2+D/16,\qquad
 D=\epsilon^2 e(2-e).
$$
We may also use any $D\ge d^2$ throughout this note.
For a nonnegative real $C$ take $c=sC$ and
$$
 W_0=UV+c(U+V),\qquad W=W_0+c^2=(U+c)(V+c).
$$
First,
$$
 \begin{aligned}
 \overline{\mathbb E_P W_0 H}
       &\ge (2-3c)K-cJ/2,\\
 \overline{\mathbb E_Q W_0 H}
       &\ge 2(sD_--c)K-csD_+m-sY_2\,w_* R_c,                 \tag{6}\\
 D_-&=\frac{r(2\rho+1)}{8\rho},\qquad D_+=2A-D_-,\\
 w_*&=\frac{\rho^2(1+\beta)}{1+\rho},\qquad
 R_c=\max(|1-c|,|1-(1/2+\rho)c|).
 \end{aligned}
$$
Here $D_\pm$ have no relation to the divergence notation.

For the first inequality write $K_x$ for the $X$ part of $K$.
Using $(1-x)U H_X=2L_x\phi(z)z$, one obtains
$$
 \overline{\mathbb E_P UVH_X}=2K_x,\quad
 \overline{\mathbb E_P UH_X}=-2K_x,\quad
 \overline{\mathbb E_P VH_X}=-K_x-\int L_x\phi(z)L_y d\nu.
$$
Sum the two sides and use $\phi\le1$.

For the second inequality write
$$
 \begin{gathered}
 a_x=\int L_x d\nu,\quad \delta_x=k/4+a_x,\quad
 \alpha_x=\int(x+L_xT_x)d\nu,\quad
 E_x=\int L_x\phi(z)z\,d\nu,\quad
 D_x'=\int L_x\phi(z)T_x\,d\nu .
 \end{gathered}
$$
Analogous subscripts $y$ denote the other side.
Then $\mathbb E_P U=-\delta_x+\alpha_x$,
$\mathbb E_P UH_X=-2K_x+2E_x$ and
$\mathbb E_P H_X=m_x-D_x'-E_x$ with $m_x$ the $X$ part of $m$.
The terms $\alpha_x,E_x,D_x'$ negate under reversal.
Also $a_x\ge k/(8\rho)$ by
$k/4=\int xT_x d\nu\le2\rho a_x$.
As $\delta_x+\delta_y=2sA$, we have
$sD_-\le\delta_x,\delta_y\le sD_+$.
Using independence under $Q$ gives
$$
 \overline{\mathbb E_Q W_0 H_X}
 =2(\delta_y-c)K_x-c\delta_y m_x
                    +\alpha_y[(2-c)E_x-cD_x'] .
$$
To control the last term, use (9) of the geometry note and
$\int x d\nu=-\int T_x d\nu$. This gives
$$
 \alpha_x=\int (1-\kappa_x/(1+\rho))L_xT_x\,d\nu,\qquad
 |\alpha_x|\le\frac{4\rho^2}{1+\rho}\int L_x|z|d\nu .
$$
On the other hand $|(2-c)E_x-cD_x'|\le2R_c\int L_x\phi(z)|z|d\nu$
by $1\le T_x/z\le2\rho$. The two integrals in these upper bounds
are at most $(1+\beta)b_x$ and $b_x$ respectively, where
$b_x^2=a_x\int L_x\phi(z)^2z^2 d\nu$.
Since $b_x b_y\le sY_2/16$ by the arithmetic-geometric mean
inequality, summation gives exactly the error term in (6).

The averaged mean of $W_0$ at $P_u$ is at most
$s[uB_0+(1-u)sL-2cA]$. Indeed the averaged product of the two
first moments in $Q$ is at most
$(s_P^2+s_R^2)/8\le s^2L$.
Combining (6) and (2) gives the affine lower bound
$$
        \overline{\mathbb E_{P_u} W(H-m)}/s^2\ge P_1\ell+P_0,
                                                                    \tag{7}
$$
where, with $x_+=\max(x,0)$,
$$
 \begin{aligned}
 b_1&=u(2-3c)+2(1-u)(sD_--c),\\
 b_0&=uB_0+(1-u)(sL+cD_+)-2cA,\\
 P_1&=\min\{b_1(1+\beta)/2,\ b_1\rho(1+\beta)\}
           -(1-u)sw_*R_c-(b_0)_+g_*s,\\
 P_0&=-ucj/2-b_0/2 .
 \end{aligned}
$$
In particular letting $V_1=1+u\rho+(1-u\rho)k_*s$,
$V_0=-(1+u\rho)/8$, the projection onto the centered field
saves at least
$$
      G=2z_0(P_1\ell_0+P_0)-z_0^2(V_1\ell_0+V_0)              \tag{8}
$$
in normalized squared norm for any $z_0\ge0$ with
$2z_0P_1\ge z_0^2 V_1$. More explicitly subtract
$z_0(H-m)$ from $W$, use (5),(7), and then replace $\ell$
by $\ell_0$ by the slope condition. The same saving applies if
one first subtracts any constant from $W$, since $H-m$ has
zero mean in the orientation average.

## 4. A finite lower bound for the average mutual information

For $0\le u\le1$ use
$$
 \begin{aligned}
 \Delta&=B_0-sL,\\
 \mu&=uB_0+(1-u)sL-2cA+sC^2,\\
 N_Q&=(1/2-2cA+sC^2)^2+(1-c)^2D/4,\\
 N_P&=j(1-c)^2+sC^2[(1+r)(1-c)+sC^2],\\
 V_*&=(1-u)N_Q+uN_P-\mu^2-G .
 \end{aligned}                                                \tag{9}
$$
Take any $k_0\ge0$ with $k_0(1-u)\mu\le1$. For each subinterval
$I$ of any finite partition of $[0,1]$, set
$$
      w_I=\int_I (1-v)\,dv,\qquad
      u=\frac1{w_I}\int_I v(1-v)\,dv .
$$
Choose the fields and $k_0$ separately at each such $u$.
Then
$$
 \boxed{\displaystyle
 \frac{I_P(X;Y)+I_R(X;Y)}2\ge
              \sum_I w_I[2k_0\Delta-k_0^2 V_*].}             \tag{10}
$$
The choices in (10) may depend on the pair parameters.
The version with $z_0=0$ requires no additive-field estimates.

**Proof.** From (6) of the geometry note and averaging $U^2V$
and $UV^2$ one obtains
$\overline{\mathbb E_P(U^2V+UV^2)}=-J$.
For example $(1-x)U^2=2L_x$ and the orientation average of
$(1-y)V$ is $-L_y$. Expand $W^2$ to obtain
$\overline{\mathbb E_P W^2}/s^2=N_P$. Under $Q$ the second
moment factors. Bound it by the square of the arithmetic mean
of $\mathbb E_P(U+c)^2$ and $\mathbb E_P(V+c)^2$.
This mean divided by $s$ equals
$1/2-2cA+sC^2+(1-c)d/2$. Averaging its squared value with the
reverse gives the bound $N_Q$.

Let $\delta=sL-\overline{\mathbb E_Q UV}/s\ge0$.
The normalized averaged mean of $W$ at $P_u$ is
$\mu-(1-u)\delta$. The normalized mean shift from $Q$ to $P$
is $\Delta+\delta$. This shift does not change on subtracting
any additive field or constant. With $Y=W-s\mu-z_0(H-m)$ we get
$$
  \overline{\mathbb E_{P_u}Y^2}/s^2
             \le V_*+2\mu(1-u)\delta .
$$

For each orientation use the entropy interpolation identity
$$
 D(P\Vert Q)=\int_0^1 (1-v)
               \sum_z (P_z-Q_z)^2/(P_v)_z\,dv .
$$
This follows by integrating the second derivative along the
segment, or directly per cell, including $P_z=0$ by continuity.
For each $v\in I$ bound the sum by its quadratic lower
test at $k_0Y/s$, namely
$2k_0(\mathbb E_P-\mathbb E_Q)Y/s-k_0^2\mathbb E_{P_v}Y^2/s^2$.
Hold the field fixed on this interval. The second moment is
affine in $v$, so integration uses exactly the weighted mean $u$.
Averaging orientations gives the summand in (10) plus
$2k_0[1-k_0(1-u)\mu]\delta\ge0$ inside the brackets. This proves
(10) without any smoothness assumptions on the field choices.
$\square$
