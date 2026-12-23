# The sharp binary-column constant requires infinitely many rows

Take $Y$ binary and represent a source by the law $\mu$ on $[0,1]$
of $r=P(Y=1|X)$. The original sources correspond to finitely
supported $\mu$. Here are computer-assisted results outside Lean.

* The ratio on $3\times2$ sources exceeds **1.81878215613**. This
  already separates them from the [sharp binary pair](../binary/README.md).
  The rational example and a direct check of all 203 partitions
  are in [three.py](three.py).
* In the weak closure of all row laws, the original ratio has a
  **strict local maximum** at the measure $\mu_*$ constructed below.
  Its value $c$ satisfies
  $$
     1.8187821830137466874415 < c < 1.8187821830137466874417 .
  $$
  This maximum has two atoms and a positive continuous density on a
  short interval. Finite laws approach it, with an explicit error
  bound using $n+2$ rows.
* For its specified two-label **soft dictionary** the comparison at
  $c$ holds **globally** for every row law. Only $\mu_*$ has equality.
  There is no finite maximizing row law in this fixed-dictionary
  problem. In particular no finite grid of rows suffices for every
  sharp [dictionary comparison](../RowGame.md).

* The [global theorem](comparison.md) proves the same sharp bound
  for **all** finite opposite alphabets and **all** soft models. The
  [explicit neighborhood](neighborhood.md) and two independent replays
  of a finite certificate close the global step. The unique maximizing
  row law in the closure is $\mu_*$ up to binary symmetry.
* [Stability and asymptotics](asymptotic.md) give the sharp finite-row
  correction. Its leading term is $2.68825332446\ldots\cdot10^{-8}/(n-2)^2$
  for $n$ rows, with a remainder of order $n^{-4}$.

The first sections below give the construction and the local proof
on which the global comparison relies. Nonattainment is proved for
this subproblem. The unrestricted problem allows both alphabets to
vary and has a strictly larger supremum.

## 1. Row objectives

Use natural logs and let $h(r)$ denote binary entropy. Set
$m=\int r\,d\mu$. Write $\tau_C(\mu)=\int J_C\,d\mu-h(m)$ for a
fixed soft dictionary $C=(\pi,f,g)$, with high-label prior $\pi$
and conditional probabilities of $Y=1$ equal to $f,1-g$ in low,
high order. By [the cubic formula](../Cubic.md) the row cost is
$$
\begin{split}
 M(t)&=(1-\pi)[(1-f)^{2/3}+f^{2/3}t]^3
            +\pi[g^{2/3}+(1-g)^{2/3}t]^3,\\
 J_C(r)&=2h(r)+\max_{t>0}\big[3r\ln t-\ln M(t)\big].        \tag{1}
\end{split}
$$
Use a supremum at the endpoints. On $0<r<1$ with positive
parameters the unique maximizing $t$ satisfies $tM'(t)=3rM(t)$.
Indeed the map from $\ln t$ to $r$ has derivative one third the
variance of $j$ under the normalized weights $M_j t^j$, where
$M(t)=\sum_{j=0}^3 M_j t^j$. This is positive.

For finite row laws both optimizers require at most two labels,
and the hard optimum can use two thresholds by
[RowGame.md, Section 3](../RowGame.md). Both values extend
continuously to a neighborhood of the law here. For clarity, take
the minima of the two dictionary integrals there, using the compact
sets of two-label parameters with zeros allowed. For a row in the
interior the objective is infinite if a column is uncovered. At
a covering dictionary the row cost is continuous jointly in row
and dictionary, even if some individual entries vanish. In the
row formulas with a maximum over the row prior, upper
semicontinuity of that maximum follows by compactness and the
upper semicontinuity of the log terms, including at zero row mass.
For lower semicontinuity approximate the maximizing prior by one
with full support. Thus the cost itself is continuous. For both
types the costs are nonnegative and lower semicontinuous at every
point by the same compactness argument. Integrating preserves
lower semicontinuity under weak convergence of the row measure
and convergence of the dictionary, by the lower semicontinuous
integral inequality on the product space. A covering minimizer
at the limit gives the reverse inequality by using it as a trial.
All laws sufficiently near the one here have interior rows of
positive total weight.

For the hard score put
$$
 G_m(p,q)=h(p+q)-2m h(p/m)-2(1-m)h(q/(1-m)),\quad
 \phi_m(p)=G_m(p,0).
$$
If a row assignment sends masses $p,q$ of $Y=1,0$ to the high
label, its gain over the constant code is
$$
 G_m(p,q)-2\int_{\rm split}h(r)\,d\mu(r).
 \tag{2}
$$
This is the entropy expansion. The hard optimum is
$T=h(m)-\int h(r)\,d\mu-\sup\text{gain}$. Formula (2)
extends to arbitrary row measures by fitting the dictionary after
the assignment. Conversely at a minimizing covering hard dictionary,
take a pointwise least-cost assignment and refit. The threshold
argument uses only that dictionary. Ties can be resolved by a
threshold rule. Thus a maximizing assignment uses a suffix of
rows for each of the two columns, with the suffix for $Y=0$
contained in the one for $Y=1$. A threshold may lie on either
side of an atom. The proof only needs this last conclusion for the
two-atom family below.

## 2. Construction and the active thresholds

Let
$$
 e(r)=2h(r)/r,\qquad
 \phi'_m(p)=\ln\frac{p(1-p)}{(m-p)^2}.
$$
The latter is strictly increasing on $(0,m)$, since its derivative
is $1/p-1/(1-p)+2/(m-p)>0$. Let $P_m(r)$ be its inverse evaluated
at $e(r)$. Explicitly, writing $z=\exp e(r)$,
$$
 P_m(r)=\frac{1+2mz-\sqrt{1+4m(1-m)z}}{2(1+z)} ,
 \qquad d_m(r)=-P'_m(r)/r>0.
$$
The density will be used only on an interior interval.

Define a family $\mu_m$ by atoms of weights $w_l,w_r$ at $l,R$,
respectively, and density $d_m$ on $[a,b]$, where
$0<l<a<b<R<1$. Put
$$
 p_1=w_rR,\quad q_1=w_r(1-R),\quad
 p_0=m-w_ll,\quad q_0=1-m-w_l(1-l).
$$
Impose the six equations
$$
\begin{aligned}
 2w_rh(R)&=\phi_m(p_1),&
 2w_lh(l)&=h(m)-\phi_m(p_0),\\
 G_m(p_1,q_1)&=0,&
 w_l+w_r+\int_a^b d_m(r)\,dr&=1,\\
 e(b)&=\phi'_m(p_1),&
 e(a)&=\phi'_m(p_0).
\end{aligned}                                                \tag{3}
$$
We use the local branch specified in Section 5. It has mass one
and mean $m$ since $\int_a^b r d_m(r)\,dr=p_0-p_1$.

For every suffix, including the empty and full ones, with $Y=1$
mass $p$, we have
$$
 2\int_{\rm suffix} h(r)\,d\mu_m=\phi_m(p).                   \tag{4}
$$
The upper atom gives the first equality in (3). During the sweep
through the interval both sides have derivative $e(r)$ in the
mass $p$, by the choice of density. The lower atom gives the
last increment. This proves (4). In particular
$\int h(r)\,d\mu_m=h(m)/2$.

Every pure row threshold has $G_m(p,q)\le0$. This holds with
equality for the high atom alone. On the interval
$dq/dp=(1-r)/r$, and the certificate verifies strictly
$G_p+G_q(1-r)/r<0$ over the entire box of possible masses.
The empty and full choices have zero gain. For two nested suffixes,
let $p'$ be the $Y=1$ mass of the smaller suffix and $q$ its $Y=0$
mass, with $p\ge p'$ for the larger suffix. By (4) the gain is
$G_m(p,q)-\phi_m(p)+\phi_m(p')$, nonincreasing in $p$ since
$h'(p+q)-h'(p)\le0$. The endpoint cases follow by continuity.
Thus no hard code beats the constant. We have exactly
$$
 T(\mu_m)=h(m)/2 .
 \tag{5}
$$
There is a continuum of tying codes using just a suffix of the
$Y=1$ column. The other ties used below are the constant, the
coordinate $Y$, and the threshold isolating the high atom.

## 3. A global dual test for the row measure

Fix $m$ near $m_*$, $C$ near $C_*$, and the value $c$ from
Section 5. We construct a mixture of hard dictionaries, fitted to
the ties above at $\mu_m$. Its expected row cost minus $cJ_C(r)$
will be bounded above by a single affine function of $r$, with
equality on the support of $\mu_m$.

Write $(u,v)=\nabla G_m(p_1,q_1)$, and put
$$
 D(r)=\max\{0,ur+v(1-r),ur-2h(r)\},\qquad
 D_z(r)=(rz-2h(r))_+ .
$$
For the fitted high-atom dictionary, the low-label costs at
$Y=1,0$ minus the high-label costs are $u,v$, respectively.
For example $u=\ln[(1-p_1-q_1)p_1^2/
 ((p_1+q_1)(m-p_1)^2)]$. We have $u>0$, $v<0$. Relative to taking
the low label on both cells, the best row gain is therefore $D(r)$.
For a fitted $Y=1$ suffix dictionary the high label has no $Y=0$
mass and the $Y=1$ cost difference is $z=\phi'_m(p)$. The best
row gain is $D_z(r)$. In both cases the cost before this gain
is $-h(r)$ plus an affine function of $r$ by the row dictionary
formula. The constant code costs $-h(r)$ plus an affine function,
and the $Y$ code costs $h(r)$ plus an affine function.

Consequently it is enough to find nonnegative weights $y,x$ on
the $Y$ and high-atom dictionaries, and a positive measure $\lambda$
on $[z_b,z_a]=[e(b),e(a)]$ of total mass $s$, with $x+y+s<1$,
such that
$$
 g_y(r):=(2y-1)h(r)-cJ_C(r)
 \le L(r)+xD(r)+\int D_z(r)\,d\lambda(z),                    \tag{6}
$$
where $L$ is affine and the remaining weight is assigned to the
constant. Here is a constructive certificate.

1. Set $L$ to be the tangent to $g_y$ at $l$. Choose $y$ by the
   linear equation $g_y(a)=L(a)$.
2. In the variable $z=e(r)$ define $W(z)=(g_y(r)-L(r))/r$.
   For $z\in[z_b,z_a]$ the desired suffix contribution divided by
   $r$ is $\int(t-z)_+\,d\lambda(t)$. Give $\lambda$ density
   $W''(z)$ in the interval and endpoint masses
   $-W'(z_a)$ and $s+W'(z_b)$.
3. For $r\ge b$ the resulting contribution is
   $r[W(z_b)+s(z_b-e(r))]$. Choose $x,s$ by requiring
   $$
   W(e(r))=W(z_b)+s(z_b-e(r))+x[u+v(1-r)/r]
   $$
   in value and first derivative at $r=R$. These are two linear
   equations. The code checks the signs of the weights and uses
   $D=0$ on $[0,b]$ and $D(R)=uR+v(1-R)$.

To justify the interval signs, for a general scalar $Y$ the
second derivative $g_Y''(r)$ has the sign of the polynomial
$$
 (1+2c-2Y)\sum_{i<j}(j-i)^2 M_iM_j t^{i+j}
      -c\sum_{i,j} i(3-j) M_iM_j t^{i+j}.
 \tag{7}
$$
This follows by twice differentiating (1) and using the variance
formula for $dr/d\ln t$. For $Y=y,y+s,y+s+x$ the signs of the
five coefficients, in order from degree one to five, are
$-+++-$, $--++-$, $--+--$, respectively. Each has at most two
positive zeros by Descartes. The positive region in $r$ is thus
one interval whenever there is a positive value.

* For $Y=y$ the sign is negative at $l$ and positive at $a$.
  Therefore on $[0,a]$ the tangent at $l$ dominates the curve,
  using equality also at $a$. Indeed concavity gives domination
  up to the inflection point and convexity gives it from there
  to $a$. There are no further equalities.
* For $Y=y+s$ the sign is positive at $a$ and $0.73$, and negative
  at $R$. In particular $g_{y+s}''>0$ throughout $[a,b]$.
  Differentiation of $rW(e(r))=g_y(r)-L(r)$ gives
  $$
    r(e'(r))^2 W''(e(r))
     =g_y''(r)+2 W'(e(r))/(r(1-r)).
  $$
  Since $s+W'(z_b)>0$, the derivative $W'$ stays above $-s$
  on $[z_b,z_a]$. At any first contact with $-s$ the right
  side would be $g_{y+s}''>0$. Thus $W''>0$ there. With the
  verified endpoint masses the integral in step 2 reproduces
  $W$ exactly, proving equality throughout $[a,b]$.
* On $[b,0.304]$, $[0.304,0.73]$, and $[0.73,1]$, use respectively
  the three lower bounds $0$, $ur-2h(r)$ and $ur+v(1-r)$ for $D$.
  For each choice the right side of (6) minus the left is affine
  minus $g_Y$, with $Y=y+s,y+s+x,y+s$ in that order.
  On the first two intervals $g_Y$ is strictly convex by (7)
  and its endpoint signs. The gaps at the two shared endpoints
  are strictly positive for both choices there, and there is
  equality at $b$. On the final interval use the positive sign
  at $0.73$, the negative sign at $R$, and tangency at $R$.
  The same inflection argument as at $l$ proves strictness
  except at $R$.

This proves (6) on the whole simplex. The strict tests are open
conditions, so the construction works for all nearby $m,C$.


## 4. From the certificate to a strict local maximum

At a fixed mean $m$, integrate (6) and use the hard dictionary
mixture just constructed. All affine terms have the same expectation
under any two laws of that mean. At $\mu_m$ every dictionary used
minimizes the hard score and (6) is an equality on the support.
It follows that for every row law $\mu$ of mean $m$,
$$
 T(\mu)-c\tau_C(\mu)\le T(\mu_m)-c\tau_C(\mu_m).             \tag{8}
$$
Equality forces $\mu=\mu_m$. Indeed the dual gap puts the support
inside $\{l,R\}\cup[a,b]$. Almost every active suffix dictionary
must minimize the hard objective for $\mu$ too. At any such
threshold the two assignments on a tied row would have identical
cost with that dictionary. If the row had positive mass, one of
these choices could strictly improve on refitting the label prior.
So the tie has zero mass. At a minimum the prior is necessarily
fitted, which forces the $Y=1$ mass of the upper suffix at $r$
to equal $P_m(r)$. This holds for almost every interior threshold
by the strictly positive dual density, and also at both endpoints
by their positive dual masses. The one-sided limits of the tail
function therefore fix the measure on the interval and the upper
atom, and total mass fixes the lower atom.

The stationary point certified below is a strict local minimum of
$$
 U(m,C)=\frac{\int J_C\,d\mu_m}{h(m)},\qquad
 c=\frac{1}{2(U(m_*,C_*)-1)} .                              \tag{9}
$$
First we verify that $C_*$ is globally optimal at $\mu_*=\mu_{m_*}$.
For the maximizer $t=t(r)$ in (1), set $w(r)=(1,t)/M(t)^{1/3}$
and define
$$
 N(v)=\int(w(r)\cdot v)^3\,d\mu_*(r),\qquad
 P(v)=(v_0^{3/2}+v_1^{3/2})^2.
$$
Write $v_0^*,v_1^*$ for the entrywise two-thirds powers of the
two binary template laws in $C_*$. The prior stationarity in (9)
says $N(v_0^*)=N(v_1^*)$ by differentiating (1). Their weighted
average is one, so they are both one. The other two dictionary
derivatives give tangency of $N$ to one on the parametrized
curve $P=1$ at these two distinct points. Differentiation is valid
since all parameters are interior and the scalar optimum is smooth.

In the coordinate $v=(x^2,1)$ we now have a polynomial
$P(v)-N(v)$ with two positive double roots $a_1,a_2$, no fifth
or first powers, and cubic coefficient two. As in the
[binary contact formula](../RowGame.md), these conditions give
$$
 P(v)-N(v)=\frac{(x^2-s_0x+b_0)^2(x^2+2s_0x+b_0)}{s_0^3},
 \qquad s_0=a_1+a_2,\quad b_0=a_1a_2 .
$$
Thus $N\le P$ on the nonnegative orthant, with equality on $P=1$
only for those two templates. For any trial dictionary with cubic
$\widetilde M$, use $w(r)$ as the trial maximizer in (1), written
homogeneously, and apply Jensen to $\int\ln\widetilde M(w)\,d\mu_*$.
Its value is at most zero since $\int\widetilde M(w)\,d\mu_*\le1$
by $N\le P$. This proves global soft optimality. Equality requires
that all templates be the two specified ones and
$\widetilde M(w)=1$ almost everywhere. The latter forces equal
cubics since $t(r)$ ranges over an interval, so the total weight of
each template is fixed. In particular the minimizing two-label
dictionary is unique up to swapping. By compactness and the
continuity argument of Section 1 all minimizing dictionaries on
two labels for nearby laws are close to this one up to swapping.

Now use (8) at such a minimizing $C$ and apply (5) and (9).
For every sufficiently nearby law,
$$
 T(\mu)-c\tau(\mu)\le
 h(m)\,[1/2-c(U(m,C)-1)]\le0 .
$$
The last inequality is strict unless $m=m_*,C=C_*$ up to swapping,
and (8) then requires $\mu=\mu_*$. This proves strict local
maximality in the weak topology, without a restriction on the
number of rows or on their locations.

**A sharp global bound for one model.** Keep $C_*$ and the hard
dictionary mixture from $m_*$ fixed. For arbitrary $\mu$ with
mean $m$, the pointwise bound (6) gives
$$
 T(\mu)-c\tau_{C_*}(\mu)\le A+B m+(c-1)h(m)
$$
for some constants $A,B$, with equality at $\mu_*$. The last
term comes from subtracting the mean entropy in both dictionary
costs. Along the differentiable family $\mu_m$ the left side
is $h(m)[1/2-c(U(m,C_*)-1)]$, with value and derivative zero at
$m_*$. Thus the right side also has value and derivative zero
there. We obtain the global bound
$$
 T(\mu)\le c\tau_{C_*}(\mu)-
       (c-1)D_{\rm KL}(\operatorname{Bern}(m)\Vert\operatorname{Bern}(m_*)).
 \tag{10}
$$
For the ratio at $c$, equality requires $\mu=\mu_*$ by (8).
Optimizing over all soft dictionaries can decrease the right side.
The passage to the actual ratio above is local and uses the
constrained Hessian as well as (10).

**Why a continuous dual is necessary.** In the simultaneous
comparison of [RowGame.md](../RowGame.md) for $C_*$ and $c$, every
sharp certificate on two-label hard dictionaries has the mixture
above, up to relabeling and unused labels. Integrate at $\mu_*$.
Equality forces the proposed mean to be $m_*$ and the hard dictionaries
to be fitted to minimizing assignments. The strict parts of the
argument for (5) leave precisely the constant, the coordinate $Y$,
the high-atom threshold and the $Y=1$ suffixes in the construction.
Indeed when $q>0$ increasing $p$ strictly decreases the gain, and
the pure row thresholds through the interior interval have strictly
negative gain. When $q=0$ the suffix description applies. The other
orientation of the two labels gives the same dictionaries after
relabeling.

Any such mixture must yield (6) with equality on the support, by
continuity of the row terms there. Near $l$ every suffix gain and
$D$ vanish. Tangency at $l$ and equality at $a$ thus determine
$L,y$. On the interval the identity
$W(z)=\int(t-z)_+\,d\lambda(t)$ forces the interior density $W''$
and the upper endpoint atom. Value and derivative at $R$, where
the active choices are strict in the high-atom dictionary and all
interior suffix dictionaries, determine $s,x$ and the remaining
atom. The denominator in the two-equation solve is nonzero by the
interval check. In particular no finite mixture can be sharp.

**Returning to finite laws.** Keep the two atoms and divide the
interval into $n$ equal parts. Concentrate the mass of each part
at its conditional mean. This preserves the overall mean.
A hard assignment on the resulting law $\mu_n$ lifts to the same
assignment throughout each part. The masses $p,q$ in (2) stay
fixed and the split entropy can only decrease upon lifting, by
concavity. Thus $T(\mu_n)=h(m_*)-\int h\,d\mu_n$. On the interval,
$|h''|<6$ and $|J_{C_*}''|<12$, the latter by (1) since
$dr/d\ln t\ge r(1-r)$ by conditioning a binomial of size three
on the mixture label. The interval length and mass are each below
$0.005$. Taylor with the variance bound for a variable in an
interval therefore bounds the loss in $T$ by
$6(0.005)^3/(8n^2)$ and the increase in $\tau$ by
$12(0.005)^3/(8n^2)$, using $C_*$ as a trial. Since
$\tau(\mu_*)>0.19$, this proves
$$
 T(\mu_n)/\tau(\mu_n)\ge c-0.0000024/n^2 .
$$
It also follows from (8) that for large $n$ the ratios are
strictly below $c$. For the separate small rational example the
short script [three.py](three.py) needs no continuous argument.

## 5. Reproducible interval calculation

The unknowns in order are $m,l,R,w_l,w_r,a,b,\pi,f,g$ followed
by six Lagrange multipliers. They are defined as the unique root of
the stationarity equations for (9) subject to (3) in the cube
given below. More precisely [calculus.py](calculus.py) uses the ten
partial derivatives of $U+\sum_i\lambda_i F_i$ and the six residuals
$F_i$ in the following order.
$$
\begin{gathered}
 2w_rh(R)-\phi_m(p_1),\quad
 2w_lh(l)-h(m)+\phi_m(p_0),\quad G_m(p_1,q_1),\\
 e(b)-\phi'_m(p_1),\quad e(a)-\phi'_m(p_0),\quad
 w_l+w_r+\int_a^b d_m-1.
\end{gathered}
$$
For orientation, the solution is approximately
$$
\begin{array}{ccc}
 m=0.4776669693 & l=0.1100308915 & R=0.8914986691\\
 w_l=0.5263118405 & w_r=0.4695650914 & \\
 a=0.2740920969 & b=0.2787843700 &\\
 \pi=0.4673948447 & f=0.1037239980 & g=0.0962180306 .
\end{array}
$$

Run with Python 3. The long check uses [python-flint 0.9.0](https://python-flint.readthedocs.io/)
for Arb real balls, matrices and power series. The small check uses
only Python integers.

~~~sh
python3 -B Solution/Structural/binary_rows/three.py
python3 -B Solution/Structural/binary_rows/prove.py
~~~

The cube is centered at the midpoints obtained by reading
[seed.txt](seed.txt) at 192-bit precision, with radius $2^{-86}$
per coordinate. The inverse of the midpoint Jacobian at the
center, rounded to a point matrix $B$, is only a preconditioner.
For the system $\mathcal F$, the script bounds the infinity norm
of $I-B\mathcal F'$ everywhere in the cube by less than $10^{-18}$
and $\|B\mathcal F(\mathrm{center})\|_\infty$ by less than $10^{-29}$.
It explicitly tests that the latter plus the former times the
radius is below the radius. The map $x\mapsto x-B\mathcal F(x)$
is therefore a contraction of the cube into itself. The derivative
bound implies $B$ is invertible. This certifies existence and
uniqueness. The six-column constraint Jacobian in the variables
$l,R,w_l,w_r,a,b$ is invertible throughout, giving the local
family. The script forms the Lagrangian Hessian restricted to the
tangent space by solving those constraints against the other
four variables. The four leading principal minors are positive
(approximately $37.03,151.81,711.86,1604.87$), proving the strict
minimum in (9). The remainder of [prove.py](prove.py) checks all
strict inequalities for (4) through (7), the ratio enclosure and
the elementary bounds for the finite approximation.

For the integrals, substitute $r=a+(b-a)z$ and integrate over
$0\le z\le1$ in 24 equal panels. On each panel the Taylor
coefficients of orders 0 through 11 at the center are integrated
exactly with interval bounds. Odd terms cancel. The coefficient
of order 12 evaluated with base point ranging over the whole
panel bounds the Taylor remainder after multiplication by the
integral of the twelfth power of the displacement. This applies
also to all first and second parameter derivatives.

For completeness, the arithmetic propagates a value, its gradient
and its Hessian in each of the ten variables through elementary
operations. At the scalar optimizer the envelope Hessian of an
objective $Q(z,t)$ is $Q_{zz}-Q_{zt}Q_{tz}/Q_{tt}$, with
$Q_{tt}<0$ tested directly. The constant coefficient of the
positive root of $t M'(t)-3rM(t)=0$ is bracketed by sign tests on
the upper and lower coefficient polynomials. The uniqueness proof
in Section 1 justifies the enclosure. Each higher coefficient of
the implicit series enters its own equation linearly with factor
the first derivative of that polynomial at the constant coefficient.
These operations use interval coefficients when the base point
varies, so the quadrature includes the derivative remainder.

