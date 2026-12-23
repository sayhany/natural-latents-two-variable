# A single bit with label-exchange symmetry is insufficient

**Theorem (computer-assisted).** On any finite input let $V$ be a binary
latent. Suppose there are permutations $\sigma,\eta$ of the two
alphabets such that
$$
                (X,Y,V)\ \stackrel d=\ (\sigma X,\eta Y,1-V).
$$
Then, writing $\mathcal E(V)$ for its score and $T$ for the optimal
deterministic score,
$$
                  \boxed{T\le \tfrac{201}{100}\mathcal E(V).}       \tag{1}
$$
**Stronger bound.** [Section 7](#7-full-symmetry-gives-a-strict-bound-below-two) proves a uniform ratio **below 1.999996** under this symmetry at positive error. The first result also applies under weaker moment hypotheses specified below.

The companion [equal-prior theorem](Skew.md) drops the symmetry assumption for an optimal bit with equal priors and gives a bound below 2.0099971.

No optimality, cardinality restriction on the observations or
exchangeability of the two observations is required. In fact one
can use a deterministic **binary or constant** code. For a constructive
version one can enumerate such codes, or try the rounded hard trials
below, the posterior mode and the constant, after optimizing the
symmetric bit.

This bound is strictly below the [30-symbol lower bound](../packing/README.md).
Consequently neither a maximizer nor a sequence approaching the
universal ratio can use this mechanism alone. It excludes arbitrary
refinements of the alphabet sizes within this symmetry class. It
does not bound all sources with binary stochastic optimizers. This
distinction is also important for binary **observations**, for which
there is a different [sharp result](../binary_rows/README.md).

Here and in the proof we use nats. The calculation is an integer interval
proof outside Lean. It combines the [two-measure dual](../TwoMeasures.md)
with a second, much smaller linear problem on two scalar moments.
A finite grid alone can give an incorrect indication even of the
sign of a bound in this problem.

## 1. Reduction to a balanced, calibrated bit

Maximize the soft gain
$$
 G(V)=I(X;Y)-\mathcal E(V)=H(V)-2H(V|X)-2H(V|Y)+3H(V|X,Y)
$$
over the channels with the specified symmetry. There is a maximizer
by compactness. Use it in place of the original candidate until
the very end. Both label probabilities are $1/2$. Let $u_i,v_i,r_i$
be its posteriors given $X,Y,(X,Y)$ respectively. Write $u,v,r$
for their label-zero coordinates.

On each used cell, a label present at **either** incident vertex is
present on the cell. Indeed if absent, transfer $\epsilon$ of the
conditional probability to that label around the orbit of this cell,
switching the label at every permutation step. An odd orbit would
already have posterior $1/2$ on both labels, so the change is
well defined. At each cell in this orbit at most one of the two
contributing marginal conditional entropies has a new positive
label. Thus, per unit orbit probability, the gain increases by
at least $\epsilon\ln(1/\epsilon)+O(\epsilon)$. The leading terms
add even at vertices receiving several contributions, by homogeneity
of the coefficient of $\epsilon\ln(1/\epsilon)$. This contradicts
optimality. Consequently each connected component uses both labels
everywhere or one label everywhere.

On an orbit using both labels, differentiation in the same direction
gives
$$
           r_i\ \propto\ (u_i v_i)^{2/3} .                    \tag{2}
$$
Indeed the label difference of derivatives on the cell is the
difference of $2\ln u_i+2\ln v_i-3\ln r_i$. It changes sign at
every step, so all terms in the oriented derivative coincide.
On odd orbits symmetry already gives (2). On single-label components
(2) holds as well. In particular $G(V)=\mathbb E_P\ln H_s^*$ in
[TwoMeasures](../TwoMeasures.md). This equality follows directly
by substituting (2), and uses no unrestricted optimality.

Let $P_i$ denote the conditional law of $(X,Y)$ given $V=i$. For
each observation use the quantities $a,b$ in Section 4 of
[TwoMeasures](../TwoMeasures.md), with mixed powers used to avoid
division by zero. For example
$$
 a_X=\sum_x P_{0X}(x)^{2/3}P_{1X}(x)^{1/3},\qquad
 b_X=\sum_x P_{0X}(x)^{1/3}P_{1X}(x)^{2/3}.
$$
The label symmetry gives $a_X=b_X$ and $a_Y=b_Y$. Also $a_X=b_Y$.
In fact on common components the cell likelihood ratio in (2) is
$(P_{1X}/P_{0X})^{2/3}(P_{1Y}/P_{0Y})^{2/3}$. Summing out the
second coordinate gives the conditional moment equation preceding
(3) in [TwoMeasures](../TwoMeasures.md). The single-label components
contribute zero to the mixed powers. Write $a$ for the common
moment, $0\le a\le 1$.

More generally (1) applies whenever a balanced bit has (2) and
all four moments equal. These are the only bit hypotheses used
from now on. The actual law need have no permutation symmetry.
If some marginal posterior vanishes on a used cell, (2) is
understood with a nonzero normalization there.

Use the compact coordinate
$$
 x=\frac{P_{0X}^{1/3}-P_{1X}^{1/3}}{P_{0X}^{1/3}+P_{1X}^{1/3}},
$$
and likewise $y$. Zero-mass letters can be deleted. Use $P$ for
the joint law of these two coordinates and $Q$ for the product
of their marginals. In the formulas below,
$$
 \begin{split}
 w(x)&=1+3x^2,\qquad R=\tfrac12[(1+x)^2(1+y)^2+(1-x)^2(1-y)^2],\\
 u(x)&=(1+x)^3/(2w(x)),\qquad r=(1+x)^2(1+y)^2/(2R),\\
 G&=\ln H_s^*=3\ln R-2\ln w(x)-2\ln w(y),\\
 U(x)&=1/w(x),\qquad F(x)=x^4/w(x),\qquad
 \theta=\tfrac14+\tfrac34a.
 \end{split}                                                    \tag{3}
$$
These formulas give $\mathbb E_P[r|x]=u(x)$ and the analogous
identity at $y$. Each coordinate has
$$
 \mathbb E U=\theta,\qquad \mathbb E[x/w]=\mathbb E[x^3/w]=0,
 \qquad \mathbb E[x^2/w]=(1-a)/4.                              \tag{4}
$$
This is (8) of [TwoMeasures](../TwoMeasures.md), also valid at
the endpoints by expanding the cubes. The two opposite corners
where $R=0$ have zero $P$ mass. The deterministic trials below
are applied to these coordinates. The original mutual information
is at least $D_{\rm KL}(P\Vert Q)$ by data processing and the
hard gains of the trials are no smaller on the original inputs,
also by data processing. Thus for $c>1$ we may use (5) of that
note for $T-c\mathcal E(V)$.

## 2. The two endpoint estimates

For $\theta\le19/64$, $a\le1/16$. The marginal affinity on either
side is at most $a$ by Cauchy–Schwarz on the two mixed powers. Apply
the [binary prediction estimate](../BinaryContacts.md), Section 4.
At zero affinity the bit is determined by the observation. Otherwise
$k(h)\ge3$ there, giving $T\le2\mathcal E(V)$ by (2) and posterior
mode rounding. The fitted log gap of this code is at most
$3\mathbb E[-\ln\max(r,1-r)]$, even for the restricted optimum.

There is an independent estimate near the other endpoint which
requires no maximal correlation hypothesis. In fact take **any**
balanced binary trial, $t=2u-1$ and $s=2v-1$. Write
$A=\mathbb E t^2$, $B=\mathbb E s^2$. If $4AB\le(A+B)/2$,
the constant code gives $T\le2\mathcal E(V)$. To see it, the
fitted soft score $H_s^*$ of [TwoMeasures](../TwoMeasures.md)
has the pointwise estimate
$$
 H_s^*\le(1+ts)\left(\tfrac12\sum_{\pm}
                 \sqrt{(1\pm t)(1\pm s)}\right)^2
       \le(1+ts)(1-(t-s)^2/4).
$$
The first inequality interpolates the $2/3$ power between
the first and half powers by Hölder. The second uses the
total variation bound by the square root of one minus squared
affinity, by Cauchy–Schwarz. Since $s,t$ are independent and
centered under $Q$,
$$
 \mathbb E_Q(H_s^*)^2
 \le 1+AB-\tfrac14\mathbb E_Q[(1+ts)^2(t-s)^2]
 \le 1+2AB-(A+B)/4\le1.
$$
In the second step retain $1+2ts$ from the square. The entropy
variational inequality now gives $I(X;Y)\ge 2\mathbb E_P\ln H_s^*
\ge 2G(V)$. Here the second inequality is log-sum, even without
(2). This proves the claim.

In particular $\theta\ge59/64$ suffices. We have $a\ge43/48>8/9$
and $t^2=(3x+x^3)^2/w(x)^2\le 9x^2/w(x)$. Thus $A,B\le1/4$
by (4), implying the stated condition. This leaves just
$19/64\le\theta\le59/64$.


## 3. Reusable scalar bounds from continuous certificates

Let $\omega$ be the average of the two marginal laws of the compact
coordinates and $m=\int F\,d\omega$. No equality of the two marginal
laws is needed. We have
$$
 0\le m\le\tfrac14,\qquad
 \frac{(1-\theta)^2}{9\theta}\le m\le(1-\theta)/3               \tag{5}
$$
by $0\le x^2\le1$ and Cauchy–Schwarz on $x^2/\sqrt w,1/\sqrt w$.

Each certificate uses $c=201/100$, $d=c-1$. It specifies a reference
$\theta_0$, numbers $l\le h$, $L_-,L_+,\lambda\ge0$, and a target
$v_0$, all allowed to differ among certificates. It supplies functions
$s,A_0,H,K,N$ by linear interpolation. We use a mixture of binary
hard trials as in Section 1 of [TwoMeasures](../TwoMeasures.md).
For one trial, let $f,g$ be label-zero predictors at $x,y$ and
$\pi$ the label-zero prior. The two hard scores are
$$
 D_0=\ln\max\{(fg)^2/\pi,((1-f)(1-g))^2/(1-\pi)\},\qquad
 E_0=(f-\pi)(g-\pi)/(\pi(1-\pi)).
$$
The bars below are mixture averages, including the independent
coordinate rounding described in Section 4 of TwoMeasures. Thus
the two averaged matrices are bilinearly interpolated. We also
mix over the group of four transformations generated by
$(x,y)\mapsto(y,x)$ and $(x,y)\mapsto(-x,-y)$, applied to the trial
predictors. The remaining mixture mass, if any, uses the constant
code with both scores zero. The trial scores are symmetrized for
the convenience of verification. No symmetry of the input law
is needed in this calculation.

Use $\bar m=(F(x)+F(y))/2$, $m_0=(l+h)/2$ and set
$$
 \begin{aligned}
 J&=L_-(\bar m-l)+L_+(h-\bar m)
   +\lambda[(h-l)^2/4-(F(x)-m_0)(F(y)-m_0)],\\
 A&=cG-\overline{D_0}+s(x)+s(y)+
       A_0(x)(r-u(x))+A_0(y)(r-u(y)),\\
 B&=\overline{E_0}-s(x)-s(y)+J\\
  &\quad+H(x)(U(y)-\theta_0)+K(x)y/w(y)+N(x)y^3/w(y)\\
  &\quad+H(y)(U(x)-\theta_0)+K(y)x/w(x)+N(y)x^3/w(x).
 \end{aligned}
$$
The pointwise certificate verifies on the **whole square**
$$
                     d(\exp(A/d)-1)+B<v_0 .                    \tag{6}
$$
At $R=0$ set $\exp(A/d)=0$. The test deliberately uses reference
parameters. It does **not** require $\theta=\theta_0$ or $l\le m\le h$.
In fact define
$$
     v(m)=v_0+L_-(l-m)+L_+(m-h)+\lambda(m-l)(m-h).
$$
Then (6) implies
$$
          T-c\mathcal E(V)
              \le v(m)+2(\theta_0-\theta)\int H\,d\omega .       \tag{7}
$$
To check this, the product law gives
$\mathbb E_Q[(F(x)-m_0)(F(y)-m_0)]\le(m-m_0)^2$.
The $H$ terms integrate under $Q$ to
$2(\theta-\theta_0)\int H\,d\omega$ by (4).
All other moment terms have zero mean. Subtract these contributions
as in (4)–(5) of [TwoMeasures](../TwoMeasures.md). This proves (7).
In particular each trial family gives a bound at **all** the moment
parameters. This flexibility avoids fitting hundreds of nearby
nonlinear problems.

## 4. Linear comparison of the bounds

Use a subscript $j$ for a certificate. Partition the rectangle
of $(\theta,m)$ by recursive binary subdivision. Discard boxes
contradicting (5). On each remaining box it suffices to exhibit
weights $\beta_j\ge0$ of sum one and two real numbers $L,K$ with
$$
 \sum_j\beta_j[v_j(m)+2(\theta_j-\theta)H_j(x)]
          +L(U(x)-\theta)+K(F(x)-m)<0                       \tag{8}
$$
for every $x$ and all parameters in that box. Indeed integrate
against $\omega$ in (7). This proves (1) in the middle range.
The weights in (8) can depend on the box. Conditional on the box,
(8) is a linear feasibility test. As $H_j,U,F$ are even, we need
only $0\le x\le1$. The expression is affine in $\theta$ and convex
in $m$, so checking all four corners suffices.

Use the union of all positive knots and the grid $i/512$ including
both endpoints. Between consecutive grid points the $H_j$ have
no curvature. We have
$$
 U''=\frac{6(9x^2-1)}{(1+3x^2)^3}\in[-6,3/2],\qquad
 F=(3x^2-1+U)/9.
$$
Thus the deviation of the left side of (8) above linear interpolation
is bounded by
$$
              \frac{\max(0,36L,-9L-5K)}{48\cdot512^2}.
$$
This follows from the one-variable interpolation remainder. It
gives a finite arithmetic test.

## 5. Files, verification and error analysis

Run in this directory with a C++20 compiler supporting signed
128-bit integers and Python 3.

~~~sh
g++ -O3 -std=c++20 -Wall -Wextra -ftrapv verify.cpp -o /tmp/balanced
python3 -B cover.py /tmp/balanced
~~~

The first stage, [verify.cpp](verify.cpp), proves (6) for each
of the files in [data](data). The first two integers are the
number of knots and hard trials. Every subsequent integer encodes
a real value in units of $1/S$, $S=2^{40}$. The next seven numbers
are $\theta_0,l,h,L_-,L_+,\lambda,v_0$. The knot lines give
$x,s,A_0,H,K,N$. Each trial line gives its weight, prior and
the two predictors interleaved in increasing knot order. The
program checks the knot order, weight bounds and parity, including
even $s,H$, odd $A_0,K,N$. It checks all grid rectangles up to
the two symmetries from Section 3. The expression (6) is invariant
under both. Reflections on the grid include the correct reflected
endpoints.

Here are details of the continuous test. Write $z=d+v_0-B$.
Check $z>0$ and
$$
                \Phi=A-d\ln(z/d)<0 .
$$
At a zero of $R$, just $z>0$ is needed. A rectangle can pass
directly by interval evaluation. Otherwise the program bounds
the deviation above bilinear interpolation from its corners.
For each pure second derivative, we use
$$
                \Phi_{xx}\ge A_{xx}+d B_{xx}/z .               \tag{9}
$$
This follows by dropping $d B_x^2/z^2$. The bilinear matrices have
zero pure second derivatives. To spell out the interval calculation,
a quotient $f=g/q$ has $f'=(g'-fq')/q$ and
$f''=(g''-fq''-2f'q')/q$. Apply this formula to the scalar
functions in (3) and the two odd moments. In particular
$$
 \begin{aligned}
 A_{xx}&=cG_{xx}+A_0(x)(r_{xx}-u''(x))+A_0(y)r_{xx}
                 +2A_0'(x)(r_x-u'(x)),\\
 B_{xx}&=H(y)U''(x)+K(y)(xU(x))''+N(y)(x^3 U(x))''\\
       &\quad+F''(x)[(L_--L_+)/2-\lambda(F(y)-m_0)].
 \end{aligned}
$$
All derivatives are one-sided at the knot boundaries when needed.
For each direction multiply a bound on the negative part of (9)
by the squared side length divided by eight. Add both errors to
the largest corner value. This is valid by applying the one-variable
interpolation bound first at a fixed second coordinate and then
on both edges. The same argument with $B_{xx},B_{yy}$ can improve
the lower bound on $z$ from the corners, even on rectangles
touching $R=0$. If neither test decides a rectangle, subdivide
into four. A failed corner test or exceeded depth limit aborts
the proof.

All proof intervals use lower and upper integers at scale $S$.
Products and quotients round outward by signed floor and ceiling.
All stored bounds are checked in $[-2^{60},2^{60}]$, with the
small integer literals and bounded exponents also in this range
after scaling. Endpoint products fit in signed 128 bits. The
two-error sum plus a corner value fits signed 64 bits. The
logarithm routine uses the binary exponent and, for a mantissa
$q\in[1,2]$, twice the sum of odd powers of $(q-1)/(q+1)$ divided
by their degrees through 23. The remaining positive tail is at most
$2(1/3)^{25}\cdot9/(25\cdot8)<1/S$. The same routine encloses
$\ln2$. Floating point in the failure message does not enter
any acceptance decision.

The second stage, [cover.py](cover.py), reads the preorder
[cover.txt](cover.txt). The first number counts certificates.
The letters `a` and `m` give midpoint splits of the first
and second coordinates. A leaf is either declared empty by (5)
or lists $L,K$ and the $\beta_j$ in the same dyadic units.
The program tests (8), rounding $U,F$ and all piecewise linear
$H_j$ down to grid units, paying an extra unit for each positive
coefficient, and adding the interpolation error upward. It uses
unbounded integer arithmetic at scale $S^4$ for the sum.

With GCC 14.2.0 the run tested 23 continuous certificates,
90,543 rectangles including ancestors, and 72,810 terminal
rectangles, to maximum depth six. The moment test had 819 knots,
533 certified leaves and five empty boxes. The minimum extra
margin on the nonempty boxes was
$3994882297178186040844758916884055850303484/S^4>2.7\cdot10^{-6}$
nats. An additional verification compiled with
`-O1 -fsanitize=undefined -fno-sanitize-recover=all` gave the
same result. No numerical optimization library is required to
replay either test.


## 6. Rounding of the example and the computational search

Here is a stability estimate for exact input symmetry under an
involution and an approximately symmetric bit. Fix the input
$P$. Let $V^*$ be obtained by transforming the input by the
involution and exchanging labels, and let $\delta$ be total
variation of the two joint laws on input and bit. Use an independent
fair coin to choose which of the two channels to run and discard
the coin. The resulting bit $\tilde V$ is equivariant. For any
conditioning variable among $\varnothing,X,Y,Z=(X,Y)$ the
increment in conditional entropy over its average for the two
channels is the conditional mutual information $J$ between coin
and bit. It is nonnegative and at most $J_Z$ by independence
of the coin from the input. Therefore
$$
 G(\tilde V)-G(V)=J_\varnothing-2J_X-2J_Y+3J_Z
     \ge -J_Z\ge-\delta\ln2.
$$
For the last inequality split the two laws into their common
submeasure of mass $1-\delta$ and the respective residuals.
Revealing which portion was sampled gives at most $\delta\ln2$
information on the coin, including the input and bit. Consequently
$$
                 T\le2.01[\mathcal E(V)+\delta\ln2].
$$
For example, in [Satya Benson's repository](https://github.com/satchlj/stoch-to-det-lower)
at revision `15ae7dae`, the 12 by 12 example at denominator
$2^{48}$ has a centrosymmetric input matrix. For its integer masses
$p_{ij}$ and label-zero submasses $q_{ij}$ the sum of
$|q_{ij}+q_{11-i,11-j}-p_{ij}|$ over the zero-indexed square is
eight. Thus the estimate allows for a defect of $8/2^{48}$,
at an additive cost below $4\cdot10^{-14}$ nats in the upper bound.
The input and latent here are Benson's, and the comparison is
independent of how the lower bound on the deterministic score
is established.

For reproducibility of the *search idea*, the candidate parameters
were found by exponential-cone optimization on grids and a cutting
plane loop. Starting with the constant and a few logit thresholds,
minimize the upper bound in (6) over trial weights, potentials
and moment prices on the knots. The multipliers supply two
nonnegative arrays resembling $P,Q$ in [TwoMeasures](../TwoMeasures.md).
Alternate hard assignment by the larger of the two trial scores
with refitting predictors and prior to the first array, retaining
several new trials according to both arrays. On denser grids
estimate the interpolation residual and increase the required
margin at nodes around positive residuals, then solve again.
Finally obtain a tree for (8) by linear programming and subdivision.
Early coarse-grid tests and tests relaxing independence with too
few moments were unreliable. Only the supplied rational data
and the two integer verification procedures enter the bound.

## 7. Full symmetry gives a strict bound below two

With the actual label-exchange symmetry in the theorem one can
strengthen (1) to
$$
       \boxed{T<1.999996\,\mathcal E(V)
                       \quad\text{if }\mathcal E(V)>0.}         \tag{10}
$$
As before only constant and binary codes are needed. The proof
also works without a group action when the bit has equal priors,
satisfies (2), and the distributions of its **two individual
posterior coordinates** are each invariant under sign change in
the compact parametrization. This last property follows from
the permutation symmetry for the restricted optimizer, even if
that optimizer is nonunique. It is stronger than (4).

Here are the modifications of the computer-assisted proof. Set
$c=2$ and $d=1$. The [second set of certificates](symmetric/data)
includes an extra term $J_1(x,y)$ in $B$, with no charge in (7).
It is any bilinear interpolation of a table symmetric in its two
arguments and odd separately in each. The sign symmetry of the
marginals makes $\mathbb E_Q J_1=0$. No pointwise sign requirement
is imposed on this term. The kernel need not be continuous off
the square, and the corners of the square are still tested.
The new table keeps the full information about the two signs
which would be lost on retaining just the first two odd moments.
Equivalently on a finite grid one may average the exponential
test over the two possible relative signs before taking its
maximum. A correction table cancels the difference between the
two values on that grid. The proof checks the actual corrected
test on the continuum.

The command of Section 5 runs both tests. In the second run, flag
`--symmetric`, each data file ends with the upper triangle of
$J_1$ on the negative half of the knot list, in row order and
the original dyadic units. The verifier defines the entire table
by the indicated symmetries and adds its values to the hard
product matrix before interpolation. It has zero pure second
derivatives inside knot rectangles, so no change to (9) is
necessary. The [new comparison](symmetric/cover.txt) has the same
format. The second test uses 27 certificates, 130,704 rectangles
including ancestors and 106,111 terminal rectangles, to depth
at most five. There were 1,042 knots in the outer test, 575
certified leaves and five empty boxes. Its minimum extra margin
was $4123628971774598412829732076773899194448706/S^4$ nats.

To conclude (10), use the score $E$ of the symmetric optimizer
throughout. If $E=0$, (1) already gives $T=0$. Otherwise:

* In the lower endpoint region the prediction estimate gives
  $T/E\le1+3/\log_2(17/2)<1.98$ if the affinity is positive,
  with zero affinity again immediate.
* In the middle region the new calculation gives
  $T\le2E-\epsilon$, $\epsilon=0.00000282$. But also
  $T\le I(X;Y)\le E+\ln2$, since
  $G(V)=I(V;Z)-2[I(V;X|Y)+I(V;Y|X)]\le\ln2$.
  Taking the better bound gives
  $T/E\le2-\epsilon/(\epsilon+\ln2)<1.999996$
  using $\ln2<7/10$.
* In the upper endpoint region $A,B\le15/64$ in Section 2.
  Hence $2AB\le15(A+B)/64$. The exponential moment there is
  at most $1-(A+B)/64$. Keeping this saving in the entropy
  variational inequality gives
  $I(X;Y)\ge2G(V)+(A+B)/64$. Also
  $G(V)\le2[I(V;X)+I(V;Y)]\le2(A+B)$ by bounding each
  divergence to the fair bit by the chi-squared divergence.
  Thus $E\ge(129/128)G(V)$ and
  $T/E\le1+128/129$.

This proves (10) as $E$ is at most the score of the original
bit. For the stability estimate of Section 6 one may likewise
use $1.999996$ in place of $2.01$ with a weak inequality.
The extra digits in (10) record a strict separation. There is
no claim that this estimate is close to sharp to that precision.
