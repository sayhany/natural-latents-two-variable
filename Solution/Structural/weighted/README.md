# Determinization by combining differently weighted optima

**Computer-assisted theorem.** For every finite source,
$T \le 6.3322671060 \tau$. The finite interval checks here are outside
Lean. [Section 5](#5-reproduction-and-result) gives the verifier.

For each tested weight $t\ge1$ minimize
$$
        f(t)=\min_V(M+tB),\quad
 M=I(X;Y|V),\quad B=I(V;X|Y)+I(V;Y|X)
$$
over finite latents. Still $T$ denotes the deterministic optimum
for **the original error**. The point is to combine several
inequalities which, in isolation, need not have good constants.
[Geometry.md](Geometry.md) gives the envelope, component law
identities and geometric estimates. [Field.md](Field.md) proves
the required entropy test. These are mathematical proofs and
the final finite calculation is outside Lean.

## 1. The input from the shared race

This step uses the methods of
[Benson](https://github.com/DLorell/stoch_to_det/pull/5),
[Gillen](https://github.com/DLorell/stoch_to_det/pull/6),
[Olson](https://github.com/AlexisOlson/natural-latents)
and [the harmonic comparison on this branch](../../README.md).
Take a finite latent with positive priors and all components
positive on the connected support. Let $\mu_{ij}$ be the law
of two independent posterior draws $i,j$ given $Z=(X,Y)$.
Set $d_{\rm post}=\Pr(i\ne j)$, and let $S_{\rm av}$ be the
$\mu$-average of the separation $S$ in Section 4 of
[Geometry.md](Geometry.md), zero on the diagonal.
For $a\ge3$ we use
$$
 \begin{split}
 T+\kappa(a)S_{\rm av}
 &\le M+\frac{3a-1}{2} B+3j(a)d_{\rm post},\\
 j(a)&=a\ln\Gamma(1-1/a)-\gamma_{\rm Euler},\qquad
 \kappa(a)=
 \begin{cases}3/25&3\le a<4,\\39/275&a\ge4.\end{cases}
 \end{split}                                                 \tag{1}
$$
The deterministic choice is a shared exponential race. Given
the latent posterior $r_i(z)$ draw independent unit exponentials
$E_i$ once and assign each $z$ the index minimizing $E_i/r_i(z)$.
The proof bounds the average score, so at least one fixed outcome
works.

For clarity, the scope of the input is important here.
[The existing Lean assembly](../../Rounding.lean) takes a
`CommonSetup`, which also stores optimality for the original
score. In the proof of the race estimate the uses of that
setup are the positive priors, positivity of each component on
the used cells, and the probability identities for the fitted
posteriors. This can be seen directly from the calculation below.
No norm or unweighted optimality assumption enters (1).

Here are details of the transfer. Write $i$ for a label, $x$ for
a row, $\pi_i$ for the prior, $u_i(x)$ for its posterior on the row,
and $A$ for the winning index using the cell posterior $r$.
Include Olson's extra independent clocks in the seed $E$.
Use the predictor $Q_i(u)=u_i^a C_i/\sum u_j^a C_j$ from
[the race calculation](../../Olson/RaceLaplace.lean).
The $C_i$ are sums of inverse $a$th powers of unit Poisson
process points, whose first points determine the race.
For $u=u(x)$ the two properties used are
$$
 \mathbb E_E Q_i(u)=u_i,\qquad
 \mathbb E_E[-\ln Q_A(u)]
       \le a D(r\Vert u)+ j(a)(1-\textstyle\sum r_i^2).
$$
The first follows by marking a Poisson process, as in
[EntropyPath.md](../EntropyPath.md). For the second, rescale
the point times by $1/r_i$ and superpose them. The log of the
normalizer for $u$ has the same expectation as for $r$.
On the first point with label $i$, the difference of the log
losses at $u$ and $r$ therefore averages to $aD(r\Vert u)$.
At $r$ let $W$ be the fraction of the total inverse-power sum
at the first point. Conditional on the point times and the
first label $i$, the total fraction for that label lies in
$[W,1]$ and has mean $W+r_i(1-W)$. The chord of the negative
log bounds its expected loss by $(1-r_i)(-\ln W)$.
The first time is a unit exponential with mean log
$-\gamma_{\rm Euler}$. The total inverse-power sum has Laplace
transform $\exp[-\Gamma(1-1/a)t^{1/a}]$, so its mean log is
$a\ln\Gamma(1-1/a)+(a-1)\gamma_{\rm Euler}$ by differentiating
the negative moment integral at zero. This gives
$\mathbb E[-\ln W]=j(a)$.

The expected deterministic score equals
$I(X;Y)$ plus the two coordinate ledgers
$2H(A|X,E)-H(A|E)/2$ and its $Y$ analogue.
In the $X$ ledger use the expected bill
$$
 \mathbb E[-(3/2)\ln Q_A(u(X))+(1/2)\ln(\pi_A/u_A(X))].
$$
Its excess over the ledger is the mean under $i\sim\pi$,
$x\sim P_{iX}$ and the independent seed of
$$
 \tfrac32 D(q,f)+\tfrac12 D(q,b)\ge
          \tfrac4{11}(f-b)^2/(f+b),\qquad
 D(l,m)=l\ln(l/m)+m-l ,
$$
where $q=\Pr(A=i|X=x,E)/u_i(x)$,
$b=\Pr(A=i|E)/\pi_i$, $f=Q_i(u(x))/u_i(x)$.
Here $P_i$ is the component law. This follows by expansion,
using $\pi_i P_{iX}(x)=p_X(x)u_i(x)$, and the
[scalar entropy inequality](../../EntropyGap.lean).
The [positive semidefinite harmonic mean](../../Harmonic.lean)
bounds the mean of the last fraction below by the expected
gap between the arithmetic and harmonic means of $f(x),f(x')$
for two independent rows under $P_{iX}$.

For $u=u(x),v=u(x')$, put
$X_0=(u_i-v_i)/(u_i+v_i)$,
$Z_j=(u_j/u_i-v_j/v_i)/(u_j/u_i+v_j/v_i)$,
$m_j=(u_j/u_i+v_j/v_i)/2$, $b_i=(u_i+v_i)/2$ and
$$
 D_j=\left[\tfrac{1+X_0}{2}(1+Z_j)^a+
            \tfrac{1-X_0}{2}(1-Z_j)^a\right]^{1/a}.
$$
The expected harmonic mean is $1/\sum_j b_i m_jD_j$
by applying $\mathbb E Q_i(u)=u_i/\sum u_k$ for
unnormalized inputs to the vector $(m_jD_j)_j$. This is
[the mixture identity](../../Mix.lean).
Let $c=33/100$ if $a<4$, and $c=39/100$ otherwise. We have
$$
 (1-X_0^2)^2\le
 D_j\big[(1-c)(1-X_0^2)+c(1-Z_j^2)(1+X_0Z_j)\big].           \tag{2}
$$
For $a\ge4$ this is [the fourth power lemma](../../Power.lean).
For $a\ge3$ with $c=33/100$ compare with the third power mean.
Taking $x=|X_0|$, $z=|Z_j|$, the smaller right side is at
opposite signs. Cubing and clearing denominators leaves
$$
 (1+3z^2-3xz-xz^3)
  [67(1-x^2)+33(1-z^2)(1-xz)]^3-100^3(1-x^2)^6\ge0 .
$$
Substitute $(x,z)=(uv,v)$ and $(x,z)=(u,uv)$ on the two
triangles of the unit square. In each case replace $u,v$ by
$s/(1+s),t/(1+t)$ and multiply by the corresponding powers
of $1+s,1+t$ to clear denominators. All coefficients are
nonnegative, as checked in exact integers by
[combine.py](combine.py). Continuity covers the endpoints.

Since $\sum b_i m_j(1-X_0^2)=1$ and
$b_i m_j(1+X_0Z_j)=(u_j+v_j)/2$, Cauchy–Schwarz and (2) bound
the expected arithmetic minus harmonic mean below by
$c\sum_j (u_j+v_j)Z_j^2/2$. Interchanging the rows and then
the two labels as in [Channel.lean](../../Channel.lean)
expresses its average divided by $c$ as
$$
 \sum_x p_X(x)\sum_{ij}u_i(x)u_j(x)
 \mathbb E_{x'\sim(P_{iX}+P_{jX})/2} Z_j^2 .
$$
[The projection inequality](../../Projection.lean) bounds
the inner expectation below by $V_X/(1+V_X)$ for the pair,
independently of $x$. In fact $Z_j^2$ is the square of
$(T-T')/(1-TT')$ with $T=(P_{iX}-P_{jX})/(P_{iX}+P_{jX})$
at the two rows. The matrix $1/(1+V_X)$ is positive
semidefinite by a geometric series in the harmonic kernel.
Conditional Jensen therefore replaces $u_i(x)u_j(x)$ by
the cell-posterior product in this lower bound. The other
coordinate works identically. The two refunds yield
$\kappa=4c/11$. The two expected bills plus $I(X;Y)$ are
at most the right side of (1) by the posterior loss bound and
the two chain rules. This finishes the transfer.

## 2. From pairs to inequalities for the original deterministic optimum

At a specified $t$ use an optimum for $f(t)$ with distinct
components, available by [Geometry.md](Geometry.md).
For each distinct pair $P,R$ the scalar test below proves
$$
       \frac{I_P+I_R}{2}+\lambda(-\ln h)+\xi S\ge\alpha,\qquad
                    h=\sum_{xy}\sqrt{P_{xy}R_{xy}}.           \tag{3}
$$
Here $I_P$ means $I_P(X;Y)$.
Use the law of the posterior pair $V_1,V_2$ and condition on
its values $i,j$ to get a law $q$ of $Z$.
Then $-\ln h\le [D(q\Vert P)+D(q\Vert R)]/2$ by divergence
from $\sqrt{PR}/h$. The average divergence on the right is
$I(V_2;Z|V_1)\le M+B$, by the
[replica calculation](../../Olson/Replica.lean). More explicitly
$$
 I(V_2;Z|V_1)+I(X;Y|V_1,V_2)
       = M+B-I(V_1;V_2|X)-I(V_1;V_2|Y).
$$
This identity follows by chain rules and $I(V_1;V_2|Z)=0$.
Thus (3), with zero on the right for identical labels, gives
$$
           \alpha d_{\rm post}
             \le (1+\lambda)M+\lambda B+\xi S_{\rm av}.
$$
For a rational cap $g\ge j(a)$ put
$$
 z=3g/\alpha,\qquad A=1+(1+\lambda)z,\qquad
 D=(3a-1)/2+\lambda z .
$$
As long as $z\xi\le\kappa(a)$ we have from (1)
$$
                T\le A M+D B.                               \tag{4}
$$
The $M,B$ here belong to the weighted optimum at $t$, while
the score bounded by (4) is the same $T$ at every weight.

## 3. Combining the inequalities

**Lemma.** Suppose (4) holds at weight $t$ with $m=tA-D\ge0$.
At a larger weight $t+h$, suppose $f(t+h)\ge y T$. Then
$$
      f(t)\ge \frac{h+my}{h A+m}\,T .                        \tag{5}
$$
Indeed $T\le A f(t)-m B$ while
$y T\le f(t+h)\le f(t)+hB$ by testing the same latent.
Multiply the first inequality by $h$, the second by $m$,
and add. At the largest weight initialize with $f(t)\ge T/A$
from $B\ge0$. At the end $f(1)=\tau$. This is a finite
calculation. In particular, concavity, differentiation of the
weighted optimum and passage to a continuum limit are unnecessary.

The argument is constructive in the same sense as the shared
race. One can take a weighted optimizer at each listed weight.
For each optimizer try the exponential race and select the
best code over the weights and possible race outcomes. The
same proof applies to that best score in place of $T$, since
(1) was obtained by averaging. For a finite support there are
only finitely many code outcomes. This gives a finite
determinization procedure given the weighted optimizers,
with no claim of polynomial running time.

The connected-source conclusion extends to every finite source
by [the component identities](https://github.com/DLorell/stoch_to_det/blob/299c75264b07db05eab8e6d232ef88e0988f4790/stoch_to_det/Connected.lean)
and to arbitrary measurable latents by [the exact reduction](../Challenge.lean).
No division by the optimum is necessary, so this includes
zero-error cases.

## 4. The finite scalar calculation

The rows of [schedule.txt](schedule.txt) are five integers in
millionths giving $t,\alpha,\lambda,\xi,a$. All are rational.
For the race cost use
$$
 j(a)=\sum_{n\ge2}\frac{\zeta(n)}{na^{n-1}},
$$
by the classical Taylor expansion of $\ln\Gamma(1-x)$ or
the Euler product. The script bounds each zeta value through
$n=22$ by an upward-rounded sum of 2000 terms and the integral
tail starting at 2000. It bounds the rest by
$2/[23a^{22}(1-1/a)]$, rounds the upper cap up at $10^{-9}$,
checks the coefficient conditions and applies (5) with rational
arithmetic.

For (3), [pairs.cpp](pairs.cpp) exhausts the three-dimensional
box
$$
           0\le s\le2,\qquad 1/16\le j\le5/4,\qquad
                         1\le r\le2\rho
$$
in the notation of [Geometry.md](Geometry.md). In particular
$j$ in this box is a normalized moment, distinct from the
race price function. These ranges follow from (7) there.
The value $s=0$ is included for closed interval arithmetic,
although each pair has $s>0$. The following describes the
checks in mathematical terms.

* Intersect ranges using (7) of the geometry note. Also use
  its intermediate inequality
  $r+e\le2\rho+(1-\rho)s[(1+r)^2+D]/4$
  from the covariance bound, with $D=\epsilon^2e(2-e)$.
  If an intersection empties a range, no admissible pair
  was in the box. The four passes only affect efficiency.
* Let $y=s(2+r-e)/4=1-h$. If its lower bound is at least
  one the box is infeasible. Otherwise use
  $-\ln h\ge2\sum_{i=0}^{14}x^{2i+1}/(2i+1)$ with
  $x=y/(2-y)$ at the lower bound, and (11) of the geometry
  note for $S$. Sometimes these two charges suffice alone.
* For the mutual information use [Field.md](Field.md) with
  $\beta=\min(1/4,2\rho-1)$ and ten equal panels in (10).
  At each panel the program tries four choices of $C$
  and also the zero test. All choices are allowed
  independently. The upper bound on $D$ used for the moments
  is the explicit expression above. For (4) in the field
  note the script takes a lower endpoint for $c$, an upper
  endpoint for $a$ in the leading term and an upper bound on
  $b/a$ in the correction, where these three letters are
  local to that equation. The expression $c/(a+bc/a)$ is
  increasing in $c$. The function `choose` returns a
  nonnegative dyadic $z$ at most 16 with $zV\le2P$, using
  a lower bound on $P$ and an upper bound on $V$.
  This enforces the slope condition of (8) for $z_0$, and
  with $P=1/2,V=(1-u)\mu$ the condition for $k_0$ in (10).
  Optimizing the tests is unnecessary. For the projection
  one may also take its positive part, since $z_0=0$ is
  available.
* A box closes by the inequality only if the sum of the lower
  bounds reaches the upper endpoint of $\alpha$. Otherwise
  bisect one of the three remaining ranges into two closed
  ranges and check both. A depth or work limit causes failure,
  never success.

The verifier uses dyadic endpoints with denominator $2^{40}$.
The sign convention for the integer floor operations matters.
The right shift on signed integers in C++20 rounds toward
negative infinity. Division by a positive integer truncates
toward zero, so a negative remainder requires subtracting
one more unit. All nonconstant interval divisions are by
strictly positive intervals. Products use signed 128-bit
intermediates and all additions and subtractions of endpoints
are checked for signed overflow in the reproduction build.
The integer input sizes are checked. Floating point is confined
to diagnostic and timing output. The Python driver passes the
first four entries of each line to the verifier and checks that
every receipt contains exactly those four entries followed by
a pass result.

## 5. Reproduction and result

Run in this directory with Python 3 and a C++20 compiler supporting
signed 128-bit integers.

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra -ftrapv -fsanitize=undefined \
    -fno-sanitize-recover=all pairs.cpp -o /tmp/check-weighted
python3 -B combine.py /tmp/check-weighted
~~~

Running the driver without an argument checks only the rational
combination and the cubic polynomial. The full computation is needed
to justify the pair inequalities. [receipt.txt](receipt.txt)
records the input columns, success status, node count, arithmetic
leaf count and maximum depth from the checked run. In two runs on
GCC 14.2.0 with signed overflow traps, the second adding the
sanitizer and using the driver above with the native architecture
flag, all 32 entries passed with identical results. The combined
tree sizes were 2,122,674 nodes and 1,041,398 arithmetic leaves.
The second run used these SHA-256 values:

* pairs.cpp — `02a51f0075101c27f08d4756c5a486a31740bfd23d20fab265dd8c3b20e6cf4e`
* combine.py — `56b7afc609e90a7cccc719f12e0bf5e9bdc80c23eb2eec10e24ab75dd6d5d094`
* schedule.txt — `b8d999b1e650facfa43225b4d302fe817bdaaffd6c0115e077a33c86f2fe3d0b`

The final upper bound from (5), rounded upward at ten decimal
places, is $6.3322671060$. In particular
$$
                         C^*<6.332268 .
$$
This argument does not certify a matching lower bound.
The arithmetic verification is separate from the challenge's
Lean submission.
