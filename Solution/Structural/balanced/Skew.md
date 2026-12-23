# Equal priors without label symmetry

**Theorem (computer-assisted).** Suppose a binary latent of minimum
score **among binary latents with priors free to vary** has prior
$(1/2,1/2)$. For its score $E>0$ the minimum deterministic score
satisfies
$$
                     T<2.0099971 E .
$$
For $E=0$ we have $T=0$. Only binary or constant deterministic
codes are required. This includes every unrestricted stochastic
optimizer with two equally weighted labels, regardless of the
two observation alphabet sizes and without any permutation or
exchangeability hypothesis. Consequently a sequence approaching
the universal ratio cannot have such optimizers, by the
[30-letter example](../packing/README.md).

The proof uses the notation, pointwise inequalities and interval
error analysis of [the balanced-bit proof](README.md), Sections
1–5. It is outside Lean. The bound below two in Section 7 of that
note requires additional symmetry. The present theorem does not
bound arbitrary balanced witnesses with an imposed prior constraint.

## 1. What replaces symmetry

At the optimum, both labels are present throughout any component of
the support graph using both. The leading entropy variation of
Section 1 of the balanced-bit proof applies to just one used cell.
The prior term has finite derivative. Thus the vertex-to-cell
propagation holds, and the unconstrained first-order equation is
(2) there, since at equal priors the prior derivatives are equal.
On single-label components (2) still holds. The conditional
likelihood calculation of that section gives
$$
   a=a_X=b_Y,\qquad b=b_X=a_Y.
$$
These conclusions suffice even for a balanced bit not known to
be optimal. We do **not** need $a=b$. Interchange the two observations
if necessary so $a\ge b$. Cauchy–Schwarz gives $a^2\le b$ by
factoring the integrand for $a$ as the geometric mean of
$P_{0X}$ and the integrand for $b$.

Put
$$
 a_*=(a+b)/2,\quad
 \theta=\tfrac14+\tfrac34a_*,\quad
 \delta=(a-b)/8\in[0,1/32].
$$
Here $a-b\le a-a^2\le1/4$. In the compact coordinate (3) set
$\omega$ equal to the average of the law of $x$ and the law of
$-y$. Continue to write $m=\int F\,d\omega$. Each of these laws
separately, and hence $\omega$, has moments
$$
 \mathbb E U=\theta,\quad \mathbb E x^2 U=t=(1-\theta)/3,\quad
 \mathbb E xU=\delta,\quad \mathbb E x^3U=-3\delta,\quad
 \mathbb E x=-8\delta.
$$
Expand $(1\pm x)^3$ and $(1\pm x)^2(1\mp x)$ against $U$ to see
this. The fourth moments need not match. The endpoint arguments
of Section 2 go through unchanged with $a_*$ since the two
affinities are at most $\sqrt{ab}\le a_*$, and the upper endpoint
uses only $t$. Thus $T\le2E$ there. For the rest assume
$19/64\le\theta\le59/64$.

## 2. Reusing and extending the continuous tests

The first group has 15 [new certificates](skew/data). The field
values stored at the knots are $s,A_0,H,K,N$ for the first
coordinate, with no parity constraints. Use on the second
coordinate the fields
$$
        s(-y),\ -A_0(-y),\ H(-y),\ -K(-y),\ -N(-y).
$$
Mix the hard scores over just the identity and
$(x,y)\mapsto(-y,-x)$. In $B$, replace the last four odd terms by
$$
 \begin{split}
   &K(x)(yU(y)+\delta_j)-K(-y)(xU(x)-\delta_j)\\
   &\quad+N(x)(y^3U(y)-3\delta_j)-N(-y)(x^3U(x)+3\delta_j),
 \end{split}
$$
with $\delta_j$ an additional reference value at the end of the
file in the same dyadic units. The full pointwise test (6) is
invariant under that two-element group since $r$ turns into $1-r$.
The pure second derivative calculation uses the respective fields
for each coordinate. The shifts do not affect those derivatives
because the multipliers are piecewise linear. The second group
consists of the 23 [original certificates](data) with their original
mixtures. Their parity makes the fields a special case of the
new rule with $\delta_j=0$.

Set $W_j=K_j-3N_j$. In place of (7) each test proves
$$
 T-cE\le v_j(m)+2(\theta_j-\theta)\int H_j\,d\omega
                      +2(\delta-\delta_j)\int W_j\,d\omega .
$$
Indeed the four displayed odd terms integrate to
$-2(\delta-\delta_j)\int W_j\,d\omega$ under the product law.
All remaining terms integrate as before because $F,U$ are even.
The second-stage comparison therefore uses
$$
 \begin{split}
 &\sum_j\beta_j[v_j(m)+2(\theta_j-\theta)H_j(x)
                         +2(\delta-\delta_j)W_j(x)]\\
 &\qquad +L(U(x)-\theta)+K(F(x)-m)+R(xU(x)-\delta)
                         +Z(x+8\delta)<0 .
 \end{split}                                                   \tag{1}
$$
Again $\beta$ is a probability vector. It suffices to integrate
(1) against $\omega$. The constant $K$ outside the sum is unrelated
to the field $K_j$.

## 3. The arithmetic test

Run in this directory, with assertions enabled, using

~~~sh
g++ -O3 -std=c++20 -Wall -Wextra -ftrapv verify.cpp -o /tmp/balanced
python3 -B skew.py /tmp/balanced
~~~

The input order in [the cover](skew/cover.txt) is given by the
two counts in the first line, new group first. The Python script
runs the [continuous verifier](verify.cpp) with the flag
`--skew` on the new group and without flags on the old one.
It then verifies the three-dimensional comparison. The interval
test passed on 241,877 rectangles including ancestors, 196,717
terminal rectangles, to depth at most six. It also passed in a
separate build with undefined-behavior sanitization.

The preorder tree starts with
$[19/64,59/64]\times[0,1/32]\times[0,1/4]$ for $(\theta,\delta,m)$.
The letters a, d and m split the corresponding intervals at their
midpoints rounded down in units $1/S$, $S=2^{40}$. A nonempty leaf
stores $L,K,R,Z$ and all $\beta_j$ in those units. To justify the
other leaves, write a box as
$[A,B]\times[p,q]\times[l,h]$, and $u=(1-B)/3,v=(1-A)/3$.
Under the measure $U\omega$ the squared norm of $x^2$ is $m$.
Projection onto $1$ and $x-\delta/\theta$ gives
$$
 m\ge \frac{t^2}\theta+
 \frac{(3+t/\theta)^2\delta^2}{t-\delta^2/\theta}
 \ge\frac{u^2}{B}+\frac{9p^2}v .
$$
The denominators are positive on the indicated range.
Cauchy–Schwarz under $(1-x^2)U\omega$ gives
$(\theta-t)(t-m)\ge16\delta^2$. Thus
$m\le v-16p^2/(B-u)$. These two bounds certify the empty boxes.

For the other leaves check (1) on **both** signs, using the union
of all knots with the grid of step $1/1024$. The expression is
convex in $m$ and affine in $(\theta,\delta)$ so only corners
matter. The grid values $U,F,xU,H_j,W_j$ are rounded down in
units $1/S$. Charge a full unit times the positive part of each
coefficient at its worst corner. For interpolation add
$24|R|$ to the numerator of the curvature allowance of Section 4
and replace 512 there by 1024. Indeed
$(xU)''=-18x(1-x^2)/(1+3x^2)^3$ has absolute value below four,
as is seen by maximizing $|x|/(1+3x^2)^3$ at $|x|=1/\sqrt{15}$.
The field $W_j$ is piecewise linear.

The [integer comparison](skew.py) passed with 3,027 knots, 81,338
certified leaves and 15 empty boxes. Its minimum margin was
$2923442570342390720059043828301283378083093/S^4>0.000002$
nats. In this region $T\le2.01 E-\epsilon$ with
$\epsilon=0.000002$. Also $T\le I(X;Y)\le E+\ln2$ as in Section
7 of the balanced-bit proof. Taking the better bound gives
$T/E\le2.01-1.01\epsilon/(\ln2+\epsilon)<2.0099971$, using
$\ln2<.694$. This completes the proof.
