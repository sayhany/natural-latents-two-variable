# Exact one-sided rounding cost at every mutual information

The following paper proof isolates which part of the race estimate is
sharp. It concerns the **strong functional representation lemma**. The
two-sided Lorell problem has extra constraints and is not solved by this
theorem.

For finite $Y,V$ define
$$
 H^*(Y\to V)=\inf\{H(A|E): E\perp Y,\ A=g(Y,E),\
                                      (Y,A)\sim(Y,V)\}.
$$
The seed can be regarded as a random deterministic map, so the
infimum is attained with finite support. All information is in nats.
Write $\gamma$ for Euler's constant and $\psi$ for the digamma function.

**Theorem.** For every $I\ge0$,
$$
 \boxed{\displaystyle
 \sup_{\substack{Y,V\ {\rm finite}\\I(Y;V)=I}} H^*(Y\to V)
   =\inf_{a>1}\left\{a I+j(a)\right\},\qquad
          j(a)=a\ln\Gamma(1-1/a)-\gamma .}                   \tag{1}
$$
For $I>0$ use $0<\beta<1$ and $F(\beta)=\ln\Gamma(1-\beta)$.
There is a unique solution of $I=\beta F'(\beta)-F(\beta)$,
and the answer is $F'(\beta)-\gamma$.
For example at $I=\gamma/2+\ln 2-(\ln\pi)/2$ the answer is
exactly $\ln4$. Finite input and output alphabets suffice for the
supremum. At positive $I$ the supremum over the alphabet sizes
is not attained.

For context see [Li and El Gamal](https://arxiv.org/abs/1701.02827)
on the strong functional representation lemma and
[Cheuk Ting Li, The Optimal Constant for One-Shot Channel Simulation
and Strong Functional Representation Lemma](https://arxiv.org/abs/2611.13397)
on the sharp constant term at large $I$. The upper estimate used
here is the inverse-power Poisson predictor in the
[Olson race calculation](../Olson/RaceLaplace.lean). Below we pair
it with a Gumbel lower certificate to get the full tradeoff. The
claim concerns conditional entropy, with no integer prefix-length
rounding. No priority claim about other formulations is needed.

## 1. Upper bound and parametrization

Set $r_i(y)=\Pr(V=i|Y=y)$ and let $u$ be the marginal of $V$.
The shared exponential race with posterior $r(y)$ simulates $V$.
By [the Poisson prediction argument](weighted/README.md), for every
$a>1$ the expected log loss of its predictor based on $u$ and
the seed alone is at most
$$
             a I(Y;V)+ j(a)\mathbb E_Y(1-\textstyle\sum_i r_i(Y)^2).
                                                               \tag{2}
$$
The proof of this loss bound only needs $a>1$, as detailed in
[Sparsity.md](Sparsity.md). Thus the right side of (2) bounds
$H(A|E)$, giving (1) in one direction. At finite output size
the last factor is strictly below one. Also $j(a)>0$ since
$F$ is strictly convex, $F(0)=0$ and $F'(0)=\gamma$.

With $\beta=1/a$ the upper envelope to minimize is
$(I+F(\beta))/\beta-\gamma$. Its derivative has the sign of
$\beta F'(\beta)-F(\beta)-I$. The function $\beta F'-F$
increases strictly from zero to infinity, since $F''>0$
and $\Gamma$ has a simple pole at zero. This proves the claimed
parametrization and strict nonattainment when $I>0$.
At $I=0$ take the seed alone to generate the output.

## 2. A dual certificate from max stability

Let $G_1,\ldots,G_n$ be independent standard Gumbel variables,
i.e. minus the logarithms of independent unit exponentials.
For **every** probability vector $p$ on $[n]$,
$$
              \mathbb E\max_i(\ln p_i+G_i)=\gamma,            \tag{3}
$$
by taking the first of exponential clocks with rates $p_i$.
Zero coordinates give minus infinity. Let $Y_i$ be a finite
conditional-mean quantization of $G_i$, made independently with
the same quantizer on each coordinate. Thus $Y=(Y_i)_{i=1}^n$
is a finite input with
$$
              \mathbb E\max_i(\ln p_i+Y_i)\le\gamma
$$
by conditional Jensen. For any output channel on $[n]$ and
any functional representation of it, condition on $E=e$
and take $p_i=\Pr(A=i|E=e)$. The law of $Y$ is unchanged.
Pointwise the winning term $\ln p_A+Y_A$ is at most the maximum,
even though the assignment can depend arbitrarily on $Y$.
Averaging gives the universal lower certificate
$$
                     H^*(Y\to V)\ge\mathbb E Y_V-\gamma.     \tag{4}
$$

Choose the channel
$$
  r_i(Y)=\frac{\exp(\beta Y_i)}{\sum_j\exp(\beta Y_j)},
  \qquad F_n(\beta)=
     \mathbb E\ln\left(\frac1n\sum_j\exp(\beta Y_j)\right).
$$
Its marginal is uniform by symmetry. Direct differentiation yields
$$
 \mathbb E Y_V=F_n'(\beta),\qquad
 I(Y;V)=\beta F_n'(\beta)-F_n(\beta).                         \tag{5}
$$
At a fixed quantization and any fixed $\beta$, the law of large
numbers gives $F_n(\beta)\to\ln\mathbb E e^{\beta Y_1}$ with
convergence of derivatives as well, since the quantizer is
bounded. Now refine the quantization, for example on nested
dyadic grids expanding to the whole line with two tail cells.
Then $Y_1\to G_1$ almost surely and for $0<\beta<1$
$$
 \ln\mathbb E e^{\beta Y_1}\to
             \ln\mathbb E e^{\beta G_1}=\ln\Gamma(1-\beta).
$$
Use conditional Jensen and Fatou. Derivative convergence follows
also by squeezing derivatives of convex functions between secant
slopes on the two sides. In particular along successively chosen
finite problems the two expressions in (5) approach the desired
values in (1).

To obtain **exactly** the specified $I>0$, bracket its parameter
by $\beta_-<\beta<\beta_+$ in $(0,1)$. For a fine enough
quantizer and then sufficiently large finite $n$, the information
in (5) at the endpoints brackets $I$. By continuity choose an
intermediate parameter with exactly this information. Its derivative
$F_n'$ is bounded below by $F_n'(\beta_-)$ by convexity.
Take the approximation errors to zero and then $\beta_-\uparrow\beta$
in (4). This proves the reverse inequality of (1).

In particular the use of arbitrary probability vectors $p$ in (3)
rules out improvements by changing the predictor, the shared seeds
or the whole representation in the one-sided problem.

## 3. Consequences and limitation

At every fixed slope $a>1$, (1)–(2) show that $j(a)$ is the
smallest possible coefficient of posterior disagreement in (2),
even if the left side is minimized over all functional representations.
Use the matching information at $\beta=1/a$, then the upper bound
on disagreement by one. The diffuse Gumbel channels are extremal
in the limit.

By the expansions of $\ln\Gamma$ near one and zero, the curve has
the following limiting forms:
$$
 \begin{aligned}
 I\downarrow0:\quad&\frac{\pi}{\sqrt3}\sqrt I+O(I),\\
 I\to\infty:\quad&
 I+\ln I+1-\gamma+\frac{\ln I+1-\gamma}{I}
                           +O((\ln I)^2/I^2).
 \end{aligned}
$$
For the second formula take $u=1/(1-\beta)$. Then
$I=u-\ln u+\gamma-1+O(1/u)$ and
$F'(\beta)-\gamma-I=\ln u+1-\gamma+O(1/u^2)$.
This recovers the sharp constant term proved by Li.

In the natural-latent problem one must also account for
$I(X;Y|V)$, the two predictions must use the same winning label,
and the unconditional entropy of the code enters with a minus
sign. Moreover one can change the latent before rounding.
These features are absent from (1). Its sharpness is an obstruction
to improving just one particular step of the known arguments.

