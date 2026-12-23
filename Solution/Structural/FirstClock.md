# Exact one-sided simulation for a prescribed prior

This note strengthens [the unrestricted tradeoff](Functional.md).
The result here fixes **all** the output probabilities. It also gives
the extremal law of the posterior vector, a reciprocal-slope symmetry
and an obstruction to equality from just **one** coordinate of a
natural latent. These are paper proofs. All logarithms are natural.

The problem is the strong functional representation problem studied by
[Li and El Gamal](https://arxiv.org/abs/1701.02827) and
[Li](https://arxiv.org/abs/2611.13397). The construction uses the
shared exponential clocks of
[Benson](https://github.com/DLorell/stoch_to_det/pull/5),
[Gillen](https://github.com/DLorell/stoch_to_det/pull/6) and
[Olson](https://github.com/AlexisOlson/natural-latents).
We use a different predictor based only on each **first** point.
The predicted distribution can be fitted to the output prior.
A second independent set of clocks gives a matching lower certificate.

## 1. The tradeoff and the law of equality

Fix a positive probability vector $u$ on $n\ge2$ labels. For a channel
from $Y$ to $V$ with output prior $u$, write $r_i(Y)=P(V=i|Y)$ and
$I=I(Y;V)$. A functional representation is $A=g(Y,E)$, with $E$
independent of $Y$ and $(Y,A)$ distributed as $(Y,V)$. Write $H^*$
for the infimum of $H(A|E)$ over representations.

Use a vector $G$ of independent standard Gumbels, each the negative
logarithm of a unit exponential, of mean $\gamma=\gamma_{\rm Euler}$.
For $a>0$ put
$$
 \begin{split}
 J_a(u)&=\min_{\ell\in\mathbb R^n}
  \left\{a\,\mathbb E\ln\sum_i e^{(\ell_i+G_i)/a}-u\cdot\ell\right\},\\
 B_a(u)&=J_a(u)-aH(u)-\gamma .
 \end{split}                                                   \tag{1}
$$
The minimizer is unique modulo translations. Denote it by $\ell(a,u)$
and put
$$
       R_i^a=\frac{e^{(\ell_i+G_i)/a}}{\sum_j e^{(\ell_j+G_j)/a}},
       \qquad I_a=H(u)-\mathbb E H(R^a).
$$
In particular $\mathbb E R^a=u$.

**Theorem.** For every $0\le I\le H(u)$, the exact supremum over
finite inputs with the specified prior and information is
$$
 \boxed{\displaystyle \sup H^*=\inf_{a>0}\{a I+B_a(u)\}.}    \tag{2}
$$
The same supremum holds for the entropy of the exponential race
itself. At $0<I<H(u)$ the parameter in (2) is the unique $a$ with
$I_a=I$. The answer is $\mathbb E(G\cdot R^a)-\gamma$.
On arbitrary observation spaces, equality at this parameter occurs
for **exactly** the channels whose posterior vector has the law of
$R^a$. Thus the supremum is unattained on finite inputs at these
interior values. At $I=0$ or $H(u)$ the answers are $0$ and $H(u)$,
respectively.

For a fixed number of outputs and unrestricted prior, use $u$ uniform.
In that case take $\ell=0$, so the calculation reduces to a single
Gumbel integral and a scalar equation. The uniform prior gives the
strict maximum among priors at $0<I<\ln n$, allowing unused labels.

## 2. A pair of clock identities

Let $L$ be another independent Gumbel vector. Use the common seed $L$
and the winner
$$
                 A=\arg\max_i\{\ln r_i(Y)+L_i\}.
$$
Zero terms cannot win, ties have probability zero, and $A$ has the
desired conditional law by the exponential race. Predict its label,
without seeing the input, by
$$
         Q_i(L)=\exp(\ell_i+a L_i)/\sum_j\exp(\ell_j+a L_j).
$$
Since $\mathbb E L_A=\gamma+\mathbb E H(r)$, the log loss is
$$
 \mathbb E[-\ln Q_A]=
 \mathbb E\ln\sum_i e^{\ell_i+aL_i}-u\cdot\ell-a\gamma-a\mathbb E H(r).
$$
Computing $\mathbb E\max_i(\ell_i+a L_i+G_i)$ in the two orders gives
$$
 \mathbb E\ln\sum_i e^{\ell_i+a L_i}+\gamma
       =a\,\mathbb E\ln\sum_i e^{(\ell_i+G_i)/a}+a\gamma .      \tag{3}
$$
This proves the upper bound in (2) and the exact slack identity at the
minimizing $\ell$,
$$
    a I+B_a(u)-H(A|L)=\mathbb E D(P(A|L)\Vert Q(L)).           \tag{4}
$$
No restriction $a>1$ is needed at fixed alphabet size.

Here are the existence and parameter details. On $\sum\ell_i=0$
the objective in (1) is coercive by the lower bound
$\max\ell_i-u\cdot\ell+\gamma$ and strict positivity of $u$.
It is strictly convex there, and the gradient equation is the stated
mean condition. The log-sum formula gives the equivalent maximum
$$
 J_a(u)=\max_{\mathbb E R=u}\mathbb E[G\cdot R+a H(R)]          \tag{5}
$$
over probability vectors measurable in $G$, with unique maximizer
$R^a$. The parameters are continuous for $a>0$ by coercivity,
uniqueness and dominated convergence. The derivative of $J_a$ in $a$
is $\mathbb E H(R^a)$ by comparing the optimizers at nearby parameters.
It is strictly increasing, since equality at two parameters would give
a common optimizer in (5), impossible by the different multipliers
of $G_i-G_j$ in its log odds. As $a\to\infty$ this entropy tends to
$H(u)$ by testing $R=u$ in (5) and boundedness of $\mathbb E\max_i G_i$.
As $a\downarrow0$, the objective in (1) converges uniformly in
$\ell$ to $\ln\sum e^{\ell_i}+\gamma-u\cdot\ell$ with error at most
$a\ln n$. Its minimizer is $\ln u$ modulo translations. Uniqueness
of the winning clock then gives $\mathbb E H(R^a)\to0$.
These facts prove the assertions on the slope. At the upper endpoint
take $a\downarrow0$. For the lower endpoint, (5) and convergence
of $R^a$ to $u$ in probability as $a\to\infty$ give
$0\le B_a(u)\le\mathbb E G\cdot R^a-\gamma\to0$.

Writing $\ell_i=a\ln v_i$ gives
$$
 B_a(u)=\min_{v\in\Delta_n}
      \left\{aD(u\Vert v)+a\,\mathbb E\ln\sum_i v_i e^{G_i/a}
                   -\gamma\right\}.                           \tag{6}
$$
Use $v=u$ and strict concavity and permutation symmetry of the second
term in $v$ to see that the uniform prior strictly maximizes $B_a$.
It attains equality by symmetry in (1). The comparison extends to
a prior with zeros by deleting those labels and testing the zero-padded
vector in the second term. Use the minimizing slope for the uniform
prior to prove the fixed-size assertion.

## 3. Sharpness, the converse and finite approximation

For any random vector $Z$ satisfying
$\mathbb E\max_i(Z_i+\ln p_i)\le\gamma$ for every probability
vector $p$, a channel from $Z$ to $V$ has
$$
                    H^*\ge\mathbb E Z_V-\gamma.
$$
Indeed, condition on the independent seed, take the corresponding
label law for $p$, and compare the chosen term to the maximum.
One can use $Z=G$ by max stability. With this input and posterior
$R^a$ the lower bound is $aI_a+B_a(u)$ by (5).

For the converse suppose (4) has zero slack. Then for almost every
$L$, $\Pr(A=i|L)=Q_i(L)$. Sending $L_i-L_j$ to $+\infty$ for all
$j\ne i$ along such values shows that $r_i>0$ almost surely.
Take label $n$ as reference. As a function of $t_i=L_n-L_i$,
the probability of its winning is the joint distribution function
of $(\ln(r_i/r_n))_{i<n}$ up to irrelevant tie sets. The conditional
identity therefore gives this distribution function at almost every
$t\in\mathbb R^{n-1}$, since the difference vector has a positive
density. Its unique right-continuous version is
$$
            \frac1{1+\sum_{i<n}e^{\ell_i-\ell_n-a t_i}} .
$$
This is precisely the distribution for $R^a$, by the exponential
race or direct integration. Conversely, that posterior law suffices.
The race and its cost depend only on that law, and for the lower
certificate one can reconstruct $G_i-G_n$ from the log odds.
Subtract $G_n$ in the maximum and the chosen term. The resulting
certificate has mean bound zero and depends only on these differences,
so the same lower bound works for any such input. This proves the
equality description also for $H^*$.

To use only finite inputs, replace $G$ by finite conditional-mean
quantizations $Z$ converging in $L^1$, as in [Functional](Functional.md).
The lower certificate still holds by Jensen. At each quantization
and slope solve (1) with $Z$ in place of $G$, so the prior is
**exactly** $u$. At any positive slope the minimizers converge by
coercivity and uniqueness, since changing the field changes the
objectives by at most $\mathbb E\|Z-G\|_\infty$, uniformly in
$\ell$ and $a$. This also gives convergence of the posterior entropies
and payoffs, including along convergent positive slopes. Bracket
an interior target information by slopes on the two sides of $a$.
By continuity the finite channel can be made to have exactly the
desired information. Let the bracket shrink and the quantizations
improve. Its lower certificates approach (2). At the endpoints
independence and a deterministic channel attain the answers.

## 4. Symmetry under exchanging the seed and the source

Use $G$ for the input and $L$ for the seed. The label is
$$
                   \arg\max_i (\ell_i+G_i+aL_i).
$$
Its law given $G$ is $R^a$. Its law given $L$ is $Q$, which has
mean $u$ and is exactly $R^{1/a}$ with the clocks exchanged and
parameter vector $\ell/a$. In particular the sharp curve is
invariant under $(I,h)\mapsto(H(u)-h,H(u)-I)$,
$$
     H^*(I_a)=H(u)-I_{1/a},\qquad
     B_a(u)=a B_{1/a}(u)+(1-a)H(u).
$$
Here $H^*(I_a)$ denotes the supremum in (2). For example with
$n=2$, $u=(1/2,1/2)$ and $a=1$, $R^1_1$ is uniform on the unit
interval, so the pair of coordinates is $(\ln2-1/2,1/2)$.

For $a>1$ and $n$ uniform labels, (6) tends to
$a\ln\Gamma(1-1/a)-\gamma$ as $n$ increases. This follows by
the law of large numbers and Jensen, with the lower limit by
Fatou after subtracting the average of $G_i/a$ inside the
expectation of the log. This recovers the unrestricted answer.


## 5. Why the frontier is incompatible with a contact ensemble

Use the [weighted contact notation](weighted/Geometry.md) with
$0<\rho<1$, $b=1+\rho$ (in the original problem $b=3/2$).
Let a finite latent of positive priors $\pi_i$ have mutually
equivalent component laws $P_i$ on the observations $(X,Y)$.
Assume their rectangle bounds and likelihood identities
$$
 P_i(D\times F)\le[P_{iX}(D)P_{iY}(F)]^{1/b},\qquad
 \frac{dP_i}{dP_j}
   =\left(\frac{dP_{iX}}{dP_{jX}}\frac{dP_{iY}}{dP_{jY}}\right)^{1/b}.
                                                               \tag{7}
$$
These hold for the active contacts of a weighted optimum on a
connected support. Standard Borel observations are allowed. Put
$U=P(V=\cdot|X)$, $W=P(V=\cdot|Y)$, $r=P(V=\cdot|X,Y)$.
Use the same seed $L$ to simulate $A$ from $r$.

**Strict obstruction.** If there are at least two labels then, for
every fixed $a>0$,
$$
 H(A|X,L)< a I(V;Y|X)+\mathbb E B_a(U),                       \tag{8}
$$
and likewise for $Y$. This includes arbitrary observation spaces as
above, where (2) itself is attained. The non-strict estimate holds
for any channel, by applying (4) conditional on $X$. The restriction
to one fixed slope across the rows matters for the proof below.

Here is the proof. Suppose equality. By (4) the conditional distribution
of the posterior given $X$ is the Gumbel law in Section 1 almost surely.
Choose labels $1,n$ and put, for $i<n$,
$$
 S_i(X)=\tfrac1b\ln\frac{dP_{iX}}{dP_{nX}},\qquad
 Z_i(Y)=\tfrac1b\ln\frac{dP_{iY}}{dP_{nY}}.
$$
By (7), $\ln(r_i/r_n)=\ln(\pi_i/\pi_n)+S_i+Z_i$. Thus
$$
         Z\mid X=x \ \sim\ m(x)+(G_i-G_n)_{i<n}/a             \tag{9}
$$
for a measurable, finite location $m$. Indeed
$m_i(x)=(\ell_i(a,U)-\ell_n(a,U))/a-\ln(\pi_i/\pi_n)-S_i$.
Write $M=m_1(X)$ and $Z_*=Z_1(Y)$. The difference of two independent
Gumbels is standard logistic. We show
$$
                         P(Z_*>t)=O(e^{-a t}).                \tag{10}
$$

The mixture satisfies $P(D\times F)\le K[P_X(D)P_Y(F)]^{1/b}$
for some finite $K$ by (7), for instance
$K=\sum_i\pi_i^{1-2/b}$. Put $v(t)=P(Z_*>t)$, $u(t)=P(M>t)$.
Conditional on $M>t$ the chance of $Z_*>t$ is at least $1/2$, so
$u(t)\le C v(t)^{1/\rho}$ for a finite $C$.
Also $v(t+s)\le u(t)+e^{-as}$ for $s>0$. These bounds first give
an exponential tail at some positive rate. To see this explicitly,
choose $1<d<1/\rho$, then $A_0>0$ so
$C\exp[-(1/\rho-d)A_0]\le1/2$. Take $t_0$ large enough that
$v(t_0)\le e^{-A_0}$ and $a(d-1)t_0\ge d A_0+\ln 2$.
Induction gives $v(d^k t_0)\le\exp(-d^k A_0)$.
Consequently $v(t)=O(e^{-\lambda t})$ for some $\lambda>0$.

If this holds at $\lambda$, then $M$ has a finite positive exponential
moment at every rate below $\lambda/\rho$. Equation (9) therefore
gives a new rate for $v$ at every number below
$\min(a,\lambda/\rho)$. After finitely many steps $\lambda>a\rho$,
so $\mathbb E e^{aM}<\infty$. Applying the logistic tail estimate
directly in (9) proves (10).

Choose a positive-probability set of $X$ on which all $S_i,m_i$ are
bounded. On that set, the conditional probability of
$$
        t<Z_*<t+1,\qquad |Z_i|\le C_1\quad(1<i<n)
$$
is at least $c_1 e^{-at}$ for large $t$ and suitable constants.
For instance confine $G_n$ and the other Gumbels except $G_1$ to
a fixed bounded interval and use the density of $G_1$ on the
translated interval of length $a$. On this event $r_n\ge c_2 e^{-t}$
by the log odds formula. Hence
$$
 P(V=n,Z_*>t)\ge c_3 e^{-(a+1)t}.
$$
But $W_n\le(\pi_n/\pi_1)e^{-bt}$ whenever $Z_*>t$, by the
definition of $Z_*$. Combining this with (10) gives
$P(V=n,Z_*>t)=O(e^{-(a+b)t})$, a contradiction. This uses only
one equality in (8). No assumption about sharpness on the other
coordinate was made.

## 6. A uniform deficit at any fixed label budget

Fix $k<\infty$, $0<\varepsilon<1$, a compact interval of slopes in
$(0,\infty)$ and a compact interval of $\rho$ in $(0,1)$.
For weighted contact ensembles with at most $k$ labels and
$\mathbb E(1-\sum U_i^2)\ge\varepsilon$, the difference between the
right and left sides of (8) is bounded below by a positive constant
depending only on these parameters. This is an existence statement.
There is no lower bound on the individual priors. Allow disjoint
connected components with the active labels separated by component.

We give compactness details because the observation spaces might be
growing and the limit need not have a positive density. Suppose the
deficits tend to zero and pass to a subsequence with convergent
parameters and joint laws of $(V,U,W,r)$ on the compact product
of a finite set with three simplexes. Pad by zero coordinates.
The limiting prior $\pi$ can have zero entries. Delete them.
The identities that $U,W,r$ are the conditionals given $U$, $W$,
and $(U,W,r)$ respectively pass by testing against continuous
functions. Also $\mathbb E(r|U)=U$ and $\mathbb E(r|W)=W$.
The rectangular bounds hold for the limiting conditional laws of
$(U,W)$ given $V=i$ by the bilinear hypercontractive inequalities
on continuous functions and approximation by regularity.
Only the remaining positive priors enter these statements.

For each pair of surviving labels we have in the limit
$$
 \mathbb E\left[r_j(U_i/U_j)^{1/b}\mid W\right]
   =(\pi_i/\pi_j)^{(1-\rho)/b} W_j(W_i/W_j)^{\rho/b},           \tag{11}
$$
interpreting the terms as zero when the denominator vanishes, and
likewise with $U,W$ exchanged. On each original source this is
the contact marginal equation
$\mathbb E_{P_j}[(dP_{iX}/dP_{jX})^{1/b}\mid Y]
=(dP_{iY}/dP_{jY})^{\rho/b}$ within a common part, with both
sides zero between parts. For passage to the limit use continuous
test functions of $W$. The contribution on $U_j\le\delta$ is
bounded in absolute value for unit tests by $\delta^{1-1/b}$ by
conditioning on $U$. This permits a continuous cutoff, uniformly
in the chosen parameter interval. The right side is continuous.
In particular the event $W_i=0$ forces $U_i=0$ almost surely,
by (11) and the existence of some $j$ with $r_j>0$, which implies
$U_j>0$ almost surely there. The converse follows by exchange.

The fitted formula in the limit is
$$
       r_i\ \propto\ \pi_i^{1-2/b}(U_i W_i)^{1/b}.             \tag{12}
$$
To see this, use (7) on the original supports and take limits in
the cross-multiplied equations for each pair of surviving labels.
The common support of $U,W$ is nonempty almost surely, so normalization
gives (12). The random support is a common part variable determined
by $U$ and by $W$. It is also fixed given any surviving label,
since a common event of probability $q$ under a component must
satisfy $q\le q^{2/b}$ by the rectangle inequality. Thus within
a positive part all active components are equivalent by (12),
with likelihood identities (7) on the compressed observations.

Finally $J_a(u)$ is continuous jointly on the simplex, allowing
deletions of zero coordinates, and on the chosen slope interval.
For example, in (5) pass from a prior $u$ to a nearby one by a
stochastic matrix from a maximal coupling. The expected $\ell^1$
change of the random probability vector is at most $\|u-u'\|_1$.
Truncate $\max|G_i|$ and use uniform continuity of entropy, then
reverse the argument. Replacing $X$ by $U$ in the left side of
(8) can only increase it, with the right side unchanged.
The resulting conditional entropy is upper semicontinuous in the
joint law of $(A,U,L)$, as the infimum of expected log losses
of continuous predictors bounded away from zero. These suffice by
smoothing the true conditional probabilities and approximating in
$L^1$ by continuous functions followed by projection to the smoothed
simplex. The joint laws converge because the winner is continuous
off almost-surely absent ties for every limiting posterior and
independent seed. The right side is continuous, using
$I(V;Y|X)=\mathbb E[H(U)-H(r)]$.
It follows that the limiting compressed ensemble has zero deficit.
Some common part uses at least two labels by the imposed disagreement.
This contradicts (8) on that part and proves uniformity.

For the original error these bounds can be used on the same seed
on both sides. For example the elementary ledger of
[Groups](Groups.md), or averaging the two coordinate ledgers, gives
$$
 T\le M+\tfrac{3a-1}{2}B+
      \tfrac32\{\mathbb E B_a(U)+\mathbb E B_a(W)-\Delta_X-\Delta_Y\},
$$
where $\Delta$ is the corresponding slack in (8). This is a
structural restriction on sharpness of the one-sided method.
For bounded total score the [uniform extension](ClockDeficit.md)
removes the label budget at slopes above one. This does
not supply a sharp universal ratio by itself.
