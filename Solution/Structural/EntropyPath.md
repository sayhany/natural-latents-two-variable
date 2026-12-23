# A path from stochastic to deterministic latents

This note gives paper proofs. It uses the challenge's original error
$\mathcal E=M+B$, where $M=I(X;Y|V)$ and
$B=I(V;X|Y)+I(V;Y|X)$, in nats. All extra parameters are auxiliary.
The stable predictors in Section 4 come from the
[Gillen](https://github.com/DLorell/stoch_to_det/pull/6) and
[Olson](https://github.com/AlexisOlson/natural-latents) method. Here
we use the *whole random probability vector* as a new latent channel.

## 1. An exact interpolation

Fix a finite source $p$ with support $S$ and write $Z=(X,Y)$.
For $0\le s\le3$ put
$$
 f(s)=\min_{V\text{ finite}}\{\mathcal E(V)+sH(V|Z)\},
 \qquad t=3-s.
$$
Then $f(0)=\tau$ including arbitrary measurable latents by the exact
finite reduction. Also $f(3)=T$. Indeed the objective at $s=3$ is
$$
 I(X;Y)+2H(V|X)+2H(V|Y)-H(V)
 =I(X;Y)+3H(V)-2I(V;X)-2I(V;Y).
$$
It is concave in the channel and strictly so in directions changing
the prior. Decompose a channel as a random deterministic code, using
independent label choices at each cell. If the channel is random on
a positive cell, two codes with positive weight differ just there and
have different priors. Strict concavity then puts the cost strictly
above the minimum. Every minimizer at $s=3$ is deterministic on $S$.

For every $s$ we can restrict to $|S|$ labels. In fact for a mixture
$p=\sum\pi_i q_i$, the objective as a function of the weights is
affine plus $s H(\pi)$, by Lorell's score formula and
$H(V|Z)=H(\pi)+\sum\pi_i H(q_i)-H(p)$. Any dependence of the
active component laws permits movement of the weights along a
segment until at least one vanishes, with no increase at one endpoint.
For $s>0$ such a dependence is impossible at a minimizer. Compactness
now proves attainment. The function $f$ is concave, nondecreasing and
Lipschitz. Its right derivative for $s<3$ is the **least** posterior
entropy of an optimal channel at $s$ and the left derivative for
$s>0$ is the **greatest**. This follows by comparing the affine
objectives of optimizers at two neighboring parameters and taking
compact subsequences. For the right derivative at zero the restriction
on label count causes no problem, by the same reduction minimizing
posterior entropy along the optimal face. In particular
$$
 T-\tau=\int_0^3 H(V_s|Z)\,ds
$$
for any choice of finite optimizers, with the integrand understood at
points of differentiability.

The pointwise matrix representation of [Interpolation.md](Interpolation.md)
extends to the whole path. Put $L=H(p)+H(p_X)+H(p_Y)$, and use
$R_i(x,y)=\pi_i a_i(x)^{2/3} b_i(y)^{2/3}$ for probability vectors
$\pi,a_i,b_i$. Then
$$
 -L-f(s)=3\max_{\pi,a,b}\mathbb E_p\ln
 \left\|(R_i(Z))_i\right\|_{3/t} .                           \tag{1}
$$
Use the maximum norm at $t=0$. This follows from the entropy
variational formula for the logarithm of the power sum, fitting the
prior and marginal laws after the choice of the posterior channel.
For $t>0$ each optimizer has the posterior
$$
 r_i(z)=\Pr(V=i\mid Z=z)
       =R_i(z)^{3/t}/\sum_k R_k(z)^{3/t}
$$
at its fitted parameters. Consequently each active label occupies
the intersection of $S$ with a rectangle, namely its row and column
supports. If $t>2$, each label also propagates along every edge of
the support graph. Moving a small cell mass $\varepsilon$ from a
currently positive label to one using exactly one of its two vertices
changes the objective by
$(2-t)\varepsilon\ln(1/\varepsilon)+O(\varepsilon)$, which would
improve it. In particular for $s<1$ and connected support every
active label is positive on every cell of $S$.

## 2. The last part of the path, including the leading constant

For each minimizing hard partition $g$, fit its true prior and
conditional marginals and use the matrices $R_i^g$ in (1). For each
$z\in S$ and $i\ne g(z)$ with $R_i^g(z)>0$ define
$$
 \delta^g_{zi}=3\ln\frac{R_{g(z)}^g(z)}{R_i^g(z)} .
$$
Every such gap is strictly positive. A larger competing entry would
allow a strict improvement by reassigning that cell in (1).
Equality would preserve the value at the fixed parameters, and
refitting the changed prior would improve it strictly by the strict
KL inequality.

There are two cases.

* If every block of **every** minimizing hard partition fills its
  row-by-column rectangle on $S$, then $f(3-t)=T$ for all sufficiently
  small $t>0$.
* Otherwise take $\delta$ to be the least finite gap above, over all
  hard minimizers, and
  $A=\max_g\sum_{(z,i):\delta^g_{zi}=\delta}p_z$ over the same
  minimizers. Then $f(s)<T$ for every $s<3$ and
  $$
     T-f(3-t)\sim A\,t\,e^{-\delta/t}\qquad(t\downarrow0).
     \tag{2}
  $$

For the lower estimate on $T-f$, keep a fitted hard model fixed in
(1). Its gain at positive $t$ is
$$
 t\sum_z p_z\ln\left(1+\sum_{i:\delta^g_{zi}\text{ defined}}
                                      e^{-\delta^g_{zi}/t}\right).
$$
This proves strictness when appropriate and the required lower
asymptotic.

For the other direction use a fixed label alphabet of size $|S|$.
By compactness every optimum as $t\downarrow0$ approaches the finite
set of optimal deterministic channels on $S$. Work near one of them,
$g$, and write $w_{zi}=p_zr_i(z)$ for each wrong choice $i\ne g(z)$.
Let $\eta=\sum w_{zi}$. Call the wrong choices with finite gap
interior, and the rest exterior.

At a minimum close enough to $g$ and for $t$ small there are no
exterior moves. To see this return just the exterior mass $\eta_e$
to the original cell labels. In comparing the objective before and
after, use its variable part
$$
 2H(V,X)+2H(V,Y)-H(V)-tH(V,Z).
$$
Coordinates positive at $g$ contribute a difference bounded in
absolute value by $C\eta_e$, uniformly near $g$. At zero coordinates
of $(V,X)$ and $(V,Y)$ each exterior choice contributes to at least
one newly occupied bin. For each previously unused label it contributes
to two bins, one for each side. If a bin aggregates masses $w_j$, its
entropy is $\sum h(w_j)$ minus at most $\ln(|S|^2)\sum w_j$,
by the entropy of normalized weights. A previously unused label's
prior entropy is at most the sum of the entropies of its new cell
masses. Thus the objective before returning the mass minus the one
afterward is at least
$(2-t)\sum_{\rm ext} h(w_{zi})-C'\eta_e$. This is positive when
$0<\eta_e$ is sufficiently small and $t\le1$.

For interior moves the part at $t=0$ is smooth on the fixed marginal
supports. Its first derivative in $w_{zi}$ is exactly $\delta^g_{zi}$
by entropy differentiation. The full expansion is
$$
 T+\sum_{\rm int} w_{zi}
       [\delta^g_{zi}+t\ln(w_{zi}/p_z)-t]+O(\eta^2).          \tag{3}
$$
The remainder bound is uniform for small $t$. When all blocks are
rectangles there are no interior moves, proving the first case.
In the second case use $\sum w_{zi}\ln(w_{zi}/p_z)\ge
\eta\ln(\eta/|S|)$ by the log-sum inequality. For $\eta>0$ the
value in (3) at an optimizer is at most $T$, hence
$\eta\le e|S|\exp[-(\delta-C\eta)/t]$. Taking $C\eta\le\delta/4$
shows $\eta^2=o(t e^{-\delta/t})$. Minimizing the individual scalar
terms in (3) now gives the opposite bound in (2), since the minimum
of each is $-tp_z e^{-\delta^g_{zi}/t}$. There are only finitely
many $g$.

For example, the [sharp binary source](binary/README.md) has a
minimizing code isolating one diagonal cell. Its complementary
block has a missing interior cell. Thus even though several other
minimizing codes have rectangular blocks, it is in the strict case.


## 3. Posterior resampling has a spectral floor

On the active labels of a minimizer at $s$ define $K$ by drawing
a cell conditional on the label, then a new label from the cell
posterior. In $L^2(\pi)$ this is a positive semidefinite Markov
operator. A necessary condition for optimality is
$$
 K\succeq (s/3)I .                                           \tag{4}
$$
In particular the condition applies along the path, with no
assumption on source support or number of labels.

Take any $h(Z,V)$ with $\mathbb E[h|Z]=0$, and perturb the joint
probabilities by the factor $1+\varepsilon h$. This preserves the
source. The second derivative of the objective is nonnegative.
Writing $e(D)=\mathbb E\operatorname{Var}(h|D)$ gives
$$
 s\mathbb E h^2
 \le 2e(V,X)+2e(V,Y)-e(V)\le3e(V).                            \tag{5}
$$
Indeed each term $H(D)$ has second derivative
$-\mathbb E(\mathbb E[h|D])^2$, and the second inequality is
variance monotonicity. For $h=a(V)-\mathbb E[a(V)|Z]$ the left
norm squared is $\langle a,(I-K)a\rangle$ and $e(V)$ is
$\langle a,K(I-K)a\rangle$. Apply (5) to eigenvectors to get (4).
Equivalently the Gram matrix of the vectors
$(\sqrt{p_z}\,r_i(z)/\sqrt{\pi_i})_{z\in S}$ has all eigenvalues
at least $s/3$. This quantitatively strengthens the independence
of the components. It also gives
$1-\sum_z p_z\sum_i r_i(z)^2\le (1-s/3)(1-\sum_i\pi_i^2)$,
by applying (4) on the orthogonal complement of constants and
using the diagonal entries.

## 4. Exact information change under stable randomization

For $a>1$ take a common seed of independent positive $1/a$-stable
variables $C_i$. Given a probability vector $r$ set
$$
 Q_i(r)=\frac{r_i^a C_i}{\sum_j r_j^a C_j}.
$$
Equivalently let $C_i$ be the sum of the inverse $a$th powers of
the points of a unit Poisson process on $(0,\infty)$, using
independent processes. Its Laplace transform is
$\exp(-\Gamma(1-1/a)t^{1/a})$ by integration. Rescaling the points
by division by $r_i>0$ gives a process of rate $r_i$. Superposition
produces a unit process, with iid label marks of law $r$ independent
of all point locations. Ignore zero coordinates. Thus the random
normalizer has the same law for every $r$, and
$\mathbb E Q_i(r)=r_i$. Log moments are finite, for example by
the positive moments of order below $1/a$ and negative moments
given by the Laplace transform.

For **any** two vectors $r,u$ with $r\ll u$ one has exactly
$$
 \mathbb E D(Q(r)\Vert Q(u))=a D(r\Vert u).                    \tag{6}
$$
The factors $C_i$ cancel inside each log ratio. The two log
normalizers then cancel in expectation. The same identity includes
the KL cost of revealing the seed. If $d(r)=1-\sum r_i^2$, then
$$
 \mathbb E d(Q(r))=d(r)/a,\qquad
 \mathbb E H(Q(r))\le h_a d(r),\quad
 h_a=\psi(1)-\psi(1-1/a),                                    \tag{7}
$$
where $\psi$ is the log derivative of the gamma function.

Here are details for (7). Write $W_k$ for the normalized inverse
powers of the ordered points of the superposed process and
$\alpha=1/a$. For $q>\alpha$,
$$
 \mathbb E\sum_k W_k^q
 =\frac{\Gamma(q-\alpha)}{\Gamma(q)\Gamma(1-\alpha)}.
$$
Indeed the unnormalized powers form a Poisson process of intensity
$\alpha x^{-1-\alpha}dx$. Use the Laplace integral for the negative
$q$th power of their sum. The Poisson integration formula inserts
$\int x^q e^{-tx}\alpha x^{-1-\alpha}dx
=\alpha\Gamma(q-\alpha)t^{\alpha-q}$ into the Laplace transform
above, giving the stated integral. At $q=2$ this gives $1-\alpha$.
The negative derivative at one gives $\mathbb E H(W)=h_a$, justified
by the finite moment sum for a $q$ strictly between $\alpha$ and
one. For two iid draws of points using $W$, their labels disagree
exactly with probability $d(r)$ when the draws are distinct, and
never otherwise. For the entropy, conditional on $W$ and point
$k$ having label $i$, the total weight of that label lies in
$[W_k,1]$ and has mean $W_k+(1-W_k)r_i$. The chord of $-\ln$ thus
bounds its expected negative log by $(1-r_i)(-\ln W_k)$.
Average over $i,k,W$.

Now replace a latent channel $r(z)$ by $Q(r(z))$ using a seed $E$
independent of $Z$. Call the sampled label $V$ as before, since
its joint law with $Z$ is unchanged after averaging over $E$.
Write
$$
 R=I(E;V|Z),\quad D_X=I(E;Z|V,X),\quad D_Y=I(E;Z|V,Y),
 \quad D_0=I(E;Z|V).
$$
All of these are finite, and $D_0\ge\max(D_X,D_Y)$. Comparing the
randomized row predictor to $Q(u_x)$ with $u_x=P(V|x)$ shows
$$
 D_X\le(a-1)I(V;Y|X)
$$
and likewise on $Y$. In fact (6) averaged over $Z$ gives
$a I(V;Y|X)$, which by the divergence chain rule is
$I(V;Y|X,E)$ plus the nonnegative mean divergence of the actual
predictor $P(V|X,E)$ to $Q(u_x)$. Use $I(V;Y|X,E)=I(V;Y|X)+D_X$.

The mean change in the objective at $s$ under this randomization
is exactly
$$
 -sR+2D_X+2D_Y-D_0\le -sR+\tfrac32(a-1)B .
$$
This follows by expanding the four entropies and using
$I(E;V|X)=R-D_X$ and its analogues. In particular if the channel
is optimal at $s$, writing $H=H(V|Z)$ and $d=\mathbb E_Z d(r(Z))$,
we have for every $s'\in[0,3]$
$$
 f(s')\le f(s)-sH+\tfrac32(a-1)B+s' h_a d .
 \tag{8}
$$
Taking $s'=s$ controls the derivative along the path. More generally,
if a channel minimizes $M+B+sH+\lambda d$ with $\lambda\ge0$,
then by (7)
$$
 s(H-h_a d)+\lambda(1-1/a)d\le\tfrac32(a-1)B .
$$
For $s=0$ this implies $\lambda d\le3B/2$ by letting $a$ decrease
to one.

The refinement identities retain a free parameter and require no
contact assumptions. A limitation is that $h_a$ grows as $1/(a-1)$
near one. Merely integrating the upper bounds in (8) has not
given a sharp ratio. The spectral condition and the two exact
divergence remainders provide additional restrictions on how
different stages of this path can behave.

