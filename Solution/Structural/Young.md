# The large-circle limit, sharp Young inequality and a strict gap

The numerical lower examples suggest studying a translation-invariant
channel at a scale much smaller than the alphabet. We give a rigorous
limit theorem. It applies to a particular class of finite sources by
taking limits. The universal problem retains exactly its original
definition. All the results below are paper proofs.

**Main results.** With a noise density $D$ on the line and an
increasingly long uniform input, let $\tau_\infty(D),T_\infty(D)$
be the two limits defined below. In nats, with
$\tau_0=3\ln(2/\sqrt3)=0.4315231086\ldots$,

* The stochastic score is an infimum of relative entropies against
  cubes of mixtures of convolutions. It is always at least $\tau_0$.
  Equality holds **exactly for Gaussian noise**. Scores approaching
  $\tau_0$ force the noise density to approach the Gaussian family
  in total variation, allowing translation and dilation.
* There is an absolute $\varepsilon>0$ with
  $T_\infty(D)\ge\tau_0+\varepsilon$ for every such $D$.
  The obstruction is uniformity on sections of a deterministic
  block. It persists even if a non-Gaussian $D$ is chosen to make
  the deterministic problem as cheap as possible.
* The unrestricted deterministic limit is an infimum over finite
  strips. A ratio $T_\infty(D)/\tau_\infty(D)$ is a lower bound
  on $C^*$. An upper bound on the deterministic limit alone
  cannot give this inference.

The strict improvement in the second result is qualitative. The
[finite block certificates](packing/README.md) give substantially
stronger numerical information on $C^*$.

## 1. Finite sources, circles and strips

For definiteness suppose the probability density on the real line
satisfies $D(d)\le A e^{-a|d|}$ for some finite $A$ and $a>0$.
Let $X$ be uniform on $[0,L)$, $N$ independent of $X$ with density
$D$, $Y=X+N$, and $\bar Y=Y\bmod L$. Let $\bar N=N\bmod L$
have density $D_L$. We use $h$ for differential entropy and $H$
for discrete entropy. All the differential entropies used below
are finite by the envelope assumption, also conditional on a
positive-probability finite label. All optimizations in this note
on continuous observations are infima over **finite** label sets
of arbitrary size.

Define $\tau_L,T_L$ by the original information scores on the
circle experiment $(X,\bar Y)$, using a finite channel or a
finite-valued measurable function, respectively. These scores
are limits of the finite scores on dividing each side into $n$
equal bins and using the actual joint bin masses. To see this,
write the score with $Z$ the observed pair as
$$
 I+3I(V;Z)-2I(V;X)-2I(V;\bar Y),\qquad I=I(X;\bar Y).
$$
For a channel defined on the bins, lifting to the continuous
experiment preserves $I(V;Z)$ and can only increase the coordinate
informations. The input information on the bins tends to $I$,
since the joint density is bounded on this compact domain and
its bin averages converge in $L^1$. This gives the lower limit.
For the opposite direction, average any finite channel on the
bins. Its joint and marginal information terms converge by
$L^1$ approximation, or by continuity of the finite label entropy
and convergence of the conditional probabilities. For a deterministic
channel use instead the most frequent label in each bin pair.
The error probability tends to zero by the same approximation of
the indicator functions, which preserves convergence of all the
terms. This argument works as the mesh goes to zero without
requiring nested grids. The binned joint law is invariant under
simultaneous cyclic shifts and has uniform marginals.

On the strip experiment $(X,Y)$, define
$$
 S_L(V)=\mathcal E_{XY}(V)+h(Y)-\ln L.
$$
Write $P_L$ for its infimum, with either the deterministic or
stochastic restriction, and $C_L$ for the corresponding circle
value. The same comparison holds for both:
$$
 -H(K)\le P_L-C_L\le 2H(K),\qquad K=\lfloor Y/L\rfloor .     \tag{1}
$$
In fact $H(K|X,\bar Y)=h(D)-h(D_L)$. Put $s=0$ for the stochastic
problem and $s=3$ for the hard problem. In both, the objective
on the circle can be minimized over channels by adding
$sH(V|X,\bar Y)$ to the error. At $s=3$ the result follows
by concavity in the channel of
$I+3H(V)-2I(V;X)-2I(V;\bar Y)$, decomposing a channel by
one independent uniform seed and cumulative label probabilities.
For the strip, use a deterministic $V$ when $s=3$.
A channel on the strip induces a channel on the circle by averaging
out $K$. The strip value $S_L(V)$ minus the resulting circle
objective is exactly
$$
 -H(K|X,\bar Y)+2H(K|V,\bar Y)+(3-s)I(V;K|X,\bar Y).
$$
This follows by writing
$\mathcal E=I+2H(V|X)+2H(V|Y)-H(V)-3H(V|X,Y)$.
The expression gives the lower bound in (1), and using a circle
channel which ignores $K$ gives the upper bound. Since
$\mathbb E|K|=\mathbb E|N|/L$, comparison of $|K|$ with a
geometric variable of the same mean, and encoding a sign only
for nonzero values, give $H(K)=O_D((1+\ln L)/L)$ at infinity.

The advantage of the correction to the strip value is **exact
concatenation**. With $q_i$ the joint density on $(X,Y)$ given
label $i$ of prior $\pi_i$, and
$F(q)=3h(q)-2h(q_X)-2h(q_Y)$, one has
$$
            S_L(V)=2h(D)-\sum_i\pi_i F(q_i).                 \tag{2}
$$
This is the original score identity using
$h(X,Y)=\ln L+h(D)$. Join two strips by keeping their two label
alphabets disjoint. The conditional densities on the second
strip are merely translated, thus $L P_L$ is subadditive in $L$.
It is bounded above on bounded positive lengths even at zero:
the one-label test has cost $2h(Y)-h(D)-\ln L$, and $h(Y)$
is bounded above on bounded lengths by its second moment.
For any fixed length $\ell$ tile a long strip by copies of length
$\ell$ and one shorter remainder. Dividing by the total length
and using (1) proves
$$
       \lim_{L\to\infty} C_L=\lim_{L\to\infty}P_L
          =\inf_{L>0}P_L .                                    \tag{3}
$$
These are the claimed limits $\tau_\infty(D),T_\infty(D)$.
In particular the limits include all finite-label codes using both
observations, even codes that depend on the strip length.

## 2. The stochastic limit as a divergence radius

For probability densities $a,b$ on $\mathbb R$ set
$$
 C_{a,b}(d)=\int a(x)^{2/3} b(x+d)^{2/3}\,dx .
$$
Let $\mathcal C$ denote finite convex combinations of these
functions. For a nonnegative integrable reference density $g$,
not necessarily normalized, set
$D_{\rm KL}(D\Vert g)=\int D\ln(D/g)$, infinite for a support
failure. Then
$$
 \boxed{\displaystyle
   \tau_\infty(D)=\inf_{C\in\mathcal C}D_{\rm KL}(D\Vert C^3).
 }                                                            \tag{4}
$$
Here $C^3$ is a subprobability density by Young's inequality.

To prove (4), apply the same log-sum variational identity as in
[Interpolation](Interpolation.md) to the strip. For probability
vectors $\pi$ and density pairs $a_i,b_i$ let
$R(x,y)=\sum_i\pi_i a_i(x)^{2/3}b_i(y)^{2/3}$. The minimum
strip score, in the sense of infimum, is
$$
             -h(D)-3\sup_R\mathbb E\ln(LR(X,Y)).
$$
Indeed choosing a posterior and fitting the prior and conditional
marginal densities gives the entropy identity (2). Conversely
at fixed parameters the Gibbs posterior maximizes the log-sum
lower bound. Gibbs' inequality makes the formula valid also for
arbitrary trial densities, taking negative infinite log means
on support failures. Conditional on $N=d$, Jensen gives
$\mathbb E[\ln(LR)\mid N=d]\le\ln C(d)$ with
$C=\sum\pi_i C_{a_i,b_i}$, extending densities by zero as needed.
This proves the lower bound in (4).

On the circle the analogous variational formula gives
$$
 \tau_L=-h(D_L)-3\sup_{C_L}\mathbb E\ln C_L(\bar N),
$$
where $C_L$ is formed by the same convolutions and mixing
on the circle. Jensen again gives one direction. In the other
direction simultaneously translate the templates by a uniform
shift. This replaces $R(x,y)$ by $C_L(y-x)/L$. To use only
finite labels, first mix in an arbitrarily small fraction of
the uniform templates, which costs at most $-3\ln(1-\epsilon)$.
Approximate the other templates by continuous densities in $L^1$.
Their $2/3$ powers converge in $L^{3/2}$ and the convolutions
in $L^3$ by Young's inequality. The log means converge by the
positive floor and boundedness of $D_L$. The translation average
can now be approximated uniformly by finite Riemann sums.

Periodize any templates on the line by **summing their densities**
over translates. The resulting convolution $C_L$ satisfies
$C_L(d\bmod L)\ge C(d)$ for almost every $d$. Indeed
$$
 \sum_j A_j^{2/3}B_j^{2/3}
   \le(\sum_j A_j)^{2/3}(\sum_j B_j)^{2/3}
$$
by Cauchy–Schwarz and the monotonicity of sequence norms.
Apply this pointwise to the matching translates, then integrate.
Consequently $\tau_L\le -h(D_L)-3\mathbb E\ln C(N)$.
Now $h(D_L)\to h(D)$ by (1) and its proof. This proves (4).
On a finite group the circle calculation holds with sums,
no limiting steps and exact attainment. In particular the
analogous formula is exact for the finite cyclic lower examples.

## 3. The Gaussian and the uniform-section obstruction

The following argument also proves the stochastic lower bound
directly from the components of an arbitrary strip. For a joint
density $q$ write $a,b,c$ for its $X,Y,Y-X$ densities. Let
$$
 \mathcal J(q)=I_q(X;Y)+I_q(X;Y-X)+I_q(Y;Y-X).
$$
The linear changes of variables between each pair of coordinates
have determinant of magnitude one. Therefore
$$
 \begin{aligned}
 \mathcal J(q)&=2[h(a)+h(b)+h(c)]-3h(q)
       =3D_{\rm KL}(q\Vert W),\\
 W(x,y)&=[a(x)b(y)c(y-x)]^{2/3},\\
 S_L(V)&=\sum_i\pi_i[\mathcal J(q_i)
                           +2D_{\rm KL}(c_i\Vert D)] .          \tag{5}
 \end{aligned}
$$
Here (5) follows from (2) because $\sum_i\pi_i c_i=D$.
By the classical sharp Young convolution inequality of Beckner
and Brascamp–Lieb at $(3/2,3/2,3)$ and Hölder,
$$
 \int W\le\|C_{a,b}\|_3\le\sqrt3/2=:A_* .
$$
Normalizing $W$ in (5) proves $\mathcal J(q)\ge-3\ln A_*=\tau_0$.
For any Gaussian $D$, take $a,b$ Gaussian with the variance of $D$
and means differing by its mean. Direct integration gives
$C_{a,b}^3=A_*^3D$, so (4) is sharp. More generally,
$$
 \tau_0\le\tau_\infty(D)
    \le\tau_0+\inf_{G\ {\rm Gaussian}} D_{\rm KL}(D\Vert G).
$$

Here is a useful stability statement. If $\mathcal J(q)$
approaches $\tau_0$ along a sequence, then after separate
translations of $x,y$ and a common dilation, $q$ approaches
in total variation the centered bivariate Gaussian with both
variances one and correlation $1/2$. To see this, $\int W\to A_*$
and $D_{\rm KL}(q\Vert W/\int W)\to0$.
The functions $a^{2/3},b^{2/3}$, with the first reflected,
nearly extremize Young's inequality. By
[Michael Christ, *Near-extremizers of Young's inequality for*
$\mathbb R^d$, Theorem 1](https://arxiv.org/abs/1112.4875),
they approach an extremizing Gaussian pair in $L^{3/2}$.
One can take absolute values, normalize and use the equal-width
property at equal exponents. Thus, in the coordinates just
specified, $a,b$ approach standard Gaussians in $L^1$ and
$C_{a,b}$ approaches their convolution of powers in $L^3$.
Writing $r=C_{a,b}^3/\|C_{a,b}\|_3^3$, we have
$$
 1-o(1)=\int r^{1/3}c^{2/3}
       \le(\int\sqrt{rc})^{2/3}\le1 .
$$
Thus $c$ approaches the standard Gaussian too. The map from
the three $L^{3/2}$ factors to their product on this plane is
continuous into $L^1$ by the same Young and Hölder inequalities,
using a telescoping difference. Hence $W/\int W$ tends to the
asserted joint Gaussian. Pinsker's inequality finishes the proof.

If $\tau_\infty(D)$ approaches $\tau_0$ along varying noises,
choose a near-optimal strip for each by (3). From (5) there is
a component simultaneously near equality in $\mathcal J$ and
with $D_{\rm KL}(c_i\Vert D)$ small, since the two nonnegative
gaps have small sum on average. The stability statement gives
the asserted total variation result for $D$. For a fixed
density this implies it is Gaussian: an $L^1$ limit of Gaussian
densities of mass one is Gaussian, since tightness bounds the
means and variances and concentration at a point is impossible.

Finally in every deterministic strip block of positive mass,
the conditional distribution of $X$ given $Y-X=d$ is uniform on
a measurable set of finite positive length for almost every
$d$ in that component. This property is invariant under the
translations and dilation above. No such sequence of component
laws can converge in total variation to the stated Gaussian.
Indeed every uniform law on a set of length $m$ has overlap
with a standard Gaussian density $\varphi$ at most
$$
          \int_{-m/2}^{m/2}\min(\varphi(x),1/m)\,dx .
$$
This follows by centering the set for the symmetric decreasing
integrand. The continuous upper bound is strictly less than one
for every $m>0$ and tends to zero at both endpoints. Affine
invariance gives a fixed separation from **every** nondegenerate
one-dimensional Gaussian. Convergence of the joint laws would
contradict this: the mean total variation of the conditional
laws against the limiting Gaussian conditionals, averaged over
the current difference marginal, is at most twice the joint
total variation by the triangle inequality. The limiting
conditional variances are $3/4$.
Thus the infimum of $\mathcal J$ on uniform-section laws exceeds
$\tau_0$. Equations (3) and (5) give the claimed uniform positive
gap for $T_\infty$. $\square$

This explains the cost of Gaussian stochastic components at this
scale and one obstacle to matching them by a hard partition.
The uniform-section condition by itself does not enforce that
different blocks fit together. Determining the sharp constant
even in this limit remains a separate optimization problem.
