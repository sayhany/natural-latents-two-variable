# The cost of using one copy

All logarithms here are natural. Divide scores by $\log 2$ for the units of the challenge.
This note uses Lorell's entropy envelope and kernel duality. The fractional partition,
complex norm and asymptotic arguments below are paper proofs. The linked Lean modules
prove the statements specified in the last section.

## Results

Write $Z=(X,Y)$, let $\tau(p)$ be the minimum stochastic score, and let $T(p)$ be
the minimum deterministic score. Let $p^n$ be the law of $n$ independent copies, with
the $X$ coordinates grouped together and the $Y$ coordinates grouped together.

* For every finite law, $\tau(p^n)=n\tau(p)$ and
  $\tau(p)=\lim_{n\to\infty} T(p^n)/n=\inf_{n\ge1}T(p^n)/n$.
* For fixed $p$ the excess $T(p^n)-n\tau(p)$ is at most
  $\frac32\log n+O_p(1)$.
* If $p$ has full support and $T(p)>\tau(p)$, then
  $$T(p^n)=n\tau(p)+\tfrac32\log n+O_p(1).$$
  The lower bound holds under the more general condition in Section 4.
* The same expansion holds for the **fractional partition** optimum. Turning a
  fractional partition into a partition costs at most three nats at any block length.
  Thus the logarithmic cost comes from restricting the component laws to conditional
  restrictions of $p^n$. It persists even if overlaps between those restrictions are
  allowed.

The coefficient is for a fixed finite source. The constants inside $O_p(1)$ are
not uniform in the source. This expansion alone does not determine the universal ratio.

## 1. Entropy and optimal kernels

Put $F(q)=3H(q)-2H(q_X)-2H(q_Y)$ and
$\Psi(p)=2H(p)-H(p_X)-H(p_Y)$. Write a finite latent as
$p=\sum_i\pi_i q_i$ and ignore zero weights. Its score is
$\Psi(p)-\sum_i\pi_i F(q_i)$. Lorell proves this identity, attainment and the
following duality in [Envelope.lean](https://github.com/DLorell/stoch_to_det/blob/299c75264b07db05eab8e6d232ef88e0988f4790/stoch_to_det/Envelope.lean)
and [Duality.lean](https://github.com/DLorell/stoch_to_det/blob/299c75264b07db05eab8e6d232ef88e0988f4790/stoch_to_det/Duality.lean).
The challenge's arbitrary measurable latent gives the same optimum by exact finite
compression and the converse in [Challenge.lean](Challenge.lean).

For a complex matrix $W$ let
$$
 N(W)=\sup_{\|a\|_{3/2},\|b\|_{3/2}\le 1}
       \left|\sum_{xy} W_{xy}a_x b_y\right|.
$$
This equals the $\ell^{3/2}\to\ell^3$ operator norm. For nonnegative matrices,
absolute values allow nonnegative inputs. A feasible kernel $w$ is positive on
the support $S$ of $p$, zero elsewhere, and $N(w)\le1$. There exists an optimal
kernel with
$$\tau(p)=\Psi(p)+3\sum_{z\in S}p_z\log w_z.$$
For any $q$ supported on $S$ put
$$G_w(q)=3\sum_z q_z\log\frac{q_z}{w_z q_X(x)^{2/3}q_Y(y)^{2/3}}.$$
For a feasible $w$ the denominator is a subprobability, so $G_w(q)\ge0$,
with equality exactly when $q_z=w_z q_X(x)^{2/3}q_Y(y)^{2/3}$ throughout $S$.
Such a law is called a contact. For an optimal $w$, the excess of a latent's
score over $\tau(p)$ equals $\sum_i\pi_iG_w(q_i)$. In particular every active
component of every optimal latent is a contact of this same $w$.

For arbitrary complex matrices, $N(W\otimes V)=N(W)N(V)$. Here is the direction
that needs proof. Group a test vector $a$ by its first index into slices $a_x$
and likewise $b_y$. First apply $V$ on the second index and then $W$ on the
first. If $c_{xv}=\sum_u V_{vu}a_{xu}$, the output norm is at most
$$
 N(W)\left(\sum_v\left(\sum_x|c_{xv}|^{3/2}\right)^2\right)^{1/3}
 \le N(W)\left(\sum_x\left(\sum_v|c_{xv}|^3\right)^{1/2}\right)^{2/3}
 \le N(W)N(V)\|a\|_{3/2}.
$$
The middle inequality is the triangle inequality in $\ell^2$ applied to
$(|c_{xv}|^{3/2})_v$ and then raised to $2/3$. Product tests give equality.
Using independent optimal latents for the upper bound and product kernels for
the lower bound gives stochastic additivity, including for different sources.
In particular $w^{\otimes n}$ is optimal for $p^n$.

## 2. The intermediate optimization and its exact dual

For nonempty $A\subseteq S$, put $m_A=p(A)$ and $q_A=p\,1_A/m_A$.
A fractional partition consists of numbers $\lambda_A\ge0$ with
$\sum_{A\ni z}\lambda_A=1$ for all $z\in S$. These are exactly the latent laws
with components $q_A$ after combining repeated components. The prior of $A$
is $\lambda_A m_A$. The indicator-valued solutions are deterministic partitions.
Write $T_f$ for the minimum score in this linear program. Thus
$$
 \tau\le T_f\le T,\qquad
 T_f-\tau=\min_\lambda\sum_A\lambda_A m_A G_w(q_A).
$$

A useful dual quantity for $W$ positive on $S$, zero elsewhere, is
$$
 K_p(W)=\max_{A\ne\emptyset}\exp[-G_W(q_A)/3].
$$
It is homogeneous of degree one in $W$. Linear programming duality gives
$$
 T_f(p)=\Psi(p)+3\max_{K_p(W)\le1}\sum_{z\in S} p_z\log W_z.
$$
Indeed maximizing $\sum_A\lambda_A m_A F(q_A)$ has the dual of minimizing
$\sum_z p_z c_z$ subject to $\sum_z q_A(z)c_z\ge F(q_A)$ for every $A$.
Write $c_z=-3\log W_z$. The LP is feasible, finite and bounded.

The following identity turns an exponential number of masks into a variational
test over the two marginal simplices and one scalar. For probabilities $u,v$
write $R_z=W_z u_x^{2/3}v_y^{2/3}$. Then
$$
 K_p(W)=\sup_{u,v,a}
 e^{1-a}\sum_z p_z\, [a+\log(R_z/p_z)]_+ . \tag{1}
$$
Here the supremum runs over the two probability vectors and $a\in\mathbb R$.
Terms with $R_z=0$ are zero. To prove (1), optimize the positive part by
choosing a subset $A$, then maximize in $a$. For fixed $A$ and positive $R$,
the maximum occurs at $a=1-\mathbb E_{q_A}\log(R/p)$ and equals
$m_A\exp(\mathbb E_{q_A}\log(R/p))$. The maximizing $u,v$ are the marginals
of $q_A$ by Gibbs' inequality. Zeros follow by continuity or by omitting
zero-weight coordinates. Equivalently
$$
 K_p(W)=\sup_{u,v,b}\sum_z R_z\,k\big(\log(R_z/p_z)+b\big),
 \qquad k(s)=(1+s)_+e^{-s}. \tag{2}
$$
This identity is one way of seeing the distinction between general mixtures
and fractional partitions. Dropping $k\le1$ recovers the usual norm test.

## 3. Rounding a fractional partition and flattening an arbitrary mixture

**Rounding.** Draw independent clocks of rates $\lambda_A>0$. Assign each cell
to the first ringing set that contains it. The chosen index at $z$ has the
required distribution, since the sum of the rates of all sets covering $z$
is one. Let $E$ denote all clocks and $J$ the winner. Given $E$ and $J=A$,
the conditional law is $q_A$ restricted to the surviving cells. If their mass
under $p$ is $M_A$, the divergence to $q_A$ is $\log(m_A/M_A)$.

More generally, refining any latent $J$ by independent seed information
conditional on its simulated output changes the expected score by
$$3I(Z;E\mid J)-2I(X;E\mid J)-2I(Y;E\mid J)$$
when $E$ is independent of the original $Z$. This follows by expanding the
three conditional entropies in $F$. At clock time $E_A=t$, the conditional
mean of $M_A$ is $m_Ae^{-(1-\lambda_A)t}$. Independence between cells is
unnecessary. By concavity of $x\log(m_A/x)$ and integration against
$\lambda_A e^{-\lambda_A t}dt$,
$$
 I(Z;E\mid J)=\sum_A\mathbb E[M_A\log(m_A/M_A)]
 \le\sum_A m_A\lambda_A(1-\lambda_A)\le1.
$$
Hence some deterministic partition has score at most the fractional score
plus $3\sum_A m_A\lambda_A(1-\lambda_A)$. This proof uses the shared
exponential race, as in Benson's work. The surviving-mass estimate uses
the constant posterior of each component on its own set. The algorithm
may also enumerate all clock orders to find a minimizing order.

**Flattening.** For any latent $L$ let $r_i=q_i/p$ on $S$. Given $(L,Z)=(i,z)$
draw $B=\log r_i(z)-E_0$ with $E_0$ an independent unit exponential.
Conditionally on $L=i$, the joint density of $Z=z,B=b$ is
$$p_z e^b\,1_{\{r_i(z)\ge e^b\}}.$$
Thus $Z\mid i,b$ is a conditional restriction of $p$. Only finitely many
distinct sets occur, so merging equal components gives a fractional partition
without changing the score. Its excess over the score of $L$ is
$$
 3I(Z;B\mid L)-2I(X;B\mid L)-2I(Y;B\mid L).
$$
Since $h(E_0)=1$ in differential entropy units,
$I(Z;B\mid L=i)=h(B\mid L=i)-1$. Gaussian maximal entropy and the preceding
rounding give
$$
 T(p)-\operatorname{score}(L)
 \le \tfrac32\sum_i\pi_i\log\!\left(2\pi e\big(1+\operatorname{Var}_{q_i}\log r_i\big)\right).
 \tag{3}
$$
Here $\pi$ inside $2\pi e$ is the circle constant. The information density
is evaluated only on active cells. All differential entropies exist, since
each density is a finite mixture of translated negative exponentials.
Taking $n$ independent copies of an optimal latent, then using independence
within every component and Jensen's inequality, gives
$$
 T(p^n)-n\tau(p)\le
 \tfrac32\log\!\left(2\pi e\big(1+n\sum_i\pi_i\operatorname{Var}_{q_i}\log r_i\big)\right).
 \tag{4}
$$
In particular, the one-copy stochastic optimum is the limiting deterministic
cost per copy.

## 4. A Fourier test valid for all partition blocks

Choose an optimal kernel $w$. Define $J_z=\log(w_z/p_z)$ on $S$ and
$W_t(z)=w_z e^{itJ_z}$ there, with zero off $S$. Then
$$
 A_n=\frac{2}{\pi}\int_{\mathbb R}
             \frac{N(W_t)^n}{(1+t^2)^2}\,dt,\qquad
 T(p^n)-n\tau(p)\ \ge\ T_f(p^n)-n\tau(p)\ \ge\ -3\log A_n. \tag{5}
$$
This certificate does not require computing any partition. In fact each
single block has defect at least $-3\log A_n$.

To prove (5), majorize the function $k$ of (2) by
$k_0(s)=(1+|s|)e^{-|s|}$. For $0<u<1$ the needed inequality at $s=-u$
is $\log((1+u)/(1-u))\ge2u$, which follows by differentiation.
The two other regions follow directly. The Fourier representation is
$$k_0(s)=\frac{2}{\pi}\int_{\mathbb R}\frac{e^{its}}{(1+t^2)^2}\,dt.$$
For example, take the Fourier transform of $e^{-a|s|}$ at $a=1$ and
subtract its derivative in $a$ there. Both transforms are integrable,
so Fourier inversion applies. Inserting this majorant into (2), the
complex sum at frequency $t$ is, up to a unit phase, the bilinear pairing
of $W_t$ against $u^{(2/3)(1+it)}$ and $v^{(2/3)(1+it)}$. At zero
coordinates set these test vectors to zero. Both have $\ell^{3/2}$ norm
one. The same computation for the optimal product kernel yields
$K_{p^n}(w^{\otimes n})\le A_n$ by the complex tensor identity of Section 1.
This proves the assertion. In particular $0<A_n\le1$.

**Cycle condition.** Suppose the support is connected and some even cycle of
its bipartite support graph has nonzero alternating sum $\Delta$ of $J$.
Then for some $c>0$ independent of $t$,
$$N(W_t)\le1-c\sin^2(t\Delta/2). \tag{6}$$
For a proof, take arbitrary unit test vectors. The positive weight at an
edge is $w_{xy}|a_x||b_y|$. Their sum is at most one. Every pair of
nonnegative unit vectors giving sum one has strictly positive weights on
all support edges. Indeed at a maximum, equality in Hölder makes the
support of each vector precisely the neighbors of the support of the
other. Connectivity propagates positivity. Consequently, by compactness
there exist $\eta,\delta>0$ such that whenever the sum is at least
$1-\delta$, every weight on the selected cycle is at least $\eta$.
Subtract a common phase from the terms so that their sum is nonnegative
real, and write $s_e$ for their unit phases on the cycle. Their alternating
product equals $e^{it\Delta}$, since vertex phases cancel. If the cycle
has length $k$,
$$
 4\sin^2(t\Delta/2)\le\left(\sum_{e}|1-s_e|\right)^2
 \le 2k\sum_{e}(1-\operatorname{Re}s_e).
$$
The loss in real part is at least $2\eta\sin^2(t\Delta/2)/k$. When the
positive weight sum is below $1-\delta$, use the triangle inequality.
Take $c=\min(\delta,2\eta/k)$.

Since $1-x\le e^{-x}$, divide the real line into periods of length
$2\pi/|\Delta|$ centered at the zeros of the sine in (6). On each
period, $|\sin(t\Delta/2)|$ is at least $|\Delta|/\pi$ times the
distance to its center. The integral of the resulting Gaussian on
each interval is $O(n^{-1/2})$. The sum of the suprema of $(1+t^2)^{-2}$
over these intervals is finite. Thus $A_n=O_p(n^{-1/2})$, proving
the claimed lower expansion. This argument permits arithmetic information
densities and zeros outside $S$.

**Full support.** For full support the cycle condition is automatic if
$T(p)>\tau(p)$. Suppose instead that all alternating sums vanish. Then
$R_{xy}=p_{xy}/w_{xy}$ is rank one, by the four-cycle identities.
Use any optimal mixture with positive priors, and write $a_i=q_{i,X}^{1/3}$
and $b_i=q_{i,Y}^{1/3}$ entrywise. All are positive by connectedness.
The contact equations give
$$R=\sum_i\pi_i a_i^2 (b_i^2)^\top,\qquad
  w b_i^2=a_i,\qquad w^\top a_i^2=b_i.$$
In particular the matrix $C=R w^\top$ has rank at most one, and
$C_{xx'}=\sum_i\pi_i a_i(x)^2 a_i(x')$. Hölder gives
$C_{xx'}\le C_{xx}^{2/3} C_{x'x'}^{1/3}$. Rank one forces equality
simultaneously here and in the reversed inequality with $x,x'$ interchanged.
The equality condition implies that all $a_i$ are proportional as functions
of $x$, hence identical by $\sum_x a_i(x)^3=1$. Therefore the $b_i$ and the
$q_i$ are identical too. The stochastic optimum is attained by a constant,
contradicting strict loss. Full support matters for this implication. An
acyclic graph has no cycle on which to run the test.

## 5. Lean statements

* [Equality.lean](Equality.lean) and [Hypercontractive.lean](Hypercontractive.lean)
  characterize zero loss by the norm inequality on each positive connected
  component.
* [Tensor.lean](Tensor.lean) proves additivity of $\tau$ and subadditivity of $T$
  using nonnegative kernels on arbitrary finite supports.
* [LogBudget.lean](LogBudget.lean) proves the uniform bound
  $T\le(3a-1)\tau/2+3\log(1+1/(a-1))$ for $a>1$, and consequently
  $T\le\tau+3+3\log(1+\tau/2)$ for $\tau>0$. It uses a direct telescoping
  estimate on Olson's Gamma price. This is a distinct argument from (3).
* [Regularization.lean](Regularization.lean) proves the limit and infimum by
  that uniform estimate, including zero error. [Challenge.lean](Challenge.lean)
  proves that for any nonnegative $c$, the frozen statement is equivalent to
  $nT(p)\le c\,T(p^n)$ for every finite $p$ and positive integer $n$.
  This gives a purely deterministic way to investigate the sharp ratio.

