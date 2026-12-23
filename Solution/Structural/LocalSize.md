# Local dimension of the optimal latent and posterior lists

These are uniform bounds for the original stochastic optimum. Parts of
the argument work for all the weights in [Geometry.md](weighted/Geometry.md).
The proofs in this note are outside Lean.

Let $P$ be a contact law of a fixed normalized kernel on a connected
finite support. Write $I_P=I_P(X;Y)$, $h(P,R)=\sum\sqrt{PR}$ and
$d(P,R)=\sqrt{1-h(P,R)}$. For a fixed $b=1+\rho$, $1/2\le\rho<1$,
all contacts obey the $L^b$ bilinear inequality. Unless specifically
stated otherwise, all contacts being compared use this same kernel
and exponent. The following bounds do not involve the alphabets.

* **Local packing.** Fix $D<\infty$ and $\eta,\delta>0$. If $I_P\le D$,
  the number of contacts $R$ satisfying $h(P,R)\ge\eta$ and pairwise
  distances at least $\delta$ is bounded by $N(D,\eta,\delta,\rho)$.
  The log of this bound grows at most polynomially in $1+D$ when
  the other parameters are fixed.
* **Small scales.** Even on a ball of radius $s$ about $P$ the number
  of contacts separated by $s/2$ stays bounded as $s\downarrow0$.
  At sufficiently small scales the log of the bound is
  $O_\rho((1+D)^2)$.
* **Isolation of nearly independent components.** For every
  $\eta>0$ there is $\kappa(\eta,\rho)>0$ such that two distinct
  contacts of affinity at least $\eta$ each satisfy $I_P\ge\kappa$.
* **Lists.** Given $\varepsilon>0$, every source has a finite latent
  of score at most $(1+\varepsilon)\tau$ such that, separately given
  $X$, $Y$ or $(X,Y)$, a list of at most $L(\varepsilon)$ possible
  labels misses the true label with probability at most
  $\varepsilon\tau$. Lists can be obtained by a posterior cutoff.
  Both errors are relative to the original optimum, even if tiny.

These bounds control local multiplicity. They do not give an upper
bound on the global size of a worst-case instance.

## 1. A quantitative dichotomy for likelihood ratios

Let $P,R$ be two contacts, with affinity at least $0<\eta\le1$.
Under $R$ put $A=\ln(R_X/P_X)$ and $B=\ln(R_Y/P_Y)$. Then
$$
 \mathbb E_R[e^{-B/b}|X]=e^{-\rho A/b}.
$$
Consequently for $t,s>0$,
$$
 (1-e^{-s/b})R(A\ge t)\le
 R(A\ge t,\ B\ge \rho t-s)
 \le [R(A\ge t) R(B\ge\rho t-s)]^{1/b}.                     \tag{1}
$$
The first inequality uses conditional Markov, the second component
hypercontractivity. With $u(t)$ the larger of the two marginal upper
tails, (1) implies
$$
  -\ln u(t)\ge\rho^{-1}
       [-\ln u(\rho t-s)+b\ln(1-e^{-s/b})].
$$
Take $t_0=2\ln(2/\eta)$ and $\alpha=\eta^2/4$.
On $A\ge t_0$ the contribution to marginal affinity is at most
$e^{-t_0/2}$, while on the complement it is at most the square root
of its $R$-probability. Marginal affinity is at least $\eta$,
so $u(t_0)\le1-\alpha$. Choose $s>0$ with
$-b\ln(1-e^{-s/b})\le(1-\rho)\alpha/2$.
At the points $t_{k+1}=(t_k+s)/\rho$ induction gives
$$
             u(t_k)\le\exp(-\alpha\rho^{-k}/2).               \tag{2}
$$
As $t_k\le(t_0+s/(1-\rho))\rho^{-k}$, this gives a uniform
exponential tail on the whole half-line. The negative tail under $R$
is at most $e^{-t}$ by change of measure. The same statements hold in
the reverse orientation. The joint log ratio is $(A+B)/b$.
In particular both directed KL divergences are bounded for a fixed
positive overlap. Small cell probabilities do not invalidate (2).

## 2. Mutual information bounds spectral dimension

Let $Tg=\mathbb E_P[g(Y)|X]$ act between the marginal $L^2$ spaces.
The following rank estimate only uses hypercontractivity of $P$.
For $0<\lambda\le1$ let $k$ count singular values of $T$ at least
$\lambda$, including the constant one, and set
$$
 \xi=\frac{\ln\lambda}{\ln\rho},\quad
 B_4=\lambda^{-1}2^\xi,\quad p_0=\frac{\lambda^2}{4B_4^4}.
$$
Then
$$
             k<\frac{8 e^2}{p_0\lambda^4}
                     \left(\frac{I_P+1}{p_0}\right)^{2\xi}.  \tag{3}
$$

Indeed a unit vector $f$ in the corresponding left singular subspace
satisfies
$$
                 \|f\|_q\le\lambda^{-1}(q/2)^\xi\quad(q\ge2).
$$
Both $T$ and $T^*$ contract $L^p$ to $L^{p/\rho}$ for $p\ge b$
by applying the $b$ to $b/\rho$ inequality to powers. Write $f$
as the output of $m$ alternating operators, the last one $T$,
by dividing its singular coefficients by the $m$th powers of
their singular values. The input $L^2$ norm is at most
$\lambda^{-m}$. Choose the least $m\ge0$ with $2\rho^{-m}\ge q$.
The right subspace has the same estimate.

Let $F(x),G(y)$ be the vectors of left and right singular functions
in corresponding orthonormal bases. Under $P$ we have
$\mathbb E\langle F,G\rangle\ge\lambda k$ and
$\mathbb E\langle F,G\rangle^2\le B_4^4 k^2$ by Cauchy–Schwarz
and the fourth moments. Thus $\langle F,G\rangle\ge\lambda k/2$
with probability at least $p_0$. Also $\|G\|^2\le2k/p_0$ except
on a set of probability at most $p_0/2$. Hence the event
$$
        W:=\langle F,G\rangle/\|G\|\ \ge
                       \lambda\sqrt{p_0 k/8}
$$
has probability at least $p_0/2$, taking $W=0$ when $G=0$.
Under the product of the marginals, condition on $Y$. Now $W$
is a unit linear combination of the left functions or zero.
Consequently the product probability of
$W\ge e\lambda^{-1}(q/2)^\xi$ is at most $e^{-q}$.
Use $q=2(I_P+1)/p_0$. If (3) failed, data processing to the event
would give $I_P\ge p_0 q/2-\ln 2>I_P$. This proves (3).

## 3. Packing contacts at fixed resolution

Write $f=(R_X/P_X)^{1/b}$ and $g=(R_Y/P_Y)^{1/b}$.
Their $b$-norms are one, $R=Pfg$, $Tg=f^\rho$ and $T^*f=g^\rho$.
Let $q=b/\rho>2$. The field $U_R=f^\rho$ has $q$-norm one,
and $U_R^{q/2}=\sqrt{R_X/P_X}$. Define $V_R=g^\rho$ similarly.

For any $e_0>0$ the distance in $L^2(P_X)$ of $U_R$ to the left
subspace in (3) can be made at most $e_0$ by a positive choice
of $\lambda$ depending only on $\eta,\rho,e_0$. Indeed truncate
$g$ at $B\le t_j$ by setting it to zero outside this event.
The discarded $b$-norm is at most $u(t_j)^{1/b}$, so the output
error in $L^2$ is at most this by hypercontractivity.
The truncated input has $L^2$ norm at most
$\exp[(2-b)t_j/(2b)]$ by its $b$-norm. Its output off the left
singular subspace has norm at most $\lambda$ times this.
Use (2) to choose $j$ and then choose $\lambda$.
The bound for $V_R$ on the right is identical.

The map from the two fields back to the joint law is uniformly
continuous here. For any $t=t_i$ in (2),
$$
 \|\sqrt{R_X/P_X}-\sqrt{R'_X/P_X}\|_2
 \le 2\sqrt{u_*(t)}+\tfrac q2 e^{(q-2)t/(2q)}
                                       \|U_R-U_{R'}\|_2,     \tag{4}
$$
where $u_*(t_i)=\exp(-\alpha\rho^{-i}/2)$. Clip the fields to
$e^{t/q}$ and use the Lipschitz constant of the power on this
interval. Clipping changes each powered field by at most
$\sqrt{u_*(t)}$ in $L^2$. This proves (4). The analogous
two marginal distances $d_X',d_Y'$ in $L^2$ satisfy
$$
      \sqrt2\,d(R,R')\le(d_X')^{1/b}+(d_Y')^{1/b}.           \tag{5}
$$
For instance, in $\sqrt{R/P}=\sqrt f\sqrt g$ change the first
factor alone. Its squared change, multiplied by $g$, has expectation
at most $\|(\sqrt f-\sqrt{f'})^2\|_b$ by hypercontractivity.
This is at most $(d_X')^{2/b}$ by the power inequality
$|a^{1/b}-b_0^{1/b}|\le|a-b_0|^{1/b}$. Change the second factor
in the same way.

Choose $t$ so the first term in (4) is less than
$(\delta/\sqrt2)^b/2$ and $e_0>0$ so $3e_0$ times the coefficient
in (4) is less than the same quantity. Choose $\lambda$ as above
for this $e_0$. The projected pair of fields then has mutual
Euclidean separations at least $e_0$ by (4)–(5) on a
$\delta$-packing. All pairs lie in a ball of radius $\sqrt2$ in
dimension $2k$. Disjoint balls of radius $e_0/2$ give the bound
$(1+2\sqrt2/e_0)^{2k}$ with (3), proving the first assertion.


## 4. Small scales and isolation

At distance at most $s$ from $P$, use
$A=\ln(R_X/P_X)$ and $B=\ln(R_Y/P_Y)$ as functions under $P$.
By (4)–(5) of [Coalescence.md](Coalescence.md), these log ratios
and the joint log ratio are $O(s)$ in every fixed finite $L^p$,
and their exponentials have bounded norms at every such $p$ as
$s\downarrow0$. All constants below are uniform in the source.
Taylor expansion in $L^2$ gives
$$
 \mathbb E_P A,\mathbb E_P B=O(s^2),\qquad
 TB=\rho A+O_{L^2}(s^2),\qquad T^*A=\rho B+O_{L^2}(s^2),\qquad
 \sqrt{R/P}=1+(A+B)/(2b)+O_{L^2}(s^2).
$$
For example expand $\mathbb E_P[e^{B/b}|X]=e^{\rho A/b}$.
For each expansion the error is bounded using
$|e^v-1-v|\le |v|^2(1+e^v)$ and Hölder. Centering $A,B$ does
not change these estimates.

Let $W$ act on the direct sum of the two mean-zero spaces by
$W(A,B)=(TB,T^*A)$. It is self-adjoint with eigenvalues in
$[-\rho,\rho]$. The centered pair is within $O(s^{3/2})$ in
norm of its projection onto the eigenvalues in
$[\rho-\sqrt{s},\rho]$, by the residual bound for $W-\rho I$.
Thus a family in the $s$-ball with separations $s/2$ maps to
points of norm at most $C s$ in this subspace with separations
at least $c s$ for fixed positive constants when $s$ is small.
The dimension is bounded by (3) at $\lambda=\rho-\sqrt{s}$.
For fixed $D$ as $s$ tends to zero the right side tends to a
bound of order $(1+D)^2$, with constant depending only on
$\rho$. This proves the small-scale claim by volume comparison.
The threshold on $s$ for this last order estimate can depend on $D$.

For the isolation assertion, suppose that $I_P\to0$ along a
sequence of pairs with affinity at least $\eta$.
The nonconstant singular values tend to zero. Indeed for
$Q=P_X P_Y$, and unit $L^2$ functions $f,g$, we have
$\int|fg|^{2/b}\,d|P-Q|\le 2$ by hypercontractivity for both
$P$ and $Q$. Hence
$$
 \left|\mathbb E_{P-Q} fg\right|
   \le 2^{b/2}(2\operatorname{TV}(P,Q))^{1-b/2}\longrightarrow 0
$$
by Hölder and Pinsker. The projection argument in Section 3,
at arbitrarily small fixed $e_0$, now shows $U_R,V_R$ have
distance tending to zero from the constant functions.
Equation (4) by the same clipping proof then shows that
$\sqrt{R_X/P_X},\sqrt{R_Y/P_Y}$ approach constants in $L^2$
as well. More explicitly, clip a nonnegative constant approximation
at the same level, apply the Lipschitz estimate, then let $i\to\infty$.
The norms are one and the functions nonnegative, so these constants
approach one. By (5), $s=d(P,R)\to0$.

If each pair is distinct, the final Taylor expansion forces the
centered pair of log ratios to have norm at least $c s$ for all
sufficiently small $s>0$. This contradicts
$(W-\rho I)(A,B)=O_{L^2}(s^2)$ since now $\|W\|\to0$.
This proves the required uniform positive $\kappa$.

## 5. A near-optimal latent with bounded posterior lists

We give the details because a small exceptional probability
independent of $\tau$ would not suffice in the ratio problem.
Work first on one connected source with a finite stochastic optimizer,
distinct contacts $P_i$ and priors $\pi_i$. Put $M=\sum\pi_i I_{P_i}$,
$B=I(V;X|Y)+I(V;Y|X)$, so $M+B=\tau$.
Let $i,j$ be independent draws from the posterior given $Z$.
The [replica bound](weighted/README.md) gives
$$
                     \mathbb E[-\ln h(P_i,P_j)]\le\tau .      \tag{6}
$$
This uses only entropy chain rules and the divergence to the
normalized geometric mean of two components.

Take $0<\varepsilon\le1$, put $D=16/\varepsilon$ and
$\eta=e^{-D}$. Choose $s>0$ so small that $\sqrt2 s\le\eta/2$
and $(1-4s^2)^2\ge 2/(2+\varepsilon)$, with $4s^2<1$.
Take a maximal $s$-separated subset of the components and map
each label to a center within $s$. Denote the new label by $U$.
Cluster diameters are at most $2s$. By [the merging theorem](Merging.md)
at $t=1,\ t'=1+\varepsilon$ this cannot increase $M+t'B$.
Hence the new ordinary score is at most
$\tau+\varepsilon B\le(1+\varepsilon)\tau$.
Also the new two conditional informations involving $U$ are each
at most $\tau$ by data processing.

Let $r_k(z)=\Pr(U=k|Z=z)$ and let $k(i)$ be the center of $i$.
For $0<\theta\le1/2$,
$$
 (1-\theta)\Pr(r_U(Z)\le\theta)
 \le \Pr\{r_{k(i)}(Z)\le\theta,\ k(i)\ne k(j)\}.
$$
The contribution to the right from $I_{P_j}>D$ is at most $\tau/D$.
So is the contribution from $h(P_i,P_j)<\eta$ by (6).
Fix $z,j$ in the remaining case. The possible centers of $i$ have
affinity at least $\eta/2$ with $P_j$, because the square-root
vectors of $P_i$ and its center differ in norm by at most $\sqrt2 s$.
By Section 3 there are at most $N=N(D,\eta/2,s,1/2)$ such centers.
Their total posterior mass subject to the cutoff is at most $N\theta$.
Moreover, since $i,j$ are distinct, Section 4 shows
$I_{P_j}\ge\kappa=\kappa(\eta,1/2)$. The remaining contribution
is therefore at most $N\theta\tau/\kappa$. Choosing
$\theta\le\kappa/(8N/\varepsilon)$ gives
$$
                   \Pr(r_U(Z)\le\theta)\le\varepsilon\tau/2.
$$

For a single coordinate let $u_k(X)=\Pr(U=k|X)$. Then
$\mathbb E_Z D(r(Z)\Vert u(X))=I(U;Y|X)\le\tau$.
On terms with $r_k>e^a u_k$ use
$r_k\ln(r_k/u_k)+u_k-r_k\ge(a-1)r_k$, while on the others
the left side is nonnegative. With $a=1+2/\varepsilon$ we get
$$
  \Pr\{u_U(X)<\theta e^{-a}\}
  \le \Pr\{r_U(Z)\le\theta\}+\Pr\{r_U(Z)>e^a u_U(X)\}
  \le\varepsilon\tau .
$$
The same proof works for $Y$. The list of all labels with posterior
at least $\theta e^{-a}$ has length at most $e^a/\theta$. This
proves the claim, taking the same cutoff also for $Z$.
On a disconnected support include the component identity in the
label. Either observation identifies that component. Average the
miss probabilities and the scores using additivity across components.
Zero-error components just need their constant label.

A list for either coordinate can depend on that observation.
This theorem does not bound the entropy of the labels outside the
lists, and dropping that exceptional mass without further work could
change an entropy objective by an uncontrolled amount.

