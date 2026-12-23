# Variation of the posterior transition probabilities

This note gives a sharp finite-alphabet inequality for a common
exponential race, and linear bounds on the cost of partitioning
the latent alphabet by racing its **posterior transition rows**.
Use nats throughout. The results are paper proofs.

## 1. A rank inequality with sharp constant

For probabilities $p,q$ on $n$ letters define
$$
 G(p,q)=\operatorname{TV}(p\otimes q,q\otimes p)
       =\frac12\sum_{ij}|p_iq_j-p_jq_i| .
$$
This is twice the excess over $1/2$ of the area under the optimal
ROC curve (ties count half). Equivalently, for $p\ll q$ it is half
the mean absolute difference between independent copies of the
likelihood ratio under $q$. Marginalization and the triangle
inequality give $\operatorname{TV}\le G\le2\operatorname{TV}$.

Use the same independent unit exponentials $(E_i)$ in two samples,
choosing the minimum of $E_i/p_i$ and respectively $E_i/q_i$,
with infinite times for absent letters. If $d(p,q)$ denotes their
disagreement probability then
$$
 \boxed{\displaystyle
 d(p,q)\le G(p,q)\le
 \sqrt{b_n D(p\Vert q)},\qquad b_n=\frac23(1-1/n^2).}          \tag{1}
$$
For every $n\ge2$ the constant $b_n$ is best possible even with
$d$ in place of $G$.

Indeed set $M_i=\sum_j(p_iq_j-p_jq_i)_+$. For $p_i>0$ the
probability of agreement at $i$ is $p_i q_i/(q_i+M_i)$ by integration
over $E_i$ (also valid for $q_i=0$). Here the denominator
$\sum_j\max(p_iq_j,p_jq_i)$ is at least $p_i$. Hence
$$
 d=\sum_{i:p_i>0}\frac{p_i M_i}{q_i+M_i}
    \le\sum_i M_i=G.
$$
As $p,q$ approach the same fixed positive vector, $d/G\to1$
wherever defined.

It suffices to prove the second inequality for $q$ positive, since
otherwise one may discard null letters or the divergence is infinite.
For $n=1$ it is trivial and for $n=2$ it is Pinsker's inequality.
For $n\ge3$ order the letters by nondecreasing likelihood ratio. Put
$$
 a_i=\sum_{j<i}q_j-\sum_{j>i}q_j .
$$
These are the midpoints of successive intervals of lengths $2q_i$
in $[-1,1]$. Thus $\sum q_i a_i=0$ and $G=\sum p_i a_i$.
Integration over the intervals gives, for real $t$,
$$
 \begin{aligned}
 \frac{\sinh t}{t}-\sum_i q_i e^{t a_i}
 &=\sum_i q_i e^{t a_i}\left(\frac{\sinh(tq_i)}{tq_i}-1\right)\\
 &\ge\frac{t^2}{6n^2}\left(\sum_i q_i e^{t a_i/3}\right)^3
 \ge\frac{t^2}{6n^2}.
 \end{aligned}
$$
Use the power series, Hölder and Jensen, with continuous values at
zero. Write $v=1-1/n^2\ge8/9$. Coefficient comparison gives
$\sinh(t)/t-t^2/(6n^2)\le\exp(vt^2/6)$.
Indeed $v^k(2k+1)!/(6^k k!)\ge1$ at $k=2$ and the multiplier is
$v(2k+3)/3$ thereafter. By Gibbs' inequality,
$D(p\Vert q)\ge tG-vt^2/6$. Optimization proves (1).
For sharpness take uniform $q$ and $p_i\propto q_i\exp(t a_i)$
with $t\downarrow0$. The variance of $a$ is $v/3$, whence
$G\sim tv/3$ and $D\sim t^2v/6$.

## 2. A linear estimate for a posterior chain

Use the [replication notation](Bottleneck.md) for any pair $Z,V$.
Let $r=P(V|Z)$, $\pi_i=\mathbb E r_i>0$,
$\mu_{ij}=\mathbb E r_i r_j=\pi_i K_i(j)$, and
$$
 \alpha=I(V';Z|V)=\mathbb E\sum_i r_i D(r\Vert K_i)
             =I(V;Z)-I(V;V')
$$
for a second draw $V'$ conditionally independent given $Z$. For the
original latent score $S$ with $Z=(X,Y)$, Olson's replica identity
gives $\alpha\le S$. Make a partition $g$ of the labels by racing
the rows $K_i$ against a common set of clocks and identifying
letters with the same winner. In the notation of [Groups](Groups.md)
the expected group disagreement is $\mathbb E_\mu d(K_i,K_j)$.

**Theorem.** For every finite channel,
$$
 \begin{aligned}
 \mathbb E_\mu\operatorname{TV}(K_i,K_j)&\le2\alpha,\\
 \mathbb E_g d_{g(V)}
 \le \mathbb E_\mu G(K_i,K_j)&\le (2+\sqrt{2b_n})\alpha .
 \end{aligned}                                                \tag{2}
$$
In the first expression and below, $\mathbb E_\mu$ sums over the
ordered pair $i,j$. The quantity on the second line also compares
two distributions of a four-state stationary Markov path. Indeed
$\mathbb E_\mu G$ is the total variation distance between the law
of $(k,i,j,l)$ along that path and the same law with the middle
two entries exchanged, by reversibility.

The key cancellation uses the symmetric third moment
$R_{ijk}=\mathbb E r_i r_j r_k$. With $\Delta^i=r-K_i$,
$$
 R_{ijk}-\mu_{ij}K_i(k)=\mathbb E r_i\Delta^i_j\Delta^i_k.       \tag{3}
$$
Subtract the equation with $i$ and $j$ exchanged, sum absolute
values, divide by two, and apply Pinsker. This gives the first
line of (2) via the intermediate bound
$\mathbb E\sum_i r_i\|\Delta^i\|_1^2$.

For the second use $\sigma_{ij,kl}=\operatorname{sgn}
[K_i(k)K_j(l)-K_i(l)K_j(k)]$. It is antisymmetric in $ij$ and in
$kl$. Expanding the alternating product and using these symmetries,
$$
 \begin{aligned}
 \mathbb E_\mu G
 &=\sum_{ijkl}\mu_{ij}K_i(k)[K_i(l)+K_j(l)]\sigma_{ij,kl}\\
 &=-\mathbb E\sum_{ijkl}r_i\Delta^i_j\Delta^i_k
                                [K_i(l)+K_j(l)]\sigma_{ij,kl}.
 \end{aligned}
$$
Indeed the $R$ contribution in (3) vanishes by exchange of $i,j$.
For fixed $i,j$ the sum of $\Delta^i_k K_i(l)\sigma_{ij,kl}$
over $k,l$ is bounded in modulus by $G(r,K_i)$ by antisymmetry.
For the $K_j(l)$ term use $\|\Delta^i\|_1$. Now apply (1) and Pinsker
to $\|\Delta^i\|_1 G(r,K_i)+\|\Delta^i\|_1^2$, proving (2).


## 3. A sharp small-loss theorem

If $\delta=\max_i\operatorname{TV}(K_i,\pi)\to0$, then
$$
 \mathbb E_\mu G(K_i,K_j)\le (2 b_n+O(\sqrt\delta))\alpha.       \tag{4}
$$
The implicit constant is dimension-free. For every fixed $n\ge2$
the coefficient $2b_n$ is optimal, also for the race. More precisely,
for fixed positive $\pi$ the optimal limiting coefficient is
$$
            2\sup_{p\ne\pi}G(p,\pi)^2/D(p\Vert\pi).            \tag{5}
$$

**Proof.** Write $T_0=\mathbb E\|r-\pi\|_1^2$ and
$w_i=K_i-\pi$. Covariance expansion gives
$\sum_i\pi_i\|w_i\|_1\le T_0$, so
$\sum_i\pi_i\|w_i\|_1^2\le2\delta T_0$.
Minkowski and Pinsker yield
$\sqrt{T_0}\le\sqrt{2\alpha}+\sqrt{2\delta T_0}$.
Also $G(r,\pi)\le G(r,K_i)+\|w_i\|_1$, hence
$$
 \sqrt{\mathbb E G(r,\pi)^2}
 \le \sqrt{b_n\alpha}+\sqrt{2\delta T_0}.
$$
Set $N_\pi(x)=\frac12\|x\otimes\pi-\pi\otimes x\|_1$ and
$F_{ij}=N_\pi(K_i-K_j)\le4\delta$. Expanding around $\pi$,
$$
 \begin{aligned}
 \mathbb E_\mu G(K_i,K_j)
 &\le\mathbb E_\mu F_{ij}+\mathbb E_\mu\|w_i\|_1\|w_j\|_1\\
 &\le \mathbb E_{\pi\otimes\pi} F_{ij}+6\delta T_0
 \le 2\mathbb E G(r,\pi)^2+6\delta T_0 .
 \end{aligned}
$$
The change of measure uses $\|\mu-\pi\otimes\pi\|_1\le T_0$.
For the final inequality use
$K_i-K_j=\mathbb E[(r_i/\pi_i-r_j/\pi_j)(r-\pi)]$ and
$N_\pi(r-\pi)=G(r,\pi)$. This proves (4).
For fixed positive $\pi$, $I(V;V')=\sum_i\pi_i D(K_i\Vert\pi)
\le 2\delta T_0/\min_i\pi_i$ by the chi-square bound, so that
$\mathbb E D(r\Vert\pi)=\alpha+o(\alpha)$. The same proof gives
the upper bound in (5).

For sharpness in (5), let $r=p$ with probability $\epsilon$, and
$r=(\pi-\epsilon p)/(1-\epsilon)$ otherwise. For small $\epsilon$
these are valid posterior vectors. Then
$\alpha=\epsilon D(p\Vert\pi)+O_\pi(\epsilon^2)$ and
$$
 K_i=\pi+\frac{\epsilon}{1-\epsilon}(p_i/\pi_i-1)(p-\pi).
$$
The triangle bound for $N_\pi$ is now exact to first order and
$\mathbb E_\mu G=2\epsilon G(p,\pi)^2+O_\pi(\epsilon^2)$.
The race has the same expansion. For uniform $\pi$, (1) proves
sharpness of $2b_n$. Another extremizing family uses a fair sign
and $r_i=\pi_i(1\pm t a_i)$ with the uniform midpoints above.
Then $K_i(j)=\pi_j(1+t^2a_i a_j)$ and $\alpha\sim t^2v/6$.

**Extension.** If $\min_i\pi_i$ is bounded below by a positive
constant and $\alpha\to0$, then
$\mathbb E_\mu G\le(2b_n+o(1))\alpha$ even without assuming small
$\delta$. To prove this, take a subsequence on which $n$ is fixed,
$\pi,K$ converge and the laws of $r$ converge weakly on the simplex.
By Pinsker, in the limit $r=K_i$ whenever $r_i>0$, almost surely.
Distinct limiting rows have disjoint supports, giving blocks $A$
on which the rows equal the conditional prior $\pi(\cdot|A)$
in the limit.

Write $A_i$ for the block of $i$ and put
$\eta=\max_i K_i(A_i^c)\to0$. Then
$d_A=\mathbb E\sum_i r_i r(A_i^c)=o(\alpha)$.
Indeed the probability under $(Z,V)$ of $r(A_V^c)\ge1/2$
is at most $\alpha/(\frac12\log(1/\eta)-\log2)$ for small positive
$\eta$ by binary data processing. Pointwise the disagreement is
at most twice the total mass of such letters, since at most one
block has mass greater than $1/2$. The case $\eta=0$ is immediate.

Within a block use the joint law conditioned on $V\in A$, with
posterior $r^A=r(\cdot|A)$ and rows $K_i^A=\mathbb E[r^A|V=i]$
for $i\in A$. Embedding back on the full alphabet,
$\operatorname{TV}(K_i^A,K_i)=K_i(A^c)$ by coordinatewise
domination on $A$. Replacing both rows and the pair law in
$\mathbb E_\mu G$ by these block versions thus costs $O(d_A)$
by the triangle inequality. The weighted sum of the new losses
$\alpha_A$ is at most $\alpha+O(d_A)$. Indeed the conditional
mean $K_i^A$ minimizes the mean divergence from $r^A$, so we may
bound it using $K_i(\cdot|A)$ instead. The KL chain rule already
pays $r(A) D(r^A\Vert K_i(\cdot|A))$ in $D(r\Vert K_i)$. Removing
the factor $r(A)$ costs $O(r(A^c))$ since all within-block
transition probabilities stay bounded below. Apply (4) in each
block, using $b_{|A|}\le b_n$. The subsequence argument proves
the extension.

## 4. Where this strategy loses information

There is a genuine singular boundary. Let $Z$ be a fair bit and
let $V$ reveal $Z$ with probability $1-\epsilon$, outputting an
erasure $e$ otherwise, independently. Then $K_e=\pi$ and
$K_i=(1-\epsilon)\delta_i+\epsilon\delta_e$ for each bit $i$.
Consequently
$$
 \alpha=\epsilon(1-\epsilon)\ln2,\quad
 G(K_i,K_e)=\tfrac12(1-\epsilon^2),\quad
 \mathbb E_\mu G/\alpha\longrightarrow 1/\ln2>4/3 .
$$
The race has the same limiting ratio. A candidate for the best
global coefficient in (2) is $1/\ln2$. This is a conjecture only.

Even a sharp disagreement estimate does not suffice to replace the
original channel by the winning groups. With probability tending to
one the clock partition in this example sends the bits to themselves
and sends the erasure to one of the bits. For either such map,
$I(V;Z|g(V))=H(Z|g(V))-\epsilon\ln2\sim
(\epsilon/2)\ln(1/\epsilon)$, far larger than $\alpha$.
For the original latent problem a merger changes its score exactly by
$$
 \mathcal E(g(V))-\mathcal E(V)=I(V;Z|g(V))-2[B(V)-B(g(V))].
$$
Thus one must also use the conditional information terms, or work
with the full conditional subproblems in [the gluing inequality](Groups.md).
The erasure channel illustrates a limitation of an argument about
arbitrary channels. It does not exhibit an optimal latent separating
the two original objectives.

