# How much can merging nearby optimal labels cost?

Here is a dimension-free stability result for the common-contact
description. It applies also to a continuum of weighted stochastic
problems. The estimates below are paper proofs. Numerical constants in
the uniform estimates are intentionally loose.

Use the notation of [the weighted envelope](weighted/Geometry.md),
so $\rho=t/(1+t)\in[1/2,1)$, $b=1+\rho$, and all contacts have
the same connected support. Let $P_i$ be any finite list of contacts
of the **same** normalized kernel, with any mixing weights $\pi_i$
and mean $m$. Write
$$
 d(P,R)^2=1-\sum_z\sqrt{P(z)R(z)},\qquad
 \delta=\max_{i,j}d(P_i,P_j),\qquad
 I_A=I(i;A)
$$
in this mixture, with $Z=(X,Y)$. Define
$$
 \mathcal G(Q)=D(Q\Vert P_i)-
        \frac1b\sum_{A=X,Y}D(Q_A\Vert P_{iA}).
$$
By the contact equation the expression is independent of $i$.
It is nonnegative by the supporting inequality, and zero at every
contact. By the divergence chain rule,
$$
       I_X+I_Y-b I_Z=b\mathcal G(m).                          \tag{1}
$$
Merging all the labels increases $M+tB$ by $(1+2t)\mathcal G(m)$.

**Theorem.** With independent indices $i,j$ of law $\pi$, if
$\delta\le1/3072$, then
$$
 0\le\mathcal G(m)\le 58\cdot768^4\,
       \mathbb E_{ij}d(P_i,P_j)^4\le 58\cdot768^4\delta^2 I_Z . \tag{2}
$$
The fourth power cannot be raised, even on two binary alphabets.
In particular any number of close labels can be combined for free
at a slightly increased weight. If $b'=1+t'/(1+t')$ satisfies
$b'-b\ge58\cdot768^4 b\delta^2$, then merging cannot increase
$M+t'B$. This last statement follows by writing the change as
$(1+t')(I_X+I_Y-b'I_Z)$. It applies independently within clusters
of a larger latent, with each change multiplied by its cluster mass.

There is also a stronger conclusion at a different scale. For any
even integer $r\ge 2$ with $\delta\le1/(2048r)$, the mixture itself
obeys
$$
       \mathbb E_m f(X)g(Y)\le
       \|f\|_{br/(r-1),m_X}\|g\|_{br/(r-1),m_Y}.             \tag{3}
$$
Thus the increase needed in the hypercontractive exponent is at most
$O(\delta)$, uniformly over alphabet and cluster sizes. When this
exponent is below two it also means that **no** split of $m$ can
improve its constant-latent score for the corresponding higher weight.
The distinction matters since (2) only compares with the specified
split. In a Hilbert space the squared distance from the mean minimizes
mean squared distance. Applying this to the vectors $\sqrt{P_i}$
and using $D(P\Vert R)\ge-2\ln\sum\sqrt{PR}\ge 2d(P,R)^2$ gives
$\mathbb E_{ij}d(P_i,P_j)^2\le I_Z$, as used in (2).

## 1. Uniform control of all log-likelihood moments

For two contacts $P,R$ abbreviate $d=d(P,R)$ and put
$$
 U=b^{-1}\ln(P_X/R_X),\qquad V=b^{-1}\ln(P_Y/R_Y).
$$
All norms here are under $P$ unless indicated otherwise. The contact
equations give
$$
 \ln(P/R)=U+V,\qquad
 \mathbb E[e^{-V}|X]=e^{-\rho U},\qquad
 \mathbb E[e^{-U}|Y]=e^{-\rho V}.
$$
In particular $\mathbb E[V_+|X]\ge \rho U_+$ and the reverse
inequality with sides exchanged also holds. Define
$m_p^p=(\mathbb E U_+^p+\mathbb E V_+^p)/2$.
The two conditional estimates and hypercontractivity imply
$$
 \rho m_2^2\le\mathbb E U_+V_+\le m_b^2.
$$
Interpolating between $L^1$ and $L^2$ yields
$$
 m_2\le \rho^{-b/(2(2-b))}m_1\le\sqrt8\,m_1 .
$$
The exponent times $\ln(1/\rho)$ is largest at $1/2$ on our
interval. For example, $(1+\rho)\ln(1/\rho)/(1-\rho)$ is
$2s/\tanh s$ at $s=\ln(1/\rho)/2$, increasing in $s$.

For $u\ge0$, $u\le(2+u)(1-e^{-u/2})$.
Also $|1-e^{-U/2}|\le |1-\sqrt{R_X/P_X}|$, whose $L^2$ norm
is at most $\sqrt2\,d$ by marginalization. Cauchy–Schwarz gives
$m_1\le \sqrt2 d(2+m_2)$. Hence $m_2\le16d$ if $d\le 1/8$.

For $p\ge 2$ set $N_p=\max(\|U_+\|_p,\|V_+\|_p)$, also using
this definition down to $p=1$. The conditional expectation
operator contracts $L^b$ into $L^{b/\rho}$ by hypercontractivity
and duality. Applied to powers at least one, with conditional
Jensen, this gives
$$
                  \rho N_p\le N_{\max(b,\rho p)} .
$$
For $\rho p<b$ use monotonicity of norms at the output. Iteration
until the exponent is at most two gives $N_p\le pN_2$, since
$2\rho\ge1$. For the negative part, on $U<0$ we have $P_X<R_X$,
so the positive-part estimate under $R$ suffices. Using
$N_2\le\sqrt2 m_2$ proves
$$
 \|U\|_p,\|V\|_p\le32pd,\qquad
 \|\ln(P_A/R_A)\|_{p,P_A}\le64pd\quad(A=X,Y,Z) .             \tag{4}
$$
Here and below a zero distance is trivial.

For $d\le1/(768p)$ one also has
$$
             \|R_A/P_A-1\|_{p,P_A}\le192pd.                 \tag{5}
$$
Indeed for the log ratio $L$ the power series and $k!\ge(k/e)^k$
give $\mathbb E e^{2p|L|}\le2$, using the $p=2$ moment for
the linear term as follows. For $k\ge2$ the terms are bounded by
$(128epd)^k$, and the first by $256pd\le128epd$.
Use $|e^{-L}-1|\le |L|e^{|L|}$ and Hölder with (4) at $2p$.
The argument controls likelihood tails even when the smallest cell
of $P$ is arbitrarily small.

## 2. The fourth power for arbitrary mixtures

Fix one contact $P=P_i$ as origin. For a mean-zero function $z$ on
its support write $z_A=\mathbb E_P[z|A]$, and abbreviate
$$
 \mathcal H(z)=\mathbb E_P z^2-\frac1b\sum_{A=X,Y}\mathbb E_P z_A^2,
 \qquad
 \mathcal C(z)=\mathbb E_P z^3-\frac1b\sum_{A=X,Y}\mathbb E_P z_A^3.
$$
The form $\mathcal H$ is positive semidefinite by the second
variation at $P$ of $\mathcal G$. Whenever $z\ge-1$,
$$
 \left|\mathcal G(P(1+z))-\tfrac12\mathcal H(z)
                  +\tfrac16\mathcal C(z)\right|\le\|z\|_4^4. \tag{6}
$$
Indeed the fourth-order remainder after $u^2/2-u^3/6$ in
$(1+u)\ln(1+u)-u$ lies between $0$ and $u^4/3$ on $[-1,\infty)$,
by integrating the second derivative $1/(1+u)$, with continuity
at $-1$. Apply conditional Jensen to the two marginals.

For $z_j=P_j/P-1$ put $a_j=768d(P,P_j)$. We have
$\|z_j\|_4\le a_j$ and the same bound on all three log ratios.
By (6) at this second contact,
$|3\mathcal H(z_j)-\mathcal C(z_j)|\le6a_j^4$.
Now multiply the log contact identity
$\ln(1+z_j)=b^{-1}\sum_{A=X,Y}\ln(1+(z_j)_A)$
by $z_j$ and take expectation. Since
$$
 |\ln(1+u)-u+u^2/2|\le u^2|\ln(1+u)|\quad (u>-1),
$$
by integration, Hölder gives
$|2\mathcal H(z_j)-\mathcal C(z_j)|\le6a_j^4$. Therefore
$\mathcal H(z_j)\le12a_j^4$.

For $z=m/P-1$ and $a^4=\sum_j\pi_j a_j^4$ we get
$\mathcal H(z)\le12a^4$ by convexity and $\|z\|_4\le a\le1$.
To control the cubic, reflect the mixture in $P$, clip and renormalize:
$$
 1+z'=\frac{(1-z)_+}{1+h},\qquad h=\mathbb E_P(z-1)_+ .
$$
The correction satisfies $\|(z-1)_+\|_2\le a^2$ and $h\le a^2$,
so $\|z+z'\|_2\le3a^2$, $\|z'\|_4\le2a$.
The triangle inequality for $\sqrt{\mathcal H}$ yields
$\mathcal H(z')\le49a^4$. Factoring a sum of cubes and using
Cauchy–Schwarz also for the conditional expectations gives
$|\mathcal C(z)+\mathcal C(z')|\le 3\cdot3(1+2+4)a^4=63a^4$.
By nonnegativity of $\mathcal G(P(1+z'))$, adding the two versions
of (6) gives
$$
  \mathcal G(m)\le\left(\frac{12+49}2+\frac{63}6+1+16\right)a^4
                    =58a^4.
$$
Average over the choice of origin. This proves (2).


## 3. A bound for every possible resplit

For $A=X$ or $Y$ consider the adjoint averaging operator
$Kh=\sum_i\pi_i h_i P_{iA}/m_A$. By (5) and Jensen applied
to the perspective $q|p/q-1|^k$,
$$
 \|P_{iA}/m_A-1\|_{k,m_A}\le192 k\delta \qquad(2\le k\le r).
$$
If $h$ has prior mean $u$ and standard deviation $v$, then
$Kh=u+G$ with $\mathbb E G=0$ and $\|G\|_k\le192k\delta v$.
Since $r$ is even and $\binom rk\le(er/k)^k$,
$$
 \mathbb E|Kh|^r
 \le |u|^r+\sum_{k=2}^r(192er\delta)^k |u|^{r-k}v^k
 \le |u|^r+\max(|u|^{r-2}v^2,v^r)
 \le (u^2+v^2)^{r/2}.
$$
Here $192er\delta\le1/2$. By duality
$\|(\mathbb E_{P_i}F(A))_i\|_{2,\pi}\le\|F\|_{r/(r-1),m_A}$.
Taking $F=|f|^b$ and using monotonicity of norms gives
$$
 \left(\sum_i\pi_i\|f\|_{b,P_{iX}}^2\right)^{1/2}
          \le \|f\|_{br/(r-1),m_X}.
$$
Apply this on both sides to the average of the contact
hypercontractive inequalities, using Cauchy–Schwarz on the label.
This proves (3).

## 4. Sharpness of the order in (2)

For $b=3/2$ take the two matrices
$$
 P_\pm=\frac1{2(\cosh u+y)}
  \begin{pmatrix}e^{\pm u}&y\\y&e^{\mp u}\end{pmatrix},
        \qquad y=(1+2\cosh(u/2))^{-1},\qquad u>0 .
$$
They form a common contact pair by
[Olson's binary formula in the coordinates used here](binary/README.md),
with $k=e^u$ and off-diagonals $ky$ after scaling. For equal weights
let $a=\cosh u/(\cosh u+y)$, $v=\tanh u$ and
$J(v)=[(1+v)\ln(1+v)+(1-v)\ln(1-v)]/2$. Then
$$
 d^2=\frac{\cosh u-1}{\cosh u+y},\qquad
 I_Z=aJ(v),\qquad I_X=I_Y=J(av).
$$
Since $a=3/4+7u^2/64+O(u^4)$, (1) gives
$$
  b\mathcal G(m)=2J(av)-\tfrac32 aJ(v)
               =21u^4/512+O(u^6),\qquad
  \lim_{u\to0}\frac{\mathcal G(m)}{d^4}=\frac7{36}.
$$
The merger costs $3\mathcal G(m)$ for the original error.
Also the correlation of the two signs under $m$ is $2a-1$,
so any exponent in (3) must be at least
$1+2a-1=b+(7/12)d^2+O(d^4)$.
The stronger quadratic conclusion for (3) fails in general, as proved
in [Amplification](Amplification.md).

## 5. One way to exploit merging in a shared race

Suppose a finite contact latent has row-stochastic transition
$K_{ij}=\mathbb E_{P_i}\Pr(V=j|Z)$. Thus $\pi_i K_{ij}$ is the
posterior pair law. For $r>0$ let $a_i=\sum_{j:d_{ij}\le r}K_{ij}$
and $q=\sum_i\pi_i a_i$, with $d_{ij}=d(P_i,P_j)$.
Use one independent shared exponential race to sample a proposal
$J_i$ of law $K_{i\cdot}$ for every label $i$. Assign label $i$
to center $J_i$ if $d_{iJ_i}\le2r$ and to itself otherwise. Every
cluster has diameter at most $4r$.

For $d_{ij}\le r$ the rows of $K$ differ in total variation by at
most $\operatorname{TV}(P_i,P_j)\le\sqrt2 r$ by data processing.
For the shared race on two probability vectors $u,v$, the chance
that both outputs equal $k$ is at least
$\min(u_k,v_k)/\sum_l\max(u_l,v_l)$. Indeed when both entries
are positive the probability is $1/\sum_l\max(u_l/u_k,v_l/v_k)$
by integrating over the clock at $k$. Restrict to $k$ within $r$
of $i$ to see that $i,j$ end up together with probability at least
$(a_i-\sqrt2 r)/(1+\sqrt2 r)$. Consequently some choice of the
centers leaves merged posterior disagreement at most
$$
              1-\frac{\sum_i\pi_i a_i^2-\sqrt2 r q}{1+\sqrt2 r}
           \ \le\ 1-\frac{q^2-\sqrt2 r q}{1+\sqrt2 r}.        \tag{7}
$$
One can also use the minimum with the original disagreement,
which cannot increase on any merger.

For example let $a\ge3$ and $t'=(3a-1)/2$. At an initial weight
$t<t'$ choose $r$ so (2) guarantees free merging at $t'$ for
diameter $4r$. Use (7) followed by [the shared race](weighted/README.md)
on the merged latent. It bounds $T$ by the original $M+t'B$
plus $3j(a)$ times the smaller disagreement bound. Only the second
race is on cells of the source. The first clusters latent labels.
The constants in (2) make this particular quantitative application
weak at moderate distances. It explains why even an unbounded number
of nearly coincident contacts need not force large rounding losses.

