# Removing small information components from an extremal law

There is a **uniform normalization** of the search for the worst
ratio. One can bound the stochastic optimum away from zero
and infinity at any fixed accuracy. In fact the mutual information
inside *each* active stochastic component can be put between two
strictly positive finite bounds. The bounds below are explicit,
independent of all alphabet sizes, and very large. The presence
of almost disconnected parts or very diffuse low-information
components need not be assumed away. We select a submixture of the
original optimal contacts.

These are paper proofs. Use nats, write $\tau,T$ for the stochastic
and deterministic minima and $Z=(X,Y)$. By
[the component reduction](Equality.lean) it suffices to consider a
connected support with positive $\tau$. Choose an optimum consisting
of distinct contacts $P_i$ of one kernel $w$ with weights $\pi_i$.
On this support they are all positive, satisfy the $L^{3/2}$
bilinear inequality and obey $P_i=w(P_{iX}P_{iY})^{2/3}$.
See [the contact calculation](weighted/Geometry.md). Put
$I_i=I_{P_i}(X;Y)$ and $M=\sum\pi_i I_i$.

**Theorem.** For every $0<\epsilon\le1$ there are effectively
specified $0<m<1<D<\infty$ with the following property.
If $T/\tau>1+\epsilon$, there is a nonempty set of the original
components with every $m\le I_i\le D$ whose normalized submixture
$p_*$ satisfies
$$
      m\le\tau(p_*)\le D,\qquad
      \frac{T(p_*)}{\tau(p_*)}\ge\frac{T(p)}{\tau(p)}-\epsilon .
                                                               \tag{1}
$$
The same selected components with their relative weights are a
stochastic optimum of $p_*$. In particular no extra labels are used.
One can prescribe an arbitrarily small loss by choosing a sufficiently
small $\epsilon$. A short diagnostic consequence is in Section 5.

## 1. An explicit isolation estimate

For distinct contacts $P,R$ and $h=\sum_z\sqrt{P_zR_z}$ one has
$$
                   I_P(X;Y)>2^{-120}h^3 .                     \tag{2}
$$
This quantitative version of [isolation](LocalSize.md) has a
useful logarithmic dependence after taking logs. Neither the
coefficient nor the power is claimed sharp.

Here is a proof. Work under $P$, put $Q=P_XP_Y$, $I=I_P(X;Y)$,
$A=(R_X/P_X)^{1/3}$, $B=(R_Y/P_Y)^{1/3}$, and $a=\mathbb E A$,
$b=\mathbb E B$. The marginal third moments are one and
$$
 R=P A^2 B^2,\qquad
 \mathbb E[B^2|X]=A,\qquad \mathbb E[A^2|Y]=B .
$$
Hence $\mathbb E A^2=b$, $\mathbb E B^2=a$ and
$D_0=\operatorname{Var} A+\operatorname{Var} B=a(1-a)+b(1-b)>0$.
For $1<r\le2$ and a function $f$ with $r$th absolute moment
at most one under both $P,Q$, Hölder gives
$$
            |\mathbb E_P f-\mathbb E_Q f|\le 2 I^{1-1/r}.
                                                               \tag{3}
$$
Indeed use the measure $P+Q$ and density $(P-Q)/(P+Q)$, bounded
in absolute value by one. Its squared integral is at most
$2\sum(\sqrt P-\sqrt Q)^2\le2I$ using the Hellinger bound.

For $AB$ take $r=2$ since the second moment is one under $P$
and $ab\le1$ under $Q$. This gives $h\le ab+2\sqrt I$.
For $AB^2$ take $r=6/5$, using
$\mathbb E[A^{6/5}|Y]\le B^{3/5}$ under $P$ and independence
under $Q$. The difference of the expectations is $b-a^2$.
Reversing sides gives $D_0\le4 I^{1/6}$. Finally the maximal
correlation $\rho_P$ is at most $2 I^{1/4}$ by (3) applied
at $r=4/3$ to the product of any two centered unit $L^2$
functions. The needed moment under $P$ follows from the
$L^{3/2}$ bilinear inequality.

If $\max(a,b)\le3/4$, then $a+b\le4D_0$ and
$h\le4D_0^2+2\sqrt I\le66 I^{1/3}$ for $I\le1$.
Otherwise $\min(a,b)>1/2$ since $a\ge b^2,b\ge a^2$.
For the conditional expectation operator $T_P$ from $Y$ to $X$,
$$
 A=1+2T_P(B-1)+T_P((B-1)^2).
$$
Center and take $L^2$ norms. Its last term before centering has
norm at most $\|B-1\|_3^2$ by $L^{3/2}\to L^3$ contractivity.
Also $\mathbb E|B-1|^3\le \mathbb E(B-1)^2(B+2)=3(1-b)$.
Combining with the other side by the Euclidean triangle inequality,
$$
 \sqrt{D_0}\le2\rho_P\sqrt{D_0}+[3(2-a-b)]^{2/3}
        \le 2\rho_P\sqrt{D_0}+(6D_0)^{2/3}.
$$
For $I\le2^{-120}$ this is impossible since $D_0\le2^{-18}$.
This proves (2).

## 2. Separating a collection of nearly independent components

Write $r_i(z)=\Pr(i|z)$ and use two independent draws $i,j$
from this posterior given $Z$. Put $s_i=\ln_+(1/I_i)$, meaning
$\max(0,-\ln I_i)$, with infinity at zero. For two or more
contacts, (2) ensures all these values are finite. We use
$$
 \mathbb E\big[\mathbf1_{i\ne j} (s_i-120\ln 2)_+\big]
       \le3\mathbb E[-\ln h(P_i,P_j)]\le3\tau .              \tag{4}
$$
This is (2) followed by the [replica inequality](LocalSize.md).
The last inequality includes the diagonal. In particular, for
$L_\ell=256\cdot 2^\ell$, $\ell=0,\ldots,N-1$, some $L=L_\ell$
has
$$
      Ld\le12\tau/N,\qquad
      d=\Pr(s_i>L,\ j\ne i).                                 \tag{5}
$$
Indeed $\sum_{\ell:L_\ell<s}L_\ell\le4(s-120\ln2)_+$ for $s\ge0$.

Denote by $H$ the higher-information group $s_i\le L$ and by $Q$
the remaining labels. Let $r(z)=\sum_{i\in H}r_i(z)$, put
$\lambda=\mathbb E r\le e^L\tau$ and let $p_H$ be the conditional
law of $Z$ in the group $H$. Use analogous notation for other
groups, omitting contributions of zero mass throughout. Each
normalized submixture is optimal for its own source, by the common
kernel certificate. By the chain rule for a group variable $G$,
$$
 \mathcal E(G,V)=
 I(G;Y|X)+I(G;X|Y)+\sum_g\Pr(g)\mathcal E_{p_g}(V|g).         \tag{6}
$$
Here $\mathcal E$ denotes the original score on a given latent.
In particular $\lambda\tau(p_H)\le\tau$.

We prove the estimate
$$
 \begin{split}
 T(p)\le{}&\tau+\lambda[T(p_H)-\tau(p_H)]
          +\tfrac32(a-1)(\tau+12d)+12(1+j(a))d\\
          &\quad+12d\big(1+\ln_+(\lambda/d)\big)
                       \qquad(a>1),                          \tag{7}
 \end{split}
$$
where $j(a)=a\ln\Gamma(1-1/a)-\gamma_{\rm Euler}$ and the last term
is zero if $d=0$. $\ln_+$ denotes the positive part. The price
of discarding $Q$ depends on the *posterior disagreement* $d$
inside or incident to that group. Its total probability can be
arbitrarily close to one.

**Step 1.** At cells with $r<1/2$, suppress all labels in $H$
and renormalize the others. Leave the posterior unchanged elsewhere.
Call the modified latent $V'$ and its group $G'$. Its score
is at most $\tau+12d$. Indeed at the original fitted parameters
$\pi_i,P_{iX},P_{iY}$ in [Interpolation, Section 1](Interpolation.md)
the Gibbs probabilities are exactly $r_i(z)$, so the increase at
these fixed parameters is three times the expected conditional
divergence from $r_i(z)$. Refitting can only help. The cost is thus
at most $3\mathbb E[\mathbf1_{r<1/2}(-\ln(1-r))]\le12d$, since
$\mathbb E r(1-r)\le d$.

**Step 2.** Replace the conditional latent on $G'=Q$ by a hard
code. Its posterior disagreement times the group's probability
is at most $4d$. To see this, on each cell the changed masses of
$Q$ are scaled by at most two and their total by at least one.
Writing the weighted disagreement as a sum of distinct products
divided by the group mass, the original terms after this division
are bounded in total by $\sum_{i\in Q}r_i(1-r_i)$, since
$1-r_i/(1-r)\le1-r_i$. The [shared race](Sparsity.md), equation
(3) with the sharper factor $d_{\rm post}$ as proved there or in
[the weighted estimate](weighted/README.md), gives an increase
at most
$$
          \tfrac32(a-1)(\tau+12d)+12j(a)d.
$$
This uses (6) to pay for the conditional $B$. Only the original
chord estimate is used, so all $a>1$ are allowed.


**Step 3.** The new source in $H$ is exactly $p_H$ conditioned
on $E=\{r\ge1/2\}$. Write $q=\mathbb E[r\mathbf1_{E^c}]\le2d$
and $\lambda'=\lambda-q$. We need its deterministic excess,
not just its deterministic score. Let $D_z$ be a fitted optimal
hard generator for $p_H$ as in [Interpolation](Interpolation.md)
and put $l_z=\ln(p_H(z)/(w_zD_z))$ on the support. Then
$$
  3\mathbb E_{p_H} l=T(p_H)-\tau(p_H),\qquad
  \mathbb E_{p_H} e^{-l}=\sum_z w_zD_z\le1.                  \tag{8}
$$
The second relation follows by bounding the maximum in $D$ by
the sum and testing $w$ on the fitted marginal powers. For any
law $s$ supported there, using the same trials in the hard primal
and soft dual gives
$T(s)-\tau(s)\le3\sum s_z\ln(s_z/(w_zD_z))$.
For $s=p_H(\cdot|E)$ this bounds the increase upon replacing
$V'$ on the new group by an optimal hard code, including the
mass factor $\lambda'$, by
$$
 \begin{aligned}
 3\lambda\mathbb E_{p_H}[\mathbf1_E l]+3\lambda'\ln(\lambda/\lambda')
   &\le\lambda[T(p_H)-\tau(p_H)]+3q(1+\ln(\lambda/q))\\
   &\le\lambda[T(p_H)-\tau(p_H)]+6d(1+\ln_+(\lambda/d)).
 \end{aligned}
$$
Apply Jensen to $e^{-l}$ on the discarded part and use
$\lambda'\ln(\lambda/\lambda')\le q$. The function
$x(1+\ln(\lambda/x))$ increases on $[0,\lambda]$.
If $\lambda'=0$ the increase is zero.

**Step 4.** The resulting full latent, with the group recorded,
has conditional entropy $H(G'|Z)$. This is at most
$$
    u(1+\ln(\Pr(E)/u))\le 2d(1+\ln_+(\lambda/d)),
    \qquad u=\mathbb E[(1-r)\mathbf1_E].
$$
Indeed $u\le2d$, $\Pr(E)\le2\lambda$ and binary entropy is
concave. Any latent with posterior entropy $H_0$ can be made
deterministic at extra cost at most $3H_0$ by
sampling from each cell posterior with a shared uniform seed, then choosing a good seed.
This follows also by taking the concave channel objective at
parameter three in [EntropyPath](EntropyPath.md). Adding the four
bounds proves (7).

## 3. Completing the normalization

Fix $a=1+\epsilon/24$. Choose $N$ large enough that
$$
 12(1+j(a))/N+12\left(13/N+(\ln N)/N\right)+
                      \tfrac32(a-1)(1+12/N)<\epsilon/2.
$$
For instance it suffices to increase $N\ge3$ until this strict
inequality holds. By (5), $x=d/\tau\le1/N$, $Lx\le12/N$, and
$\ln_+(\lambda/d)\le L+\ln(1/x)$ for $x>0$.
Hence (7) gives
$$
   T/\tau\le 1+\lambda[T(p_H)-\tau(p_H)]/\tau+\epsilon/2 .
$$
The hypothesis in (1) forces $\lambda>0$, $\tau(p_H)>0$ and
$T(p_H)/\tau(p_H)\ge T/\tau-\epsilon/2$ by (6). All contacts
there have information at least
$m=\exp(-256\cdot2^{N-1})$, so $\tau(p_H)\ge m$ as well.

For any source, using only the chord estimate as in Step 2,
$$
                 T\le(1+\tfrac32(a-1))\tau+3j(a).             \tag{9}
$$
Consequently $\tau(p_H)\le D_1=12 j(a)/\epsilon+1$.
Now split this submixture according to whether $I_i>D$. The
mass $v$ of that group is at most $D_1/D$. Use (9) there and
an optimal hard code in its complement $K$. Retain the stochastic
group flag, then make it deterministic as in Step 4. Equation
(6) gives
$$
 T(p_H)\le\tau(p_H)+(1-v)[T(p_K)-\tau(p_K)]
    +\tfrac32(a-1)\tau(p_H)+3v j(a)+3h_2(v).
$$
Choose $D>2D_1$ large enough that
$3(D_1/D) j(a)+3h_2(D_1/D)<m\epsilon/4$.
Then $\tau(p_K)\ge m$ and $T(p_K)/\tau(p_K)\ge T/\tau-\epsilon$.
For the upper bound in (1), use $\tau(p_K)\le\tau(p_H)/(1-v)\le2D_1<D$.
This proves the theorem.

## 4. Observable compression and quantization

The observations of a candidate extremizer can also be compressed
without losing the ratio. For any channel $V$ on $Z$ define its
gain
$$
      G_s(V)=I(X;Y)-\mathcal E(V)=
                 2I(V;X)+2I(V;Y)-3I(V;Z).
$$
The maximal gain is $I-\tau$. For a deterministic code $g$ the
gain becomes $H(g)-2H(g|X)-2H(g|Y)$ with maximum $I-T$.

Both **maximal** gains are monotone under separate local garblings
using independent randomness. It suffices to check garbling $X$ to
$U$ with a seed $E$ independent of $(X,Y)$. For a hard code
$g=g(U,Y)$, its average gain on $(X,Y)$ at fixed seed is at least
the gain on $(U,Y)$ plus $I(g;E)$. Indeed $H(g|X,E)\le H(g|U)$
and $I(g;E|Y)\ge I(g;E)$. For a stochastic code $V$ on $(U,Y)$,
use the induced channel on $(X,Y)$. Its gain increases by
$$
           3I(V;U|X,Y)-2I(V;U|X)\ \ge\ I(V;U|X,Y)
$$
by the Markov properties and $U\perp Y|X$.

Conversely, start with a finite optimal $V$ and use the observations
$$
      U=\Pr(V=\cdot|X),\qquad W=\Pr(V=\cdot|Y).
$$
They preserve each of $I(V;X),I(V;Y)$, and $I(V;U,W)$ cannot
exceed $I(V;Z)$. Thus the maximal soft gain is unchanged and
$V\perp Z|(U,W)$. Moreover
$$
   \tau(U,W)=\tau(X,Y)-b,\quad
   T(U,W)\ge T(X,Y)-b,\qquad b=I(X;Y)-I(U;W)\ge0.             \tag{10}
$$
In particular every ratio greater than one is preserved or
increased. If a finite source attains a global ratio greater
than one, $b=0$ and its rows, respectively columns, that have
the same latent posterior must have identical conditional laws.
In fact equality in mutual information data processing requires
both conditional independence relations. This conclusion holds
for *every* optimal finite latent.

Here is a finite grid version. For an optimal latent on at most $k$
labels let $U',W'$ quantize the two posterior vectors by cubes of
side $\eta/k$ in $[0,1]^k$, $0<\eta\le1/2$. Each alphabet has at
most $(1+\lceil k/\eta\rceil)^k$ letters. The conditional posterior
within each cube has total variation distance at most $\eta$ from
its conditional average. Consequently the loss in each of the two
one-coordinate informations is at most
$\delta=h_2(\eta)+\eta\ln k$ by coupling the labels and charging
the disagreement flag. With $b'=I(X;Y)-I(U';W')$ we obtain
$$
 \begin{aligned}
 \mathcal E_{U',W'}(V)&\le\tau-b'+4\delta,\\
 T(U',W')&\ge T-b',\\
 T(U',W')-c\tau(U',W')&\ge T-c\tau+(c-1)b'-4c\delta
                            \qquad(c\ge1).
 \end{aligned}                                               \tag{11}
$$
The first bound uses the induced joint law of $V,U',W'$.
For example if $T/\tau\ge c+\zeta$ with $\tau\ge m$ and
$4c\delta<\zeta m$, then the finite grid still violates the
bound at $c$. One can first use (1) to achieve a uniform $m$
at any prescribed loss. The induced witness on the grid still
uses at most $k$ labels, though a new optimizer may need more.
The dependence of this reduction on $k$ is important.

## 5. Consequences for small errors and fixed label counts

Suppose a sequence of connected sources has witnessed
$\tau\to0$ with at most $k$ distinct components at a stochastic
optimum. Suppose also the priors are bounded below, uniformly
over the sequence. Then $T/\tau\to1$ on the positive denominators.
Indeed every $I_i\to0$, so the maximum affinity between distinct
contacts tends to zero by (2). The replica inequality gives
$d_{\rm post}=o(\tau)$, and the shared race estimate from
Step 2 at each fixed $a>1$ then proves the limit by sending
$a$ to one. The same proof works with no cardinality bound if
$\max_i I_i\to0$. Cases with one contact have equality already.

If the positive denominators tend to zero but the ratios stay
above $1+\zeta$ and the label counts are at most $k$, (1) applied
with $0<\epsilon<\zeta$ eventually uses **strictly fewer**
than $k$ labels. Otherwise every component would have
$I_i\ge m$ and hence $\tau\ge m$. Thus taking a small denominator
cannot give a new extremal value at fixed count. The same
argument works for standard Borel observations with a finite
optimal latent and finite mutual information, as detailed in
[the compactness theorem](Compact.md).
