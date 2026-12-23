# A compact hierarchy of exact extremal problems

Fix a positive integer $k$. The alphabets of $X,Y$ in the following
auxiliary problem are standard Borel spaces and $I(X;Y)$ is finite.
Write $\tau,T$ for the infima of the original stochastic and hard
scores over **finite output** channels and finite measurable hard
codes. Define
$$
 B_k=\sup T/\tau
$$
over the positive denominators for which $\tau$ is attained by
some latent with at most $k$ labels. The constraint concerns
*attainment of the unconstrained stochastic optimum*. It differs
from optimizing the score with a label budget in the denominator.

**Theorem.**

* $B_1=1$, $B_k$ increases weakly, and $\sup_k B_k=C^*$ for
  the exact finite-alphabet challenge.
* Every $B_k$ is a **maximum**, with both observations taking
  values in $\Delta_k$, the probability simplex on $k$ labels.
  One can take them to be calibrated posterior vectors for an
  optimal stochastic latent. If $B_k>B_{k-1}$, a maximizing sequence
  compressed this way has subsequences converging to maximizers.
  No limit with fewer labels suffices.
* For each $k$, $B_k$ admits computable upper bounds converging to
  it. For each rational $c>1$, a compact variational problem
  $F_k(c)$ below is the limit of explicitly finite problems.
  It is strictly positive exactly when $B_k>c$.
  No uniform rate in $k$ for convergence to $C^*$ is asserted.

The proofs are mathematical. No change to the definitions in
the Lean challenge is needed to use this auxiliary hierarchy.

## 1. Passing between finite and general observations

On standard Borel inputs write $I=I(X;Y)$ and
$$
 G_s(V)=2 I(V;X)+2 I(V;Y)-3 I(V;X,Y),\quad
 G_d(g)=2 I(g;X)+2 I(g;Y)-3H(g).
$$
Their suprema $S,D$ satisfy $\tau=I-S$, $T=I-D$ by the chain
rule. Conditioning is by regular conditional probabilities.
The [garbling and compression arguments](Core.md) work without
change, by realization of a local channel with an independent
uniform seed, or just by the deterministic case for compression.
The seeds need not be finite in the proof by conditioning.

Take increasing finite partitions of $X,Y$ generating their
sigma fields. The mutual information on the partitions tends to
$I$ by the partition characterization of relative entropy.
For the induced joint law with any fixed finite channel $V$
its three informations converge as well, by bounded convergence
of the conditional entropies and martingale convergence of the
posteriors. Thus the maximal soft gains converge to $S$ by
monotonicity and approximation of any trial. For a hard code
$g$ the induced label may be random given the partitions, but
its posterior entropy tends to zero. Approximate it by a
most likely label given the partitions. Its error probability
tends to zero and the change of each conditional label entropy
is bounded by binary entropy of this probability plus the
probability times log label count, by coupling. Hence the
maximal hard gains converge to $D$. This proves the same
convergence for $\tau,T$. In particular $T\le C^*\tau$ even
at zero error, and the race estimate with the factor
$d_{\rm post}$ holds for any given finite latent by taking
limits, since the squared posterior masses converge as well.
Conversely every finite source has an optimal finite latent by
[Lorell's reduction](Challenge.lean), proving $\sup_k B_k=C^*$.
A constant latent optimal on a nonproduct source gives $B_1=1$.
For example take the binary symmetric law with uniform marginals
and correlation $1/4$. The two-point hypercontractive inequality
at exponents $3/2,3$ holds already at correlation $1/2$.
For a direct check on nonnegative $u,v$ of sum two, put
$u=1+t,v=1-t$. The cube of the output $L^3$ norm at correlation
$1/2$ is $1+3t^2/4$. The cube of the input $L^{3/2}$ norm is
$(1+3t^2+(1-t^2)^{3/2})/2\ge1+3t^2/4$.
The contact criterion then gives the claimed optimality.

## 2. Optimal finite latents on general observations

Here we extend the normalization needed from [Core](Core.md).
Suppose $p$ is the law of the observation pair and $V$ an optimal
finite latent, discarding null labels. Take the two marginal laws
of $p$ as references $\mu,\nu$. For dictionaries of prior
weights $\pi_i$ and probability **densities** $f_i,g_i$ relative
to the references put
$$
 R=\sum_i\pi_i f_i^{2/3}g_i^{2/3},\qquad
 D_0=\max_i\pi_i f_i^{2/3}g_i^{2/3}.
$$
One has $S=\sup 3\int\ln R\,dp$ and
$D=\sup 3\int\ln D_0\,dp$. This is the finite-output log-sum
formula in [Interpolation](Interpolation.md), using ordinary
relative entropies to fit the densities for any chosen channel.
More explicitly, the average at a fixed channel of the log-sum
variational expression, multiplied by three, is its gain minus
three times the prior divergence and twice each average marginal
divergence from the fitted laws to the proposed ones. Positive
parts of the integrals are well defined by Jensen and the
bounded true conditional densities $dP_{iX}/d\mu,dP_{iY}/d\nu$.
This also proves the hard formula by pointwise selection among
finitely many terms. The same formulas work on a subsource $s$
with the original references and bounded marginal densities,
adding $2D_{\rm KL}(s_X\Vert\mu)+2D_{\rm KL}(s_Y\Vert\nu)$
to each supremal gain on the log-integral side.

At the fitted optimal $R$, the posterior is
$\pi_i f_i^{2/3}g_i^{2/3}/R$ almost surely. Put $dw=dp/R$.
Adding a new term with weight $t$, scaling old weights by
$1-t$, and taking right derivatives gives
$$
       \int f^{2/3}g^{2/3}\,dw\le1                             \tag{1}
$$
for every pair of probability densities. Indeed the log
difference quotient is bounded below by $\ln(1-t)/t$ and
Fatou's lemma suffices. In particular $w$ is a finite measure.
The conditional laws are
$dP_i=f_i^{2/3}g_i^{2/3}\,dw$ and (1) implies the
$L^{3/2}$ bilinear inequality for each $P_i$ by testing
$f\propto f_i F^{3/2}, g\propto g_i G^{3/2}$.

The events $f_i(X)>0$ and $g_i(Y)>0$ agree almost surely.
Indeed if $f_i>0=g_i$ on a set of positive $w$ mass, replacing
$g_i$ by $(1-t)g_i+t$ in (1) gains a positive constant times
$t^{2/3}$ there and loses at most $1-(1-t)^{2/3}$ elsewhere.
Interchange the sides for the converse. The finite vector of
these indicators is common to both observations and determined
by $V$. Conditional on any positive value of this vector, all
the used component laws are equivalent to each other. Selecting
such a part is selecting a submixture. Gains in the error
comparison combine by conditioning, since the part index is
known to both observations. In detail, one can concatenate
the hard codes using this index, and (6) in Core gives the
stochastic equality on the given optimizer.

Every nonempty submixture with the relative priors is optimal
for its own marginal source. This follows either by replacing
its conditional latent in (6) or by (1). For clarity on using
the trial bound (8) of Core, write $p_H=R_H w$ for a normalized
submixture and $D_0$ for a hard dictionary approximating its
supremum to arbitrary accuracy. Then
$3\int\ln(R_H/D_0)\,dp_H$ approximates $T(p_H)-\tau(p_H)$
from above and $\int D_0\,dw\le1$. For the restricted law
$s=p_H(\cdot|E)$ with $E$ of positive probability, each trial
soft $R'$ satisfies
$$
    \int \ln R'\,ds\ \le\ \int\ln(ds/dw)\,ds
$$
by (1) and Jensen. Hence $3\int\ln((ds/dw)/D_0)\,ds$ bounds
$T(s)-\tau(s)$ from above. The bounded marginal densities of all
these subsources ensure the reference corrections above are finite
and cancel. The log integrals for the fitted or approximating
dictionaries remain integrable on restrictions of positive mass.
Thus Step 3 of Core passes to this setting. The remaining steps
use the finite-label entropy identities, (1), the inequalities
in Section 1 above and the same integral estimates as on finite
sets. In particular the replica inequality follows by the entropy
chain rule for finite draws and Gibbs' inequality applied to their
conditional observation laws against the normalized geometric
means of the two components. The proof of (2) of Core only uses
conditional moments and the bilinear inequality on equivalent
component laws. This proves the stated normalization on every
common part.

For an arbitrary finite-label optimizer, if the ratio exceeds
$1+\epsilon$, at least one such part has positive denominator and
ratio at least as large as the original ratio. Thus one still has
(1) of Core after selecting that part. If the selection or the
normalization keeps fewer than $k$ components, its resulting
ratio is bounded by $B_{k-1}$.

## 3. Weak compactness and existence of extremizers

Let $\mathcal P_k$ be the set of probability measures on
$\Delta_k\times\Delta_k\times[k]$, with coordinates $U,W,V$,
satisfying the calibration equations
$$
       \Pr(V=i|U)=U_i,\qquad \Pr(V=i|W)=W_i .
$$
These are closed linear constraints by integration against all
continuous test functions of the conditioning variable. Hence
$\mathcal P_k$ is compact for weak convergence. On this space
$I(V;U)$ and $I(V;W)$ are continuous by calibration, for example
$I(V;U)=H(\mathbb E U)-\mathbb E H(U)$. The quantities
$I(U;W), I(V;U,W)$ are lower semicontinuous by the variational
formula for relative entropy against continuous functions.
Thus $G_s(V)$ is upper semicontinuous.

The unrestricted gains $S,D$ of $(U,W)$ are lower semicontinuous.
At any fixed limit law use product partitions of the two
simplexes into sets with null boundaries for the respective
marginals and with shrinking mesh, choosing the partitions
nested and generating the Borel sigma fields. Such partitions
exist by choosing cutting levels outside the countable sets
of atoms of the coordinate marginals. For each fixed partition,
the finite source varies continuously at this law in the weak
topology. The two optimized finite gains are continuous there
by the compact finite reduction and finite enumeration of hard
partitions. They are lower bounds on the full gains and exhaust
them by Section 1. This argument for gains also applies at
infinite $I(U;W)$ since it uses only entropies of finite labels.

It follows that the set
$\mathcal K_k=\{P\in\mathcal P_k:S\le G_s(V)\}$ is compact.
Points of finite mutual information in it are precisely the
calibrated witnesses of interest. For $c>1$ the functional
$$
        J_c=cG_s(V)-D-(c-1)I(U;W)
$$
is upper semicontinuous with value $-\infty$ permitted.
Its maximum $F_k(c)$ on $\mathcal K_k$ is attained and
nonnegative by testing a product and a constant label.
It equals the supremum of $T-c\tau$ in the hierarchy with
zero denominators allowed. Indeed (10) of Core increases
this difference under posterior compression and maps the
inputs into $\mathcal K_k$. In particular $F_k(c)>0$ exactly
when $B_k>c$.

Induct on $k$ for attainment of the ratio. Equality
$B_k=B_{k-1}$ is immediate by induction. Otherwise compress
a maximizing sequence to calibrated observations. This keeps
the same labels and still approaches $B_k$. The denominators
are bounded away from zero. For if some subsequence had
$\tau\to0$, choose $\epsilon<\min(1,(B_k-B_{k-1})/3)$ and
apply Section 2 and Core. A reduction to fewer than $k$ labels
would contradict the definition of $B_{k-1}$, while keeping
all $k$ would require $\tau\ge m(\epsilon)$. The denominators
are bounded above by (9) in Core. Along a convergent subsequence
write $\tau\to t>0$ and let $P_*$ be the weak limit of the
calibrated laws. Upper semicontinuity gives simultaneously
$$
                J_c(P_*)\ge (B_k-c)t\qquad(c>1).
$$
Taking $1<c<B_k$ shows that the limit has finite information
and positive denominator by Section 1. Taking $c=B_k$ proves
attainment. Any subsequential weak limit obeys the same argument.
In particular priors cannot vanish on this maximizing sequence
if $B_k>B_{k-1}$.

One also gets convergence of the separate quantities on the
subsequence. The inequality at $c=B_k$ must be equality, so
each of $I(U;W),D,G_s(V)$ converges to its value at the limit
by the three semicontinuity statements. This avoids assuming
continuity of mutual information for arbitrary weak limits.

## 4. A finite outer approximation

Fix $k$ and $c>1$. Use $\eta\downarrow0$ as in (11) of Core,
$\delta=h_2(\eta)+\eta\ln k$ and
$N=(1+\lceil k/\eta\rceil)^k$. Maximize
$$
       T-c\mathcal E(V)
       \quad\text{on laws of }(X,Y,V)\in[N]\times[N]\times[k]
       \quad\text{such that }\quad
       \mathcal E(V)-\tau\le4\delta.                          \tag{2}
$$
Call this finite-dimensional maximum $A_\eta$. The closed
constraint gives attainment. We have
$$
       F_k(c)\le A_\eta+4c\delta,\qquad
       F_k(c)=\lim_{\eta\downarrow0}A_\eta .                  \tag{3}
$$
The first assertion follows by quantizing a maximizing law
as in (11) of Core. Indeed the loss in $G_s(V)$ is at most
$4\delta$ and the maximal soft gain cannot increase. For the
reverse limit take maximizers of (2) and compress both observations
to their posteriors over $V$. This works even for a nonoptimal
witness. Its gain can only increase, both maximal gains and
the mutual information can only decrease, so $J_c$ cannot
decrease and $S-G_s(V)$ stays at most $4\delta$. Every
subsequential weak limit lies in $\mathcal K_k$ and the upper
semicontinuity bound proves (3). This last argument tolerates
any additional error tending to zero in both objective and
constraint.

For clarity, there is no need for an exact nonlinear optimizer
to get effective upper bounds in (3). One may enumerate rational
grids of all these finite laws. A total variation change of
$e\le1/2$ changes each entropy of a marginal by at most
$h_2(e)+e\ln L$ on $L$ atoms. A common stochastic channel from
$(X,Y)$ to a new alphabet preserves this variation bound on
the enlarged law. Thus the same entropy-sum estimates bound
the changes in either optimized score, using at most $N^2$
new labels. Minimizing over a rational grid of channels also
approximates $\tau$ to any prescribed error by the same
estimate row by row. Hard scores use finite enumeration.
Choose meshes and precision giving errors at most $\eta$ in
each of the objective and constraint values, including
approximating any true law by a grid point. Retain grid points
passing the constraint with this slack, and add the objective
slack to the largest retained value. This is an upper bound
on (2) and converges in (3) by the same compactness proof.

Finally suppose $B_k>c+\zeta$, $0<\zeta<1$. Section 2 with
$\epsilon=\zeta/2$ yields a witness for
$F_k(c)\ge m(\zeta/2)\zeta/2$. Hence an upper bound in (3)
strictly below this number certifies $B_k\le c+\zeta$.
For each $c>B_k$ the procedure eventually succeeds for every
fixed positive $\zeta$. Interleaving the searches for rational
$c>1,\zeta\in(0,1)$ and retaining the best certified bound
gives the claimed decreasing upper approximation, starting
for instance from the universal Lean bound. These computations
are not suggested as practical numerical methods. A bound for
one $B_k$ alone is not an upper bound for $C^*$.
