# The rate of deterministic descriptions

The weighted problems used in [the upper bound](tilt/README.md)
have an operational meaning. They give the entire rate curve for
deterministic descriptions of independent copies. At fixed positive
rate we can also compute the coefficient of the logarithmic cost on
full support. In particular a code with a sharp constraint on its
**number of distinct labels** suffices.

Use nats and a fixed finite source $p$, $Z=(X,Y)$.
Write $S(V)=I(X;Y|V)+I(V;Y|X)+I(V;X|Y)$,
$I_0=I(X;Y)$, $\tau=\min S$, and $T$ for the deterministic minimum.
All results in this file are paper proofs. They use the elementary
information bottleneck and coding principles of the
[endpoint representation](Endpoints.md), [Lorell's duality and
the product Fourier test](IndependentCopies.md). The finite-length
upper bound uses an independent random codebook and a one-dimensional
change of measure, as in random coding for rate-distortion theory.

## 1. The rate curve and sharp fixed-rate theorem

Set
$$
 \begin{aligned}
 D(R)&=\min_{I(V;Z)\le R} S(V),\\
 T_n(R)&=\min_{G=g(Z^n),\,|\mathrm{range}(g)|\le e^{nR}} S_n(G),\\
 U_n(R)&=\min_{G=g(Z^n),\,H(G)\le nR} S_n(G)
 \end{aligned}
$$
where $S_n$ uses the two full strings in place of $X,Y$. The
stochastic minimum may use arbitrary latents, or equivalently
finite ones. Let $R_*=\min_{S(V)=\tau} I(V;Z)$.

**Theorem.** For every fixed $R\ge0$,
$$
 \lim_{n\to\infty}T_n(R)/n=\lim_{n\to\infty}U_n(R)/n=D(R).
                                                                  \tag{1}
$$
The curve is convex, nonincreasing and $1$-Lipschitz. It is the
constant $\tau$ from $R_*$ onwards. If
$f(t)=\min_V[M(V)+tB(V)]$ as in [Geometry](weighted/Geometry.md),
then
$$
 D(R)=\max_{0\le\lambda\le1}
 \left[\lambda I_0+(1-\lambda)
       f\left(\frac{1+\lambda}{1-\lambda}\right)-\lambda R\right].
                                                                  \tag{2}
$$
At $\lambda=1$ interpret the product with $1-\lambda$ as zero.

Suppose $p$ has full support and $T>\tau$. For each fixed $R>0$
there is a unique maximizing $\lambda=\lambda(R)<1$ in (2).
Then both $T_n(R)$ and $U_n(R)$ equal
$$
          \boxed{\displaystyle nD(R)+\frac{3+\lambda}{2}\ln n
                                  +O_{p,R}(1).}                \tag{3}
$$
For $R\ge R_*$ use $\lambda=0$, **including** at $R=R_*$.
The upper estimate in (3) holds on connected supports with strict
gap. The corresponding lower estimate holds under the cycle test in
Section 4. It is important not to assume the same asymptotic behavior
for all support graphs. At $R=0$ both costs equal $nI_0$ exactly.
If $T=\tau$ and the support is connected, the constant label is
optimal at every rate.

## 2. Exact reduction to one copy

The set of attainable triples
$(I(V;Z),I(V;X),I(V;Y))$ is compact and convex. Indeed they are
translations of averages of three continuous negative entropies
of the component laws with prescribed barycenter. This uses the
posterior on the **finite** input, so also covers arbitrary
measurable outputs. Carathéodory gives a finite representation.
Write $r=I(V;Z)$ and
$$
        S(V)=I_0+3r-2I(V;X)-2I(V;Y)=I_0-r+2B(V).
$$
It follows that $D$ is convex and nonincreasing, $D(0)=I_0$
and $D(R)\ge I_0-R$. These properties imply the Lipschitz bound
and the supporting-line formula with slopes $-\lambda$ in $[-1,0]$.
For $0\le\lambda<1$,
$$
 S(V)+\lambda r=\lambda I_0+(1-\lambda)(M(V)+tB(V)),
 \qquad t=(1+\lambda)/(1-\lambda).
$$
At $\lambda=1$ the minimum is $I_0$. This proves (2).

For any deterministic code on $n$ copies, take a uniform independent
index $J$ in $[n]$, and on the single input $Z_J$ use the latent
$V=(J,G,Z_{<J})$. Then
$$
 \begin{aligned}
 n I(V;Z_J)&=H(G),\\
 n I(V;X_J)&=I(G;X^n)+\sum_j I(X_j;Y_{<j}|X_{<j},G),
 \end{aligned}
$$
with the symmetric identity for $Y$. These are the chain rule and
independence of the inputs across copies. In particular
$$
 S_n(G)=n S(V)+2\sum_j\big[
 I(X_j;Y_{<j}|X_{<j},G)+I(Y_j;X_{<j}|Y_{<j},G)\big].          \tag{4}
$$
This proves $T_n\ge U_n\ge nD$. It also shows that any sequence
of deterministic codes with $S_n/n\to\tau$ has, up to subsequences,
the information rates of a single stochastic optimum. Indeed the
two sums are $o(n)$ and the triple for $V$ approaches the compact
optimal face. In particular $\liminf H(G)/n\ge R_*$.

On connected support with $T>\tau$, $R_*>0$. For $0<R\le R_*$
choose a minimizer of rate $r=R$ (strict decrease before $R_*$
follows from convexity). For $R>R_*$ choose the optimizer of rate
$r=R_*$. In either case $r>0$. If $\lambda=1$ is active then
$B(V)=0$, making the posterior a common function of the two
endpoints, hence constant by connectivity. Thus $\lambda<1$.
The chosen minimizer is optimal for every active weight, so its
positive-prior components $P_i$ have full support on the support
graph, by [the contact calculation](weighted/Geometry.md).
At the resulting interior channel the derivative of $I(V;Z)$
is nonzero along some direction: mixing the channel with its
constant prior has directional derivative at most $-r$ by
convexity. Stationarity of $S+\lambda I(V;Z)$ therefore fixes
$\lambda$ uniquely. In particular it is zero at $R_*$ and
$D$ is differentiable throughout $(0,\infty)$.

## 3. A codebook attaining the logarithmic upper bound

Take the optimizer just chosen, with prior $\pi$. Write
$k=3+\lambda$, $b=k/2$, and $L(i,z)=\ln(P_i(z)/p(z))$.
The contact equation at the weighted problem reads
$$
 P_i=w(P_{iX}P_{iY})^{1/b}.
$$
Thus for a function $c(z)$ independent of $i$,
$$
  2\ln\frac{P_{iX}(x)P_{iY}(y)}{p_X(x)p_Y(y)}
                    = k L(i,z)+c(z).
$$
Generate $m=\lfloor e^{nr}\rfloor$ words independently from
$\pi^n$. For each input $z^n$ use the index of a word maximizing
the sum of $L$ over coordinates, breaking ties by the least index.
Call that maximum $L_{\max}$. By using the product marginal laws
of each word as candidates to predict $X^n$ and $Y^n$ given its
index, Gibbs' inequality gives, for each fixed book,
$$
 S_n(G)-nD(R)
     \le 3(\ln m-nr)+k(nr-\mathbb E_{Z^n}L_{\max}).           \tag{5}
$$
Indeed $H(G)\le\ln m$, and the summed $c(z)$ has the same
expectation as for the optimizing channel.

Here is the required estimate on the maximum, including a proof
which allows lattice laws. It holds for **any** finite channel
with positive $r$ and positive posterior on every input for all
active letters:
$$
           \mathbb E L_{\max}=nr-\tfrac12\ln n+O(1).         \tag{6}
$$
Condition on $z^n$. The sum $L_n$ for one word under the product
posterior has likelihood ratio $e^{L_n}$ to the product prior.
Its mean is $d=\sum_j D(P(V|z_j)\Vert\pi)$. Its variance is a
sum of bounded single-cell variances, with strictly positive
mean per coordinate under the source. Otherwise at every cell
the likelihood ratio is constant across all letters, forcing
$r=0$. Thus off an event of exponentially small probability
the variance is at least $c_0 n$ and $|d-nr|\le\epsilon n$
for any sufficiently small fixed $\epsilon>0$ by concentration.

For these inputs the posterior probability of any unit interval
is $O(1/\sqrt n)$ by the Berry–Esseen inequality for independent
bounded summands with total variance at least $c_0 n$. Also there
exist constants $A,C,c,\eta>0$ such that for $|s-d|\le\eta n$,
$$
    \Pr_{\rm post}(s\le L_n\le s+A)
           \ge c n^{-1/2}e^{-C(s-d)^2/n}.                    \tag{7}
$$
To see this tilt the posterior by $e^{\theta L_n}$ to mean
$s+A/2$. The second derivative of the log moment generating
function is between two positive multiples of $n$ in a fixed
neighborhood of zero, by bounded summands and the variance bound
at zero (the third derivative is $O(n)$). Thus such a tilt
exists with $|\theta|=O((|s-d|+A)/n)$ for small $\eta$ and large
$n$. Berry–Esseen gives a probability at least $c'/\sqrt n$ for
the interval under the tilt by choosing $A$ a sufficiently large
constant. Undoing the tilt costs a factor at most
$\exp(C'(1+(s-d)^2/n))$ there, by Taylor's formula. This proves (7).

Put $s_0=nr-\frac12\ln n$. Sum the unit interval upper bounds
above $s$, with weights $e^{-L_n}$, and use a union bound on the
book. This gives $\Pr(L_{\max}\ge s_0+x)\le C'e^{-x}$ for
$x\ge0$. Conversely (7) gives
$$
 \Pr(L_{\max}<s_0-x)
 \le\exp\{-c'\exp[x-C(s_0-x-d)^2/n]\}
$$
when the condition of (7) holds. For $0\le x\le\eta' n$, with
$\epsilon,\eta'$ small enough, the exponent in square brackets
is at least $x/2-C''(1+(d-nr)^2/n)$. Integrate the tail, using
the bound one until the last expression is positive. At $x=\eta'n$
the bound is doubly exponentially small if $\epsilon$ was chosen
sufficiently small, and $|L_n|=O(n)$ always. This proves a lower
shortfall at most $O(1+(d-nr)^2/n)$ conditionally. Average over
inputs, using $\mathbb E(d-nr)^2=O(n)$ and the trivial linear bound
on exceptional inputs. This proves (6). Equations (5) and (6)
prove the upper estimate in (3) with a fixed book.


For completeness (1) on disconnected supports requires no positivity.
For $R>0$ take any finite test channel of rate $r<R$ arbitrarily
close in score to $D(R)$, possible by mixing with the constant
channel and continuity. Use $\lfloor e^{nR'}\rfloor$ independent
prior words for $r<R'<R$. Accept the first word forming an empirical
law with the input within $\delta$ in total variation of the desired
joint law and with no mass outside its support. If none works, send
a separate failure label. For all input types sufficiently close to
$p$, the product posterior passes this test with probability at least
$1/2$ for large $n$ by the law of large numbers for bounded sums.
On the test the log likelihood ratio to the product prior is at most
$n(r+C\delta)$, with a finite $C$ depending on the test channel.
Thus the failure probability averaged over inputs and books tends
to zero for small $\delta$. On successful inputs the product
conditional marginal log scores per letter differ from the target
ones by $O(\delta)$. Use the source marginals for the failure label.
Gibbs as in (5) now gives limiting cost per copy at most
$S(V)+3(R'-r)+O(\delta)$. Let $\delta\to0$, $R'\downarrow r$
and take channels approaching $D(R)$. This proves (1).
The same argument with a diagonal sequence and (4) realizes the
whole optimal rate interval: for an optimizer of rate $r$ the
constructed rates have limsup at most $r$, and the two normalized
endpoint informations have liminf at least the two target values.
Since the scores cannot undershoot $\tau$, all three must converge
to the targets.

## 4. A matching lower bound

Use the same $k,b,w$ as in Section 3. On probability laws supported
on the source support let
$$
    G_w(q)=k\sum_z q_z\ln\frac{q_z}{w_z(q_X(x)q_Y(y))^{1/b}} .
$$
It is nonnegative by the norm constraint and Gibbs. Direct
expansion for any deterministic code gives
$$
 S_n(G)+\lambda H(G)-n[D(R)+\lambda R]
       = \sum_g p_g G_{w^{\otimes n}}(p^n(\cdot|g)).          \tag{8}
$$
In fact the optimizer has zero average defect in one copy, and
$\lambda r=\lambda R$.

Suppose some cycle in the connected support has nonzero alternating
sum of $\ln(w/p)$. Every nonempty restriction of $p^n$ has defect
at least $(k/2)\ln n-O(1)$. To verify the extension of
[the product Fourier argument](IndependentCopies.md), take the
complex norm $N_b$ with test vectors of $\ell^b$ norm one. It
tensorizes by the triangle inequality in $\ell^{b'/b}$, $b'=b/(b-1)$,
as $b\le2$. More explicitly in the sliced proof there, replace
$3/2,3$ with $b,b'$ respectively. Use $u^{(1+it)/b}$,
$v^{(1+it)/b}$ in the Fourier integral with the same scalar
majorant $(1+|s|)e^{-|s|}$. For every restriction $q$ this gives
$$
 e^{-G_{w^{\otimes n}}(q)/k}\le
 \frac{2}{\pi}\int_{\mathbb R}
 \frac{N_b(w e^{it\ln(w/p)})^n}{(1+t^2)^2}\,dt .
$$
The norm drops at least by a positive constant times the square
of the sine of half the cycle phase, by exactly the compactness
and alternating-product argument in that proof. Positivity of
maximizers follows from connectivity. Thus the integral is
$O(1/\sqrt n)$. Inserting this in (8) and $H(G)\le nR$ proves
the desired lower estimate even under the entropy constraint.

On full support with a strict gap the cycle hypothesis is automatic.
If it failed, $p/w$ would have rank one. Write $a_i=P_{iX}^{1/b}$
and $b_i=P_{iY}^{1/b}$. Then $w b_i=a_i^{b-1}$ and
$w^\top a_i=b_i^{b-1}$ by norming. Consequently
$(p/w)w^\top$ has rank one and entries
$\sum_i\pi_i a_i(x)a_i(x')^{b-1}$. Each entry is bounded by the
product of the two corresponding diagonal entries to powers
$1/b,1-1/b$ by Hölder. Rank one forces equality in each orientation,
so all functions $i\mapsto a_i(x)$ are proportional. Normalization
forces the $a_i$ to coincide and then the $b_i$ coincide too.
This contradicts $r>0$, finishing (3).

## 5. Two different costs at the same optimum

The support cap at $R_*$ in (3) is often exponentially smaller than
the number of labels for an **exactly** optimal stochastic channel.
For instance suppose the source is connected with strict gap and
has a unique finite optimal measure on $m$ distinct contact laws.
By [product rigidity](Contacts.md) exactly $m^n$ active labels are
needed at stochastic equality on $n$ copies. Yet the deterministic
code in (5) uses only $\lfloor e^{nI(V;Z)}\rfloor$ labels and
loses at most $\frac32\ln n+O(1)$ in total. Here
$I(V;Z)<H(V)\le\ln m$ by full posterior support. This distinguishes
the complexity of reproducing the optimal mixture from the
complexity of approximating its score.

