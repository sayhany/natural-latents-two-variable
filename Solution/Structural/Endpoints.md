# Random endpoints, common information and the two changes of slope

This is an exact information-bottleneck representation of both
scores. The random endpoint observation in this note is an auxiliary
variable, distinct from a latent to be optimized. All statements here
are paper proofs.

## 1. The quantity being compared is an increment

Make a bipartite graph with a distinct vertex for each letter on
each side. The input $Z$ is a random edge of law $p_{xy}$. The
observable $W$ chooses one of its endpoints with probability $1/2$
each, remembering the side. For an arbitrary channel $U$ from $Z$
use $U-Z-W$, and write
$$
 B=I(U;X|Y)+I(U;Y|X),\quad M=I(X;Y|U),\quad
 \Psi=H(X|Y)+H(Y|X).
$$
Directly
$$
 \begin{aligned}
 I(U;W)&=\tfrac12[I(U;X)+I(U;Y)],\qquad I(U;Z|W)=B/2,\\
 I(W;Z|U)&=\tfrac12[H(X|U)+H(Y|U)],\\
 I(W;Z|U)+a I(U;Z|W)&=\Psi/2+M+\tfrac{a-1}{2}B .
 \end{aligned}                                               \tag{1}
$$
Use $R_a,D_a$ of [Bottleneck](Bottleneck.md) with $W$ in the role
of the observation $V$ there. Their input is $Z$. The replication
increment $\alpha=I(W';Z|W)$ equals $\Psi/4$, since only a choice
of the opposite endpoint gives new information. Both bottlenecks
at $a=1$ equal $\Psi/2=2\alpha$, by (1) with $U=Z$. Thus we have
$$
 \boxed{\quad
 \tau=R_3-R_1,\qquad T=D_3-D_1 .
 \quad}                                                       \tag{2}
$$
In particular $C^*$ is the supremum of the ratio of these two
increments over probability laws on edges of finite bipartite
graphs with positive denominator. A multiplicative comparison
of the **values** $D_3$ and $R_3$ does not suffice, since the
common offset $\Psi/2$ may be arbitrarily large relative to $\tau$.

For general $a>0$ minimizing the bottleneck is equivalent to
minimizing $I(U;Z)-(1+1/a)I(U;W)$. This uses the convention
with a multiplier on the preserved information in the
[information bottleneck of Tishby, Pereira and Bialek](https://arxiv.org/abs/physics/0004057).
At $a=3$ the multiplier is $4/3$. On a deterministic channel
$I(U;Z)=H(U)$, which is the
[deterministic bottleneck of Strouse and Schwab](https://arxiv.org/abs/1604.00268).
The determinant of the comparison in (2) is the gain from allowing
randomization after subtraction of the cost already forced by
the random endpoint.

## 2. Three equivalent critical values

Let $s$ denote the KL contraction coefficient of the channel
$Z\to W$ **with the input law fixed**,
$$
 s=\sup_{q\ne p}\frac{D_{\rm KL}(q_W\Vert p_W)}{D_{\rm KL}(q\Vert p)}
  =\sup_{q\ne p}
   \frac{ D_{\rm KL}(q_X\Vert p_X)+D_{\rm KL}(q_Y\Vert p_Y)}
          {2D_{\rm KL}(q\Vert p)} .                           \tag{3}
$$
Here $q$ is supported on the positive edges. Define $s_d$ as
the largest ratio $I(G;W)/H(G)$ among nonconstant deterministic
codes of positive entropy. Use value zero for either empty
supremum. One always has
$$
 s=\sup_{U-Z-W,\ I(U;Z)>0} I(U;W)/I(U;Z)\ \ge\ s_d .
$$
The upper bound on the ratios follows by averaging (3) over $U$.
To approach any ratio in (3), use a binary $U$ whose rare event
of probability $\epsilon$ has conditional input $q$, using
$(p-\epsilon q)/(1-\epsilon)$ otherwise. The divergence of the
other component is $O(\epsilon^2)$ at both input and output.
This is the fixed-input form of the strong data processing
inequality, see for example
[Anantharam, Gohari, Kamath and Nair](https://arxiv.org/abs/1304.6133).

The following tests for $a\ge1$ are exact on a connected support.

* The constant latent minimizes $R_a$ if and only if
  $s\le a/(1+a)$.
* The constant code minimizes $D_a$ if and only if
  $s_d\le a/(1+a)$.
* The two minima coincide if and only if $s\le a/(1+a)$
  when $a>1$. At $a=1$ they always coincide.

Indeed the first two statements follow from the multiplier.
For the third, equality of the minima gives a stochastic optimum
which is deterministic. If a label uses one endpoint of a positive
edge, it must be present on the edge. For instance, if it has mass
on row $x$ and none on column $y$, add a mass $\epsilon$ from cell
$(x,y)$ to this label from the positive one there. By the
[weighted entropy formula](weighted/Geometry.md) for $t=(a-1)/2$
the objective changes by $-t\epsilon\ln(1/\epsilon)+O(\epsilon)$.
If the label uses the column too the leading coefficient is
$-(1+2t)$. Both contradict optimality. Hence the deterministic
optimum has only one active label by connectivity. At $a=3$ the
third assertion also follows from the
[Lean equality theorem](Equality.lean). In norm language
$s\le a/(1+a)$ is precisely the hypercontractive inequality
$\mathbb E_p fg\le\|f\|_{b,p_X}\|g\|_{b,p_Y}$ with
$b=2a/(1+a)$. To check this equivalence use the variational
formula for log moments of $u(X)+v(Y)$ and the dual variational
formula for divergence, or test $u=\ln(q_X/p_X)/b$ and the
analogous $v$, with positive approximation of zeros.

On any nontrivial connected support $s<1$. Away from $q=p$ this
follows by compactness and the impossibility of equality in both
marginal data processing inequalities. Indeed equality makes
$q/p$ simultaneously a function of both endpoints. Near $q=p$,
write $q=p(1+h)$ and use uniform quadratic expansions on the
finite positive support. The limiting upper bound is the
largest value of
$$
 \frac{\|\mathbb E[h|X]\|^2+\|\mathbb E[h|Y]\|^2}{2\|h\|^2}
$$
for mean-zero $h$ in $L^2(p)$, strictly below one by the same
connectivity argument. Equivalently this number is
$(1+\rho_{\rm max})/2$ with maximal correlation set to zero
when one side is constant. To see this square the norm of the
map taking $h$ to the pair of projections. The map times its
adjoint on the direct sum of centered coordinate spaces has
identity diagonal blocks and cross-conditional expectations off
the diagonal.

For disconnected graphs condition on the common component label
$K$. Adjoining $K$ to $U$ decreases $M$ by $H(K|U)$ and leaves
$B$ unchanged. The optimization therefore splits into independent
component optimizations for either kind of code. In particular
the original stochastic weighted value
$f(t)=\min(M+tB)$ reaches
$$
                I(X;Y)-H(K)
$$
at the **finite** threshold
$\max_C\max(0,(2s_C-1)/(2-2s_C))$, over positive components.
The hard version has the threshold with $s_{d,C}$. This follows
by solving the two multiplier tests and using
$I(X;Y)=H(K)+I(X;Y|K)$. Here $H(K)$ is Gács–Körner common
information. The common plateau and both thresholds also cover
a disjoint union of products.

## 3. The low-weight slope and curvature

For the stochastic optimization the right derivative at $t=0$ is
$$
 f'(0+)=C_{\rm W}(X;Y)-I(X;Y),\qquad
 C_{\rm W}=\min_{X-U-Y} I(U;Z) .
$$
This is [Wyner's common information](https://doi.org/10.1109/TIT.1975.1055346).
In fact all minimizers at zero have $M=0$, and there
$B=I(U;Z)-I(X;Y)$ by the chain rule. The derivative of the minimum
of affine functions on the compact space of channels is the least
active slope from the right. The cardinality reduction follows,
including at zero, by retaining the mixture law and moving on
affine dependences of the component laws, as for the
[weighted envelope](weighted/Geometry.md). The same formula for
the hard derivative replaces $C_{\rm W}$ by the minimum $H(G)$ over
partitions into product blocks. These are rectangles on which the
law has rank one. All cells of the rectangle of a positive block
must be present, since its conditional law is a product.

The slopes need not admit any universal ratio as $t\downarrow0$.
Take uniform binary signs with correlation $r>0$ tending to zero.
Every hard product block uses at most two cells for $r<1$, so
$H(G)\ge\ln(2/(1+r))$, while a row code costs $\ln2$ before
subtracting $I(X;Y)$. For the stochastic problem first draw a
uniform sign $U$, then draw $X,Y$ independently with conditional
mean $\sqrt r\,U$ each. The mutual information $I(U;Z)$ tends to
zero by continuity. For every fixed $0<r<1$ the stochastic
derivative is positive, since attaining zero would give a
zero-error latent. Thus the supremum of the ratio at the auxiliary
weight $t$ diverges as $t\downarrow0$.

Finally let $1\le b\le2$ and introduce the two convex functions
$$
 J(b)=\max_U[I(U;X)+I(U;Y)-bI(U;Z)]
$$
with stochastic and deterministic channels, respectively.
Both have $J(1)=I(X;Y)$ and $J(2)=0$. The desired scores are
their midpoint second differences
$$
     \mathcal E_{\rm opt}=J(1)-2J(3/2)+J(2)
       =\int_{(1,2)}\min(b-1,2-b)\,dJ'(b).
$$
The last integral is with the nonnegative second derivative
measure, by integrating the monotone right derivative. In the
hard problem this measure has finite support. Each atom is
the drop in label entropy between optimizing codes at a change
of slope. These descriptions do not require a nested family
of minimizing partitions.

## 4. What if the graph is not bipartite?

This section proves a boundary on the graph interpretation. Let
$Z$ have positive mass on the edges of a finite simple undirected
graph, $W$ a random endpoint, and $\bar W$ the opposite endpoint.
Then
$$
 \begin{aligned}
 H(Z|W)&=2I(W';Z|W)=2\alpha,\\
 R_1-H(Z|W)&=\min_{U-Z-W}
                 [I(W;\bar W|U)-\ln2].
 \end{aligned}                                                \tag{4}
$$
In this notation $W'$ is a fresh independent choice of endpoint,
and $\bar W$ is determined by $(Z,W)$. The first line holds
because the second endpoint draw is a fair choice between no
new information and complete identification, with the choice
itself detectable and independent given $W$. For the second line
expand the bottleneck using $H(W,\bar W|U)=H(Z|U)+\ln2$
and $H(W|Z)=\ln2$. The equality holds also with both optimizations
restricted to deterministic labels.

**Proposition.** For these endpoint experiments,
$$
           R_1=D_1=2\alpha
             \quad\Longleftrightarrow\quad
             \text{the support graph has no triangles}.
$$
On a triangle, combine a small positive component uniform on
those three edges and use single edges for the residual law.
The triangle component gives $I(W;\bar W)=\ln(3/2)$, while each
single edge gives $\ln2$. Thus $R_1<2\alpha$.

Conversely, on a triangle-free graph the probability that two
independent draws from **any** vertex distribution are adjacent
is at most $1/2$. This is the triangle-free case of the
Motzkin–Straus bound. For a short proof move all the mass of two
nonadjacent vertices to the one with larger neighbor mass.
The objective is linear in this move so does not decrease.
Iterate to a clique, here of size at most two. For any conditional
edge law, apply divergence to the event of adjacency, comparing
the ordered endpoints to independent copies of their common
marginal. This gives $I(W;\bar W)\ge\ln2$. Together with the
single-edge code it proves the proposition.

On a bipartite graph $I(W;\bar W|U)-\ln2=I(X;Y|U)$.
Merely passing to a bipartite double cover in (4) allows extra
codes depending on the orientation of the edge. The original
challenge uses the bipartite case and no implication for its
optimal ratio is claimed here from nonbipartite examples.

