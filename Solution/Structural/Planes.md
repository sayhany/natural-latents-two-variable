# A sharp incidence inequality and the optimal face of a projective plane

The results here are paper proofs. The input from the natural
latent formalization is [Lorell's contact duality](IndependentCopies.md).
The cubic viewpoint is described in [Cubic.md](Cubic.md). For
background on finite-field Radon transform inequalities see
[Koh](https://doi.org/10.1090/S0002-9939-2013-11668-0).
The argument here works for arbitrary incidence structures with
the stated parameters, including planes without field coordinates.

Let $d\ge2$ be an integer and put $a=d-1$, $N=d^2-d+1$.
For a finite bipartite graph of maximum degree at most $d$
and with no cycle of length four, with incidence matrix $A$,
$$
        \|A\|_{3/2\to3}\le d/N^{1/3}.
        \tag{1}
$$
This constant is exact whenever there is a projective plane of
order $a$, for instance for every prime power $a$. In fact
equality requires a projective plane component, allowing the
six-cycle for $a=1$. Equivalently, every probability law on
such a graph satisfies
$$
     F(q)=3H(q)-2H(q_X)-2H(q_Y)\le \ln(d^3/N).                 \tag{2}
$$
For a projective plane of order $a\ge2$ we classify all
$2N+1$ equality laws, their mixtures and optimal latent sizes.
Some mixtures arbitrarily close to the uniform incidence law
require **at least $2N-1$ stochastic labels** on alphabets of
size $N$ on each side.

## 1. A scalar inequality with two different equality shapes

For $d$ nonnegative numbers $u_i$,
$$
 N\left(\sum u_i^2\right)^3+d^2(d-1)\sum u_i^6
                 \le d^3\left(\sum u_i^3\right)^2.           \tag{3}
$$
Besides zero, equality holds for equal numbers and for
permutations of a positive multiple of $(a,1,\ldots,1)$.

Normalize $\sum u_i^3=1$ and put $p_i=u_i^3$. Maximize
$N(\sum p_i^{2/3})^3+d^2a\sum p_i^2$ on the simplex.
At any boundary point moving a small mass $\varepsilon$ to a
zero coordinate from a positive coordinate gains a positive
multiple of $\varepsilon^{2/3}+o(\varepsilon^{2/3})$.
Thus the maximum is interior. Write $S=\sum p_i^{2/3}$ there.
All positive coordinates solve the same equation
$$
                    NS^2 t^{-1/3}+d^2a t=\text{constant}.
$$
The left side is strictly convex with one minimum. If there are
two values, the larger one occurs just once. Otherwise transfer
mass between two equal larger coordinates. The first derivative
of $S$ in that direction vanishes and the objective's second
derivative is four times the positive slope of the displayed
function at the larger root.

It suffices to check $u=(t,1,\ldots,1)$ by homogeneity. The
right minus the left of (3) factors as
$$
 (d-1)(t-1)^2(t-d+1)^2(t^2+2dt+d-1).
$$
This proves (3), including the equality cases.

## 2. The graph inequality and a ratio bound

Apply (3) to the list of $u_y$ on each row, padding with zeros.
Each column appears at most $d$ times, and each ordered pair of
distinct columns appears together at most once. Consequently
$$
 \begin{split}
 \sum_x\left(\sum_{y\sim x}u_y^2\right)^3
 &\le\frac{d^3}{N}\sum_x\left[
   \frac1d\sum_{y\sim x}u_y^6+
   \sum_{\substack{y,z\sim x\\y\ne z}}u_y^3u_z^3\right]\\
 &\le\frac{d^3}{N}\left(\sum_y u_y^3\right)^2 .
 \end{split}
$$
This gives (1) by positivity. If equality holds at a nonzero
input, each positive column has degree $d$, every pair of them
occurs once and every touched row has $d$ positive columns
by (3). The touched subgraph is a component. Counting the other
columns seen from each positive column gives exactly $N-1$.
There are $N$ rows too. Every pair of rows meets once since each
row meets $d(d-1)$ distinct other rows. This is the claimed
plane, and constant inputs on a plane attain equality.

For equivalence with (2), put $w=N^{1/3}A/d$ and apply the
nonnegative kernel defect $G_w(q)=\ln(d^3/N)-F(q)$.
Conversely the sharp maximum of $F$ on a fixed graph is
$3\ln\|A\|_{3/2\to3}$. One can maximize in turn over $q$ and
two probability vectors $u,v$ the expression
$$
 3H(q)+2\sum_x q_X(x)\ln u_x+2\sum_y q_Y(y)\ln v_y.
$$
At fixed $q$ this gives $F(q)$, and at fixed $u,v$ it gives
$3\ln\sum_{x\sim y}u_x^{2/3}v_y^{2/3}$ by the Gibbs formula.

For **every** $p$ on such a graph the envelope therefore gives
$\tau(p)\ge\Psi(p)-\ln(d^3/N)$, where
$\Psi=H(X|Y)+H(Y|X)$. For the uniform law on a $d$-regular
graph without a four-cycle, this yields
$$
 \tau(p)\ge\ln(N/d),\qquad T(p)\le\ln d,\qquad
 \frac{T(p)}{\tau(p)}\le\frac{\ln d}{\ln(d-1+1/d)}
 \le\frac{\ln 2}{\ln(3/2)}<1.71.                             \tag{4}
$$
The hard code here is one endpoint. For the last comparison use
$1-1/d+1/d^2\ge3/4$ and $\ln d\ge\ln 2$. The bound tends to one.
Regularity and the uniform law are needed for this deduction
from (2).

## 3. All contacts of a finite projective plane

Now let $A$ be a projective plane of order $a\ge2$, with
$y$ indexing points and $x$ indexing lines. Write $p^0$ for
the uniform incidence law. With $w=N^{1/3}A/d$, the full list
of contacts is $p^0$ and, for each vertex, one law $Q$.
The contact corresponding to a point $j$ has density
on the incidence edges
$$
 \frac{Q_j(x,y)}{p^0(x,y)}
   =a^{-2}+(1-a^{-2})A_{xj}+(a^2-1)1_{\{y=j\}} .             \tag{5}
$$
For a line exchange the two sides in (5).

Indeed a nonnegative maximizing input in (1) is of the form
$(u_y^2)_y$ with $\sum u_y^3=1$. Every point occurs, and every
pair is on a line. Thus by (3) either all $u_y$ agree or they
have exactly two values in ratio $a$. In the latter case the
set of high points contains the full line through any two of
them, because a nonconstant row has a single high point.
Such a proper nonempty set is a singleton or a line. In fact a
line together with one additional point generates the whole
plane by the lines joining them. All these possibilities attain
equality, since each row has the required shape. Each maximizing
input determines a unique first test vector by equality in Hölder,
and thus a unique contact by the kernel equations. The constant
case gives $p^0$. A singleton $j$ gives point masses proportional
to $a^3$ at $j$ and $1$ elsewhere with normalizer $aN$.
Here "point masses" refers to the $Y$ marginal. The $X$ marginal
is proportional to $a^3$ on lines through $j$ and $1$ elsewhere,
with normalizer $a^2 N$. Substitution gives (5).
The remaining cases are the transposed singleton laws, since
their high point sets are lines. This proves the list.

## 4. The entire mixture face and minimal cardinality

The average of the $N$ point contacts, and separately the average
of the $N$ line contacts, is $p^0$. The two simplices have
linearly independent centered spans. More precisely, write
$$
 p=p^0+\sum_x h_x Q_x+\sum_y k_y Q_y,\qquad
                      \sum_x h_x=\sum_y k_y=0                \tag{6}
$$
with $Q_x,Q_y$ the line and point contacts respectively.
On incidence edges, the ratio $p/p^0-1$ divided by $a^2-1$
is an additive function of $x,y$, with centered coefficients
$$
    \begin{pmatrix} I & a^{-2}A\\ a^{-2}A^\top&I\end{pmatrix}
                \binom{h}{k}.
$$
Centered coefficients of an additive function on the support
are unique by connectivity. On the centered vector spaces $A$
has singular values $\sqrt a$ by $AA^\top=aI+\mathbf1\mathbf1^\top$.
Thus the displayed map is invertible. This proves uniqueness
in (6) and identifies the affine hull as all additive perturbations
of $p^0$ on the support with mean zero.

Put $u=-N\min h$, $v=-N\min k$. The law in (6) is a mixture
of contacts **if and only if** $u+v\le1$. Indeed every
representation has line weights $h_x+s/N$ and point weights
$k_y+t/N$ with $s\ge u,t\ge v,s+t\le1$, and the remaining
weight $1-s-t$ multiplies $p^0$. This describes the convex hull
as the free sum of the two centered simplices. On this face
$$
                \tau(p)=\Psi(p)-\ln(d^3/N).                  \tag{7}
$$
All optimal latents use just the listed contacts, since
the feasible kernel certifies (7). The minimum number of labels is
$$
  |\{x:h_x>\min h\}|+|\{y:k_y>\min k\}|+1_{\{u+v<1\}}.
$$
Taking $s=u,t=v$ realizes this. When $u+v<1$ removing the central
atom forces at least one of $s,t$ to increase strictly, adding
at least one active label. Generic small centered perturbations
have unique minima on both sides and give $2N-1$.
Moreover $T(p)=\tau(p)$ on the face exactly at the listed
contacts, by connectedness and the [equality criterion](Equality.lean).
At $p^0$ the hard and soft optima therefore agree even though
there are nontrivial optimal stochastic decompositions.

## 5. An exact threshold for balanced designs

Take a finite set of $n\ge d$ points and a list of $b$ blocks
of size $d\ge2$, with every point in $r>0$ blocks and every
distinct pair together in the same number $\ell>0$ of blocks.
Repetitions are allowed. Use the uniform incidence law, with
$X$ a block index and $Y$ a point. Then
$$
              T=\tau\quad\Longleftrightarrow\quad n\le N .
              \tag{8}
$$
The criterion depends just on $n,d$. In the strict range $n<N$
the constant component is the only optimal component, up to
duplicating labels. At $n=N$ and $d>2$ there are optimal decompositions
using each point as a possible singled-out point.

In fact $\delta=\ell/r=(d-1)/(n-1)$, and $nr=bd$. The support
is connected. Its self-contact kernel is
$w=n^{2/3}A/(b^{1/3}d)$ on the incidence matrix. The exact test
is therefore
$$
 \sum_B\left(\sum_{y\in B}u_y^2\right)^3
          \le\frac{bd^3}{n^2}\left(\sum_y u_y^3\right)^2
                   \qquad (u\ge0).                         \tag{9}
$$
The two sides can be compared using the following local inequality
on $d$ coordinates:
$$
  \frac{d-1+\delta}{d^2}\left(\sum_i u_i^2\right)^3
   \le \delta\sum_i u_i^6+\sum_{i\ne j}u_i^3u_j^3.           \tag{10}
$$
At $\delta=1/d$ this is (3), and the slope on the right is
at least the slope on the left by the power mean inequality.
The slope is strictly larger on every nonconstant list.
Summing (10) over blocks gives (9) when $\delta\ge1/d$, since
$r\delta=\ell$ and $\ell d^2/(d-1+\delta)=bd^3/n^2$.
When $\delta>1/d$, equality can hold only for constant inputs.
This gives the uniqueness claim by the kernel equations.

For $\delta<1/d$ and $d>2$ set one $u$ to $a$ and all others to
one. Every block realizes equality at $\delta=1/d$, and those
containing the selected point have strictly larger right slope.
Thus summing gives a strict violation of (9). At $\delta=1/d$
the same tests give contacts. Each point has the same multiplicity
in the design, and averaging these contacts over the singled-out
point gives the uniform incidence law. Indeed the values at an
edge depend just on whether the selected point is the endpoint,
another point of the block or outside the block, with respective
counts $1,d-1,n-d$. This reasoning for the nonconstant tests
uses $d>2$. At $d=2$, $a=1$ and the two equality shapes coincide.
There is only the constant contact at $n=N=3$.

For $d=2$ and $\delta<1/2$ use $(t,1,\ldots,1)$ with $t$ close
to one. On a block containing the special point, the slack in
(10) at $\delta=1/2$ is of order $(t-1)^4$ by (3).
Its derivative in $\delta$ is
$t^6+1-(t^2+1)^3/4$ with a strictly positive quadratic leading
coefficient at one. Thus the slack is strictly negative on
every such block for fixed $\delta<1/2$ and sufficiently close
$t\ne1$. The others give equality. This completes the proof of
(8), using the [connected norm criterion](Hypercontractive.lean).

## 6. A barrier to uniform convergence on trees

Take the uniform incidence law $p^0$ on a projective plane and the
constant optimal latent. In the [independent-branch tree](Trees.md),
given either endpoint, its two children are independent uniform
neighbors. Distinct siblings determine their parent uniquely by
the incidence axioms. At each parent the probability of equal
siblings is $1/d$. Decoding from the leaves inward thus recovers
the central **pair** except on an event of probability at most
$$
                       \varepsilon_n=2(2^n-1)/d .
$$
This is just the union bound over the nonleaf vertices.
For $\varepsilon_n\le1/2$, Fano's inequality gives
$H(Z|D_n)\le h(\varepsilon_n)+\varepsilon_n\ln(Nd)$, with $h$
binary entropy. Since $|F(q)|\le H(q)$ for any joint law
by subadditivity and the marginal entropy bounds, the score is
$$
 \left|\mathcal E_n-2\ln d\right|\le
              h(\varepsilon_n)+\varepsilon_n\ln(Nd).
$$
But $\tau(p^0)=T(p^0)=\ln(N/d)$. Thus if $d$ grows along planes
and $2^n=o(d)$, the independent-branch score divided by the
optimum tends to **two**. The asymptotic rate parameter of
[Trees.md](Trees.md) at each fixed plane is just $2a/d^2$
by the singular values of $A/d$. This family separates a fast
asymptotic rate at each fixed source from a uniform estimate
over alphabets. It is not a lower bound of two on $C^*$, since
the constant hard code is itself optimal here.
