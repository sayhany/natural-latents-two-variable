# A comparison on one simplex and a test for larger alphabets

The results here are paper proofs. They give a dimension reduction for
the universal problem and local obstructions that can be checked at a
single row or column. Throughout $c>1$, logarithms are natural, and
zero-weight terms are omitted. The original latents may be measurable,
by [the finite reduction and its converse](Challenge.lean).

## 1. A dictionary game

Fix just the alphabet $Y$, of size $n$. A dictionary consists of label
priors $\pi_i$ and probability distributions $b_i$ on $Y$. For a row
law $r$ on $Y$ and a channel $l(i|y)$ write $\nu_i=\sum_y r_y l(i|y)$,
$r_i(y)=r_y l(i|y)/\nu_i$. The cost for this row is
$$
 J_{\pi,b}(r,l)=H(r)+I_l(i;Y)+D(\nu\Vert\pi)+2\sum_i\nu_i D(r_i\Vert b_i).
 \tag{1}
$$
Let $J^s,J^d$ minimize over all channels and deterministic channels,
respectively. If $C_{iy}=\pi_i^{1/3}b_i(y)^{2/3}$, then
$$
 \begin{aligned}
 J^s_C(r)&=-H(r)-3\max_{u\in\Delta}\sum_y r_y\log
          \sum_i u_i^{2/3}C_{iy},\\
 J^d_C(r)&=-H(r)-3\max_{u\in\Delta}\sum_y r_y\log
          \max_i u_i^{2/3}C_{iy}.
 \end{aligned}                                            \tag{2}
$$
Indeed (1) expands to
$-H(r)+2H(\nu)-3H(i|Y)-3\sum_{iy}r_y l(i|y)\log C_{iy}$.
Write $H(\nu)=\min_u\mathbb E_\nu[-\log u_i]$, then optimize in $l$
separately at each $y$. The dictionary matrices are exactly the positive
orthant of the mixed norm sphere
$\sum_i(\sum_y C_{iy}^{3/2})^2=1$, allowing zero entries.

Represent a source by the distribution $\mu$ of its rows
$r_x=p(Y\mid X=x)$, with masses $p_X(x)$. Set $m=\int r\,d\mu=p_Y$.
Then
$$
 \tau(p)=\inf_C\int J^s_C(r)\,d\mu-H(m),\qquad
 T(p)=\inf_D\int J^d_D(r)\,d\mu-H(m).                         \tag{3}
$$
The optimal dictionary for fixed assignments on the rows has the true
prior and true conditional distributions $Y|i$. Substituting shows (3)
by expansion of the three conditional informations. This also shows that
duplicating an observation with the same conditional law leaves **both**
optima unchanged. Duplicates supply no free randomness in this problem.
At an optimal hard dictionary the assignment on each positive row is
unique on its support. Otherwise change one row only, keeping the
dictionary fixed. Its surrogate cost is unchanged, but refitting strictly
improves the cost because the joint law of $(i,Y)$ changes.

There is a hard cardinality bound independent of $X$. For any two active
labels $i,j$, condition on their union and let $B$ be their binary
identity there. Merging cannot improve the score, hence
$$
 2H(B|X)+2H(B|Y)\le H(B).
$$
For a binary experiment,
$I(B;Y)\le\operatorname{TV}(b_i,b_j)H(B)$. To see this, split the laws
into common mass and disjoint residuals, and reveal the Bernoulli flag of
the residual (independent of $B$) as well as the outcome. Consequently
all active $b_i$ have pairwise TV distance at least $1/2$. The interiors
of $(2b_i+\Delta_Y)/3$ in the simplex are pairwise disjoint by this
distance bound. The volume comparison gives at most $3^{n-1}$ labels.
The same argument applies with $X,Y$ interchanged.

**Theorem (universal dictionary comparison).** The bound $T\le c\tau$
for all finite $X$ and this fixed $Y$ is equivalent to the following.
For each finite soft dictionary $C$ covering $Y$, there are a probability
measure $\omega$ on hard dictionaries of size at most $3^{n-1}$ and a
probability vector $m$ on $Y$ such that **simultaneously on the whole
simplex**,
$$
 \int J^d_D(r)\,d\omega(D) + (c-1)\sum_y r_y\log(1/m_y)
 \ \le\ c J^s_C(r) \qquad(r\in\Delta_Y).                       \tag{4}
$$
A dictionary covers $Y$ when every column has at least one positive entry.
For a test on $k$ rows one may use a mixture of at most $k+1$ hard
dictionaries. The measure in (4) is a mathematical certificate. An actual
code for a given finite source uses a single dictionary selected by averaging.

**Proof.** Integrate (4), use cross-entropy at least entropy, and apply (3).
To include unused symbols one may append tiny positive mass to a soft
dictionary and take a limit, or restrict to the used alphabet.

Conversely, fix $C$ and finitely many test rows. For each pair $D,m$ form
the vector of left sides of (4) for a point mass at $D$, subtracting the
right sides. For every probability vector on the test rows the infimum of
the corresponding weighted average is nonpositive by (3) and the assumed
bound. In taking this infimum we can restrict to strictly positive
dictionaries and $m$ by approximation. The closed convex hull of the
vectors plus the nonnegative orthant contains zero. Otherwise separation
gives a nonnegative normal (by the orthant), contradicting the weighted
inequality after normalization. Thus a finite convex mixture satisfies
the inequalities within arbitrary positive tolerance. Carathéodory allows
at most $k+1$ pairs. Replace $m$ by its arithmetic mixture, using
convexity of $-\log$. Compactness and lower semicontinuity allow tolerance
zero. In detail, all terms on the left are nonnegative. For fixed $r$,
$J^d_D(r)$ is the minimum of finitely many lower semicontinuous costs
in (1). Append zero-weight labels to use a single compact parameter
space. Limits of mixtures obey the inequalities by lower semicontinuity,
including for weak limits of measures. The closed sets specified by
individual test rows have the finite intersection property on the compact
space of pairs $(\omega,m)$. This proves the simultaneous assertion.

One can therefore search for a lower bound using finitely many points of
a single simplex and a fixed soft dictionary, even with an unlimited
opposite alphabet. This formulation is related to
[pointwise interpolation on a fixed rectangle](Interpolation.md). It
eliminates the entire alphabet $X$ from the universal quantifier.

## 2. A larger-alphabet obstruction

Suppose the comparison is universally valid for this $Y$ and has equality
at a full-support source $p$ with positive score. Fix any optimal soft
dictionary obtained from an optimal latent $V$, discarding null labels.
By contact positivity it is positive. Integrate (4) at $p$.
All inequalities used to prove sufficiency have to be equalities. Thus
$m=p_Y$, every row $r_x$ has equality in (4), and $\omega$ is concentrated
on optimal hard dictionaries. There are only finitely many such dictionaries
up to relabeling and unused labels, since they are fitted to partitions.
Write $\omega_g$ for their weights. The same weights must work at **all**
rows.

At a row $x$, use the mean-zero Hilbert space $L^2_0(Y|x)$. Define $K_x$
as the self-adjoint positive contraction
$$
 f(Y)\longmapsto\mathbb E[\,\mathbb E[f(Y)\mid V,x]\mid Y,x].
$$
Let $P_{g,x}$ project orthogonally onto functions of $g(x,Y)$ on this
space. A necessary condition is the matrix inequality
$$
 2\sum_g\omega_g P_{g,x}
     \succeq (1-c)I+6c K_x(I+2K_x)^{-1}.                        \tag{5}
$$
It can be imposed together with equality of the first derivatives in (4).
In particular
$$
 \lambda_{\max}(K_x)\le (c+1)/(4c-2).
$$
In directions on which no minimizing code splits the row the corresponding
quadratic-form bound in (5) is stronger. Interchanging the two alphabets
gives a test on the columns. The statement above requires the same weights
among rows. When using (4) separately in each orientation one should
allow different weights for columns.

To prove (5), perturb the row to $r_x(1+t f)$. Unique hard assignments
persist near $r_x$ by the finite strict inequalities. The second derivative
of the hard term in (2) is $\|f\|^2-2\|P_{g,x}f\|^2$, using the expansion
after (2). For the right side, lift the perturbation to a perturbation
of the joint row $(Y,V)|x$ by multiplying its probabilities by $1+t h$,
where $P h=f$ and $P$ denotes projection onto $Y$. Write $Q$ for projection
onto $V$ in the same mean-zero joint space. Such a perturbation is valid
for sufficiently small $|t|$. Keep this choice of channel as a trial
upper bound on $J^s_C$. There is equality at $t=0$. In joint variables
the nonlinear part of (1) is
$2H(r)+2H(\nu)-3H(Y,V)$. Its second derivative is
$$
 -2\|f\|^2+\langle h,(3I-2Q)h\rangle .
$$
Minimize subject to $P h=f$. Since $(3I-2Q)^{-1}=(I+2Q)/3$, the minimum
is
$$
 -2\|f\|^2+3\langle f,(I+2K_x)^{-1}f\rangle .
$$
For example take $h=(I+2Q)(I+2K_x)^{-1}f$, using the inclusion of row
functions into the joint space. Orthogonality in the positive quadratic
form proves minimality. Comparing second derivatives yields (5). This
proof requires no differentiation through a minimizing soft channel.

The inequality gives a search direction when a fixed-alphabet optimizer
lies below the universal optimum. Test the active partitions, their
first derivative equations, and the conditional posterior operators.
A failure certifies an improvement with more rows, even if the original
source was a strict maximum on its own alphabet.

## 3. When only one variable is binary

Here both optimizers need at most two labels, on **any** finite opposite
alphabet. This concerns distinct component laws for the soft optimizer
and used labels for the hard one.

For the hard case the TV packing argument above is strict at distance
$1/2$ for a two-point experiment. Indeed equality in the common-mass
flag argument would require the positive common mass to have disjoint
support from both positive residuals. The two residuals already occupy
the entire binary alphabet. Thus distinct active conditional probabilities
of $Y=1$ are more than $1/2$ apart.

For the soft case first take a connected support and an optimal kernel $w$.
For a nonnegative test vector in two dimensions with ratio of coordinates
$t^2:1$, the norm inequality is
$$
 (1+t^3)^2-\sum_x(w_{x0}t^2+w_{x1})^3
 = (1-A)t^6-3Bt^4+2t^3-3Dt^2+1-E\ \ge 0.                      \tag{6}
$$
Here $A,B,D,E$ are the sums of the four column monomials of degree three
in descending powers of column zero. Connectivity forces every contact
to use both active columns and all active rows. A contact corresponds to
a positive root and is determined by that root, by strict Hölder equality
in the other vector. Descartes' rule gives at most four positive roots
counted with multiplicity. Every positive root has even multiplicity, so
there are at most two distinct contacts. In particular the optimal
component measure is unique, because the mixture weights of two distinct
laws are forced. This extends the two-by-two contact count to a rectangular
matrix. If only one column is active the law is a product. A disconnected
support with two active columns is a union of two products on disjoint
vertices, with its two deterministic components forced by the zero-score
condition.

There is an explicit moment parametrization. If the roots are $t_1,t_2$,
put $s=t_1+t_2$, $b=t_1t_2$. The polynomial in (6) must be
$$
 s^{-3}(t^2-st+b)^2(t^2+2st+b)
 =s^{-3}[(t^2+b)^3-3s^2t^2(t^2+b)+2s^3t^3].
$$
To see this use the missing fifth and first powers to determine the
quadratic factor up to scale, and the cubic coefficient to determine
the scale. (A lower degree polynomial could not have two positive double
roots by the sign count.) Thus the four required moments are
$A=1-1/s^3$, $B=(s^2-b)/s^3$, $D=bB$, $E=1-b^3/s^3$.
Conversely these moments of nonnegative column vectors certify the
norm inequality and both contacts by the factorization. Input vectors
$(t_i^2,1)/(1+t_i^3)^{2/3}$ and their norming outputs give the contacts.

**Only a pair of thresholds is needed for the hard optimum.** Sort the
rows by $r=\Pr(Y=1|x)$. An optimal code, after relabeling, uses the low
label on a prefix, the high label on a suffix, and the identity $Y$ on
the intervening interval. Any of the three regions may be empty.
Indeed, holding an optimal dictionary fixed, assigning the whole row
to label $i$ costs, apart from a common term,
$$
 L_i(r)=-\log\pi_i-2(1-r)\log b_i(0)-2r\log b_i(1).
$$
Splitting it costs $2H(1-r,r)+(1-r)\min_i L_i(0)+r\min_i L_i(1)$ if
the minima are at different labels. If a common label wins at both ends,
a split cannot help. Otherwise call the endpoint winners low and high.
A split beats the low line precisely when
$2H(1-r,r)/r<L_{\rm low}(1)-L_{\rm high}(1)$, and similarly for the
high line with $1-r$ in the denominator. The first ratio decreases
strictly and the other increases strictly. This proves the threshold
description, since the two lines themselves change order only once.
Limits or direct evaluation cover zero dictionary entries and deterministic
rows. Unique assignment on the row support resolves ties. Prefix sums
therefore suffice to check the entire deterministic optimum in quadratic
time after sorting.

