# Infinite optimal faces on finite alphabets

This note gives a full-support $5\times5$ law for which every point on a
circle of distinct laws can occur in a finite optimal stochastic latent.
We describe the entire face of optimal components, prove that **exactly
five** are needed for the symmetric barycenter, and classify all such
five-term optimizers. More generally the minimum number of terms on this
face is a matrix rank. The second part describes the contact set under
independent products. These are paper results using the duality and notation
of [IndependentCopies.md](IndependentCopies.md).

## A finite pentagon

Let $\theta_j=2\pi j/5$, choose $1<\kappa<1/\cos(\pi/5)$, and form
a matrix $D$ with five rows
$$d_j=(1,\sqrt\kappa\cos\theta_j,\sqrt\kappa\sin\theta_j).$$
The Gram matrix $DD^\top$ is strictly positive entry by entry. Put
$$
 t=\sqrt{\kappa/(3\kappa-2)},\quad
 z_\phi=(t,\sqrt{1-t^2}\cos\phi,\sqrt{1-t^2}\sin\phi),\quad
 V=5[t^3+\tfrac32\kappa t(1-t^2)],\qquad w=DD^\top/V^{2/3}.
$$
Then $N(w)=1$ and **all contacts** are the probability laws
$$
 a_\phi=Dz_\phi/V^{1/3},\qquad
 q_\phi(x,y)=w_{xy}a_\phi(x)^2a_\phi(y)^2, \qquad 0\le\phi<2\pi .
 \tag{1}
$$

Indeed Cauchy–Schwarz and duality give
$N(DD^\top)=\|D^\top\|_{3/2\to2}^2=\|D\|_{2\to3}^2$.
A maximizing vector $u$ for $D^\top$ can be chosen nonnegative by
entrywise positivity of the Gram matrix. The corresponding unit maximizer
$z=D^\top u/\|D^\top u\|_2$ has $Dz>0$ and positive first coordinate
$r$. Hence
$$
 \|Dz\|_3^3=\sum_j(d_j\cdot z)^3
     =5[r^3+\tfrac32\kappa r(1-r^2)]
$$
by vanishing of the first three discrete Fourier modes of the regular
pentagon. The right side on $0\le r\le1$ has a unique maximum at $r=t$.
Every $z_\phi$ realizes it, since
$\kappa(1-t^2)/t^2=2(\kappa-1)<1$ ensures all entries of $Dz_\phi$
are positive. This proves the norm assertion.

At a nonnegative maximizing pair $u,v$ of unit $\ell^{3/2}$ vectors for
$w$, equality in Cauchy–Schwarz forces $D^\top u=D^\top v$. Equality in
Hölder then gives $u=v=a_\phi^2$ entrywise for the corresponding $z_\phi$.
Conversely each such vector is maximizing. Its norming equations are
$w a_\phi^2=a_\phi$. Thus (1) has marginals $a_\phi^3$ and total mass
one. This gives the stated exhaustive description by the contact equations.

## The whole face and optimal cardinalities

For any probability mixture $\mu$ of these components, denote its
barycenter by $p$ and let $m_r=\int e^{ir\phi}\,d\mu(\phi)$.
The matrix $p/w$ (entrywise division) determines exactly the moments
$m_r$ for $|r|\le4$. In fact $a_\phi(j)^2$ has an expansion
$$
 a_\phi(j)^2=\sum_{r=-2}^2 c_r e^{ir(\theta_j-\phi)}
$$
with every $c_r$ nonzero, by squaring a positive constant plus a nonzero
cosine. The two-dimensional discrete Fourier transform of $p/w$ therefore
has entries $c_rc_s m_{-r-s}$ with the normalized transform convention.
The five frequencies for each coordinate are distinct modulo five.
These identities apply to all measures including finite ones. The convex
hull in finite dimensions is compact, so every such $p$ has finite
representations.

Every representing measure with finite support gives a stochastic
optimizer by contact duality. Conversely every optimizer, after deleting
zero weights, consists of contacts of this same $w$. The exposed face is
therefore an affine copy of the trigonometric moment body of order four.
The minimum number of active components equals
$$
 \operatorname{rank} Q,\qquad Q_{ij}=m_{j-i},\quad 0\le i,j\le4.
$$
Indeed $Q$ is the Gram matrix of $1,\xi,\ldots,\xi^4$ in $L^2(\mu)$,
where $\xi=e^{i\phi}$. Each atom contributes rank one. Conversely on
their span the isometry taking the first four monomials to the last four
extends to a unitary by completing orthonormal bases. By its spectral
decomposition, the spectral measure of the constant vector has the
required moments and uses at most $\operatorname{rank}Q$ atoms. In the
singular case a nonzero polynomial of degree at most four vanishes on every
representing support. The weights at its circle roots are uniquely determined
by Vandermonde inversion. In the nonsingular case the isometry has
one-dimensional complements and admits a circle of distinct unitary
extensions. Different extensions give different spectral measures since
the monomials span and hence the vector is cyclic. Equivalently, the
entries of the unitary in their Gram basis are determined by the spectral
measure.

In particular let
$$
 p=\tfrac15\sum_{j=0}^4 q_{\theta_j}.
$$
Its first four moments vanish and $Q=I_5$. Every rotated regular pentagon
with equal weights represents the **same** $p$. These are all minimal
representations. For a five-atom representation the weighted square
Vandermonde matrix is unitary. Column norms force weights $1/5$ and
orthogonality makes every quotient of two distinct nodes a nontrivial
fifth root of unity. Thus every individual $q_\phi$ occurs with weight
$1/5$ in some optimizer. Since the source has full support and no one-term
optimizer, $T(p)>\tau(p)$ by the equality criterion. There are infinitely
many optimal components even on a fixed finite alphabet. Enumerating
isolated solutions of the contact equations would miss this entire example.

## Product rigidity

For two connected sources with optimal kernels $w_1,w_2$, every contact of
$w_1\otimes w_2$ is a product of contacts. The converse is immediate.
To prove the forward implication use nonnegative unit maximizing vectors
$u_{xx'},v_{yy'}$ of exponent $3/2$, and set $A_x=\|u_{x,\cdot}\|_{3/2}$
and $B_y=\|v_{y,\cdot}\|_{3/2}$. Remove unused vertices. We have
$$
 1=\sum_{x,y}w_1(x,y)
 \langle u_{x,\cdot},w_2 v_{y,\cdot}\rangle
 \le\sum_{x,y}w_1(x,y) A_x B_y\le1 .
$$
Thus $A,B$ maximize for $w_1$ and have positive coordinates by connectivity.
For every edge the normalized slices form a maximizing pair for $w_2$.
Fixing one member of a maximizing pair uniquely determines the other,
by strict Hölder equality. Moving along edges makes all normalized row
slices equal, and likewise for columns. This proves factorization of
both vectors and then of the contact law. Connectedness of the first
support suffices for the proof.

Consequently every optimal ensemble of a product is a probability measure
on tuples of contact laws with the specified product barycenter.
If both individual laws have unique optimal component measures, so does
their product. Indeed the marginal measures are forced first. Their
distinct atoms are linearly independent, since a dependence would allow
a small signed perturbation of the positive weights preserving the
barycenter and total mass. Tensor products of the two independent families
are independent. Thus the joint measure is the product measure.
In particular the familiar binary sources requiring two optimal components
require exactly $2^n$ for $n$ copies, with no extra optimizers.

For the symmetric pentagon example the moments with every frequency in
$\{-4,\ldots,4\}^n$ are forced by the product Fourier inversion above.
The Gram matrix of the $5^n$ monomials with each degree from zero to
four is the identity. Hence at least $5^n$ components are needed and
independent rotated pentagons attain the bound. Mixtures can also be
dependent. For two copies, choose a uniform pentagon on the first
coordinate, then a uniform pentagon rotated by an angle depending on the
first coordinate for the second. Every conditional second barycenter is
$p$, as required.

