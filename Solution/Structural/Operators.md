# Positive contractions, the sum versus maximum and composition

All the results below are paper proofs. We work directly with
nonnegative matrices acting between unweighted finite $\ell^p$
spaces. The input law does **not** occur in the defining constraints
on these matrices.

## 1. A factorization lemma

Fix $a>0$, $b=(a+1)/a$, $b'=a+1$. A nonnegative rectangular
matrix $A$ is a contraction $\ell^b\to\ell^b$ if and only if
$$
           A_{ix}\le q_{ix}^{1/b'} u_{xi}^{1/b}                \tag{1}
$$
where each $q_{i\cdot}$ and each $u_{x\cdot}$ is a probability
vector (alphabets are nonempty). Indeed Hölder in each output
row gives $(Ah)_i^b\le\sum_x u_{xi}h_x^b$ for $h\ge0$.
Conversely, for a strictly positive matrix of norm one take a
nonnegative maximizing unit vector $h$. It is strictly positive
since the norm constraint has zero first derivative into a missing
coordinate and the objective increases there. Lagrange multipliers
give $A^\top(Ah)^{b-1}=h^{b-1}$. Take
$$
         q_{ix}=\frac{A_{ix}h_x}{(Ah)_i},\qquad
         u_{xi}=\frac{A_{ix}(Ah)_i^{b-1}}{h_x^{b-1}} .
$$
The general case follows by scaling, positive approximation and
compactness in fixed dimensions.

Let $\mathcal K$ be the nonnegative rectangular $\ell^2$ contractions
on a fixed pair of alphabets. For a probability law $p$ on this
pair, write $\Psi=H(X|Y)+H(Y|X)$. Then
$$
      \max_{K\in\mathcal K}\mathbb E_p\ln K_{XY}=-\Psi/2 .      \tag{2}
$$
This follows from (1) at $a=1$ and Gibbs' inequality. Equality
holds at the normalized joint matrix $P_{xy}=p_{xy}/\sqrt{p_xp_y}$
on used letters, with zero elsewhere. For any nonnegative $W\ne0$
one also has
$$
       \ln\|W\|_{2\to2}=\max_p [\mathbb E_p\ln W_{XY}+\Psi/2].
                                                                    \tag{3}
$$
The upper bound follows by rescaling in (2). For equality take
nonnegative maximizing unit singular vectors $f,g$, normalized
so $Wg=\|W\| f$ and $W^\top f=\|W\|g$, then
$p_{xy}=f_x W_{xy}g_y/\|W\|$ has marginals $f^2,g^2$.

## 2. Two exact optimization formulas

Let $a\ge1$. For arbitrary nonnegative $\ell^b$ contractions
$A:X\to I$, $B:Y\to I$ with a common finite output alphabet
define the two kernels
$$
 \begin{aligned}
 S_{xy}(A,B)&=\left(\sum_i(A_{ix}B_{iy})^{b/2}\right)^a,\\
 D_{xy}(A,B)&=\max_i(A_{ix}B_{iy})^{b'/2}.
 \end{aligned}                                                \tag{4}
$$
Let $f_a,t_a$ be the stochastic and deterministic minima of
$M+(a-1)B_{\rm info}/2$, where $M=I(X;Y|V)$,
$B_{\rm info}=I(V;X|Y)+I(V;Y|X)$. Then
$$
 \boxed{\quad
 f_a(p)=\min_{A,B} \mathbb E_p\ln(P/S(A,B)),\qquad
 t_a(p)=\min_{A,B} \mathbb E_p\ln(P/D(A,B)).
 \quad}                                                       \tag{5}
$$
In particular $f_3=\tau,\ t_3=T$, and $b=4/3$ in the original
problem. There is no requirement that $A,B$ have the same
maximizing vector or even the same norm.

To prove this, fix a cell and write $r$ for its posterior
distribution on $I$. The log of $S$ is the maximum of
$$
      aH(r)+\frac{a+1}{2}\sum_i r_i\ln(A_{ix}B_{iy})
$$
and for $D$ the maximization is restricted to point masses.
Inserting (1) and fitting $q,u$ separately on both sides,
the optimal log means for fixed posteriors are
$$
 aH(V|X,Y)-\tfrac12[H(X|V)+H(Y|V)]
            -\tfrac a2[H(V|X)+H(V|Y)] .
$$
All the fits are simultaneous since the four conditional laws
are unconstrained in (1). Subtract this expression from $-\Psi/2$
to obtain (5) by the chain rule. Attainment in (5) follows from
finite latent reduction, with at most $|\operatorname{supp} p|$
labels, and the deterministic assertion also follows by direct
enumeration. For the original problem this uses Lorell's reduction
including arbitrary measurable latents.

For every $a\ge1$, both kernels in (4) are $\ell^2$ contractions
by (3) and nonnegative error. A quantitative direct proof is also
instructive. Use the two factorizations (1), writing $q,u$ on
$X$ and $h,v$ on $Y$. Hölder gives
$$
  D_{xy}\le S_{xy}\le
    \sqrt{\sum_i q_{ix}v_{yi}\sum_j h_{jy}u_{xj}}\,
       \left(\sum_i\sqrt{u_{xi}v_{yi}}\right)^{a-1}.            \tag{6}
$$
For $S^{1/a}$ use weights $1/(2a),1/(2a),1-1/a$ on
$q_{ix}v_{yi},h_{iy}u_{xi},\sqrt{u_{xi}v_{yi}}$. The radical
in (6) is a contraction by (1). If (1) is tight entrywise
and the three sums are positive, let $r_i\propto(A_{ix}B_{iy})^{b/2}$.
The log of the radical divided by $S$ equals
$$
 \tfrac12 D_{\rm KL}(r\Vert q_x v_y/\langle q_x,v_y\rangle)
 +\tfrac12 D_{\rm KL}(r\Vert h_y u_x/\langle h_y,u_x\rangle)
 +\tfrac{a-1}{2}\left[D_{\rm KL}(r\Vert u_x)+D_{\rm KL}(r\Vert v_y)\right].
$$
This is the weighted log-sum identity. When $a$ is integral the map
$$
         K_{(i_1,\ldots,i_a),x}=\prod_{j=1}^a A_{i_jx}^{b/2}
$$
is itself an $\ell^2$ contraction since $K^\top K=S(A,A)$.
For $a=3$ the soft kernel is the inner product of two such
tensor-cube lifts.

## 3. A spectral-norm version of the constant problem

For this section let $a=3$. For every $c>1$ the universal
inequality $T\le c\tau$ is **equivalent** to the following matrix
statement:

For every pair of nonnegative $\ell^{4/3}$ contractions $A,B$
as in (4) there are finitely many such pairs $(A_j,B_j)$ and
probability weights $\lambda_j$ such that, entrywise powers understood,
$$
      \left\|\left(
      \frac{S(A,B)^c}{\prod_j D(A_j,B_j)^{\lambda_j}}
      \right)^{1/(c-1)}\right\|_{2\to2}\le1 .                 \tag{7}
$$
Entries with zero numerator are set to zero. At most
$|\operatorname{supp} S|$ pairs suffice for nonzero $S$.

Sufficiency follows directly by taking log means in (7) and using
(2) and (5). For necessity fix $S\ne0$ and maximize
$$
       c\mathbb E_p\ln S+(c-1)\Psi(p)/2
              -\max_{A',B'} \mathbb E_p\ln D(A',B')           \tag{8}
$$
over laws supported on $S$. By (5) the maximum is nonpositive.
Moreover the last maximum is a maximum of finitely many convex
continuous functions $h_g$, one per hard partition, given by
$$
 h_g=-\tfrac12[H(X|g)+H(Y|g)]-\tfrac32[H(g|X)+H(g|Y)] .
$$
On each face of the simplex its differential tangent to that
face is given by the vector $\ln D^g_{xy}$ with fitted conditional
laws in the assigned entries of (4). This follows by differentiating
conditional entropies. At an active $g$ the assigned entries equal
the maxima on all used cells by (5).

For completeness restrict to a connected component of the support
of $S$. Any maximizer of (8) on that component is strictly positive
on its edges. Otherwise there is an unused edge touching a used
vertex. Adding mass $\epsilon$ to it gains at least
$\epsilon\ln(1/\epsilon)$ to leading order in $\Psi$ because
at most one marginal gains a new letter. By convexity the last
maximum increases by at most $O(\epsilon)$. This contradicts
optimality. On the interior the differential of $\Psi/2$ in
tangent directions is $-\ln P$. At a maximum of a minimum of
finitely many differentiable functions the projected gradients
of the active functions have zero in their convex hull, by
linear separation. As in [Interpolation](Interpolation.md),
Carathéodory gives a convex combination of at most the number
of edges, with
$$
 c\ln S-(c-1)\ln P-\sum_j\lambda_j\ln D^j
                   =\text{constant}\le0 .
$$
The sign follows by averaging at the maximizing law. This proves
(7) on that component. Combine component solutions by block sums
with disjoint labels, using product mixing probabilities. Equivalently
take a common refinement of the lists of weights as partitions
of $[0,1]$ in order, giving no more than the sum of the component
list lengths. Block sums of contractions are contractions. This
also handles unused letters and proves (7).

This spectral version eliminates the three auxiliary probability
laws of $\mathcal E$ in [Interpolation](Interpolation.md).
Maximizing (8) within one connected component gives a unique
law, since equality in concavity of both conditional entropies
on two positive laws forces their density ratio to be a common
function of both coordinates.


## 4. A rounding theorem by composition

For **any** posterior channel $r_z$ from $Z$ to $I$ define
$$
 J_a(r)=\min_{L}\mathbb E[-(a+1)\ln\|L r_Z^{1/b}\|_\infty]
$$
where $L$ is a nonnegative $\ell^b$ contraction with arbitrary
finite output. It is enough to keep at most one winner for
each $z$, which ensures attainment. The quantity is nonnegative
by contractivity. There is an exact softening of the deterministic
bottleneck of [Bottleneck](Bottleneck.md):
$$
 \boxed{\displaystyle J_a(r)=
 \min_{G=g(Z),\,s_Z}\left[I(\tilde V;Z|G)+aH(G|\tilde V)
    +a\mathbb E D_{\rm KL}(s_Z\Vert r_Z)\right],}              \tag{9}
$$
where $\tilde V|Z=z$ has law $s_z$. To check this, for fixed $L$
and chosen winner $g$ apply the log-sum formula to its row in
$Lr^{1/b}$ with auxiliary posterior $s$. Substituting (1), the
terms depending on the fitted $L$ give $H(\tilde V|G)+aH(G|\tilde V)$.
The remaining terms give $-H(\tilde V|Z)+a\mathbb E D(s_Z\Vert r_Z)$.
This proves (9). In particular $J_a(r)\le D_a$ in the bottleneck
notation by keeping $s=r$.

Take $r_z$ now to be the posterior at an optimizer of (5), so that
$r_i(z)=(A_{ix}B_{iy})^{b/2}/S_{xy}^{1/a}$. Then the same
contraction $L$ can be used on **both sides**. Cauchy–Schwarz gives
$$
 (LA)_{gx}(LB)_{gy}\ge \left(\sum_i L_{gi}\sqrt{A_{ix}B_{iy}}\right)^2
            = S_{xy}^{2/(a+1)}\left[(Lr_z^{1/b})_g\right]^2.
$$
Thus
$$
               t_a\le f_a+J_a(r).                            \tag{10}
$$
This argument also gives a more general trial inequality with
$\mathbb E_p\ln(P/S)$ in place of $f_a$, and the corresponding
Gibbs posterior for those particular $A,B$. For an arbitrary
starting latent its original posterior need not be the fitted
Gibbs posterior.

For $a=3$, an optimal $L$ produces an explicit code by choosing
a largest coordinate of $Lr_z^{3/4}$. One can use the largest
coordinate of $(LA)_{\cdot x}(LB)_{\cdot y}$ instead, with the
same guarantee. A simple case is a partition of the old labels
into groups $C$. Take one row per group, supported there with
entries $q_{Ci}^{1/4}$ for a probability vector $q_C$ on $C$.
This is contractive by (1). The score penalty per cell assigned
to $C$ is at most
$$
   -3\ln r_z(C)+D_{3/4}\big(r_z(\cdot|C)\Vert q_C\big).
$$
In particular the penalty does not involve the number of
posterior labels inside a group.

There is a useful alternative expression for (10). Set
$w_z=r_z^{1/b}$, unit vectors in $\ell^b$. Then $J_a$ asks
for a single positive contractive operator sending each $w_z$
close to a coordinate vector, in mean negative log maximum.
Equivalently it asks for a family of nonnegative dual vectors
$\ell_j$ with $\sum_j\langle\ell_j,w\rangle^b\le1$ for all
nonnegative unit $w$, making the largest response to each data
vector high. This relaxation loses the extra gain from unequal
vectors in the Cauchy–Schwarz step. In view of (2) of
[Bottleneck](Bottleneck.md), any dimension-free comparison
$J_3\le C\, I(V';Z|V)$ for these posteriors would imply
$C^*\le1+C$. The two constants need not coincide.

## 5. The general bottleneck is also a contraction problem

For the finite channel $r_z$ of Section 4, the two bottlenecks
$R_a,D_a$ of [Bottleneck](Bottleneck.md) are minima, over the
same contractions $L$, of
$$
  \mathbb E[-H(r_Z)-(a+1)\ln\|v_L(r_Z)\|_d],\qquad
  v_L(r)_j=\exp\left(\sum_i r_i\ln L_{ji}\right) .
$$
Use $d=b$ for $R_a$ and $d=\infty$ for $D_a$. This follows
by the same log-sum argument as in Section 2. At fixed posterior
of $U$ given $Z$, fitting (1) gives
$-H(V|Z)+H(V|U)+aH(U|V)-aH(U|Z)$, exactly the required score
for $U-Z-V$. For $D_a$ use only point-mass posteriors.

The replication increment itself is a square-matrix version:
$$
 \alpha=\min_{W\in\mathcal K}
 \mathbb E\left[-H(r_Z)-\sum_{i,j}r_Z(i)r_Z(j)\ln W_{ij}\right].
$$
Apply (2) to the exchangeable pair $V,V'$ given by independent
draws from $r_Z$ given $Z$. The optimal normalized joint matrix
is symmetric positive semidefinite, its unnormalized numerator
being a mixture of $r_z r_z^\top$.

