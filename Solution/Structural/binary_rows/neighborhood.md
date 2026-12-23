# An explicit neighborhood in the soft parameters

Use the notation and the interval-verified center from [README](README.md).
This supplies a uniform version of the local result. The only restriction on
the row law is through its **fitted** parameters. It can be arbitrarily
far from the candidate in the space of probability measures.

**Theorem (computer-assisted).** If
$$
   \|C-C_*\|_\infty\le10^{-5},\qquad |m-m_*|\le0.0000181 ,
$$
then $T(\mu)\le c\tau_C(\mu)$, with equality only for the displayed
candidate $\mu_*, C_*$. For a fitted optimum the second inequality
follows from the first. Indeed $m=(1-\pi)f+\pi(1-g)$, and the change
in this expression is at most
$(1+|1-f_*-g_*|)10^{-5}$. The first inequality holds, for example,
within $0.000009999$ in sup norm of $(467394845,103723998,96218031)/10^9$.

Here is a verification in addition to the calculations at the center.
Run [prove.py](prove.py) and then [neighborhood.py](neighborhood.py)
with the same Python and python-flint as in the README.

## Secants to the constrained curve

Let $X=(m,l,R,w_l,w_r,a,b)$, and $F$ the six constraint residuals in
the order of Section 5. Write $Z$ for the derivative at the center in
the last six coordinates. Let $d=(1,d')$ be the tangent there,
$DF\,d=0$, and $e=-Z^{-1}D^2F[d,d]/2$. With $\delta=m-m_*$ there
is a solution of the form
$$
 X=X_*+d\delta+(0,z),\qquad |z|_\infty\le35\delta^2.             \tag{11}
$$
For $\delta\ne0$ use the map $z\mapsto z-PF(X)$ with $P$ the
rounded inverse of the midpoint of the enclosure of $Z$. Its Lipschitz
constant is below $0.007$ on the box. Its image of the origin divided
by $\delta^2$ is bounded using the exact leading term $PZe$, the
order-three Taylor coefficient along $d$, and the order-four
coefficient evaluated over the segment. Adding 35 times the Lipschitz
bound still gives less than 31. This proves the contraction claim.
For the derivative estimate the displacement of $X$ is $\delta y$
where $y=(1,d'+\xi)$, $|\xi|_\infty\le 35(0.0000181)$. Expand the
constraint derivative along $y$ to order three and again use the
fourth coefficient on the segment for the remainder. In particular
the derivative in the six solved coordinates stays invertible.

Use the *fixed* multipliers $\lambda$ from the stationary system
for $U$, and put
$$
 L=(1/2+c)h(m)-c\int J_C\,d\mu_X-c h(m_*)\lambda^\top F(X).
$$
Here the integral off the constraint surface is the unnormalized
sum of the two atoms and the density integral. Thus
$L=-ch(m)(U-U_*)-ch(m_*)\lambda^\top F$ identically,
so $L$ and its gradient vanish at the center. For each possible
$y$ restrict its Hessian to the four columns $(y,0)$ and the
three unit changes in $C$. It is **negative definite along the
entire straight segment** in (11), including the simultaneous change
in $C$. The test starts with the restricted Hessian at the center.
It adds enclosures of the four derivatives times the displacement
intervals. The code takes these derivatives by propagating first-order
series through the Hessian operations. For the Schur complement it
uses $\ln t$ in (1), so the negative second derivative multiplied by
$M^2$ is $\sum_{i<j}(i-j)^2 M_i M_j t^{i+j}$. This avoids cancellation.
The integrals at the center use the original Taylor quadrature.
All derivative ranges for the perturbations here and in (11) only
need interval bounds on eight equal panels after rescaling to $[0,1]$.

For a symmetric midpoint matrix $B$ the checker proves $-B$ positive
definite by leading principal minors. With a point preconditioner
$A$, both $\|I-AB\|_\infty$ and $\|I-AH\|_\infty$ are below one for
every possible restricted Hessian $H$. The whole segment from $B$ to
$H$ is nonsingular by convexity of this norm. The actual Hessians are
symmetric and so have the same inertia as $B$. Integrating the
second derivative gives $L<0$ at the point of (11) unless the
displacement vanishes. This argument avoids bounding a second
derivative of the implicit curve across the neighborhood.

## Uniform dual on the full row simplex

The last step checks all strict inequalities of Section 3 of the README
throughout (11). The Taylor arithmetic in [taylor.py](taylor.py)
uses the four changes in $m,C$ divided by their maximum magnitudes
as variables of weight one. The six residuals $z_i$ in (11), divided
by $35(0.0000181)^2$, have weight two. All variables have absolute
value at most one. Each expression carries an interval constant,
a polynomial with interval coefficients of weighted degree at most
two, and a uniform absolute error. In multiplication discard the
higher weights into that error using the triangle inequality. In the
inverse, log and fractional power use the series at the constant term
with relative increment of magnitude $\le r<1$. Each normalized
coefficient after the quadratic is bounded in absolute value by one,
so the added error before rescaling is $r^3/(1-r)$. At an implicit
root use polynomial Newton steps merely to propose a trial. Certify
the trial by dividing a fresh residual bound by a lower bound on the
polynomial derivative on the hull of the trial and the original
enclosure of the true root. The 36 margins include the signs of the
coefficients in (7), with minimum margin greater than $0.000016$.

As a result the mixture from Section 3 is feasible. It is enough
that its fitted assignments have score $h(m)/2$ at $\mu_X$.
This follows from (3) and (4) and the signs specifying their
choices on the support. There is no need to test optimality of these
hard assignments for the perturbed $\mu_X$. By the affine comparison,
every row law of mean $m$ satisfies $T(\mu)-c\tau_C(\mu)\le L(X,C)$
at this constrained point. In the zero-displacement case the
uniqueness argument of (8) applies.

