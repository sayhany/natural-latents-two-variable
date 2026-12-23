# How the finite-row optimum approaches the sharp constant

Write $c_n$ for the supremum of the original ratio with at most
$n$ rows and two columns. With the constants and functions of
[README](README.md) evaluated at the [sharp model](comparison.md), let
$$
  A=w_r R,\qquad B=m_*-w_l l,\qquad \tau_*=\frac{h(m_*)}{2c},
  \qquad \phi=\phi_{m_*}.
$$
**Theorem.** The first two orders of the loss are determined by
one scalar integral:
$$
\begin{aligned}
  c-c_n &= \frac{\mathcal A}{(n-2)^2}+O(n^{-4}),\\
  \mathcal A
  &=\frac1{24\tau_*}\left\{
       \int_A^B
       [W''(\phi'(q))\phi''(q)^2]^{1/3}\,dq\right\}^{3},\\
  2.6882533244648523\cdot10^{-8}&<\mathcal A
                    <2.6882533244648524\cdot10^{-8}.
\end{aligned}                                                    \tag{14}
$$
Also, up to binary symmetry, a finite source with ratio $u$ sufficiently
close to $c$ satisfies
$$
   W_1(\mu,\mu_*)+\|C-C_*\|+|m-m_*|=O(\sqrt{c-u})               \tag{15}
$$
for its fitted optimum. Here $W_1$ is the Wasserstein distance on
the ordinary probability interval. In particular there is no loss of
compactness at zero error for sequences approaching this supremum.

The proof below uses the global comparison, including the verified
strict tests at the stationary point. The integral alone is evaluated
by [asymptotic.py](asymptotic.py). This result is outside Lean.

## 1. Regret and stability

By [comparison.md](comparison.md), sufficiently high ratios force the
local box up to relabeling. Use the notation of the local family at
the fitted mean $m$, and the mixture in Section 3 of the README at
$(m,C)$. For formulas away from the center the fee endpoints $A,B$,
the function $\phi$, and $W$ vary accordingly. Put
$\eta=|m-m_*|+\|C-C_*\|$. The comparison in
[neighborhood.md](neighborhood.md) gives a uniform positive $\beta$
such that, writing $\delta=c-u$,
$$
 \tau\delta=c\tau-T\ \ge\
 \beta\eta^2+\int\operatorname{gap}(r)\,d\mu(r)
 +\int \left(\int J_D^d\,d\mu-h(m)-T\right)\,d\omega(D).       \tag{16}
$$
Here gap is the nonnegative difference in (6) of the README.
In fact, with the exact value $-L$ on the constrained surface in
place of $\beta\eta^2$, this is an identity by affine integration.
The uniform quadratic bound follows from compactness and the
verified negative Hessian on all the required straight segments.
Each term in (16) is nonnegative. As $\tau\le\ln 2$, we obtain
$\eta=O(\sqrt\delta)$.

For an active suffix dictionary at price $z=\phi'(q)$, choose a row
minimizer, taking the high label on the $Y=1$ cells with $e(r)<z$.
Either choice on a tie is valid. Let $P(q)$ be the $Y=1$ mass
selected. The regret in (16) at this dictionary is at least
$$
  D_\phi(P(q),q)=\phi(P(q))-\phi(q)-\phi'(q)(P(q)-q).          \tag{17}
$$
Indeed refit to the selected mass. The fitted cost changes the
tangent to $\phi$ into $\phi$ itself in the gain. This proves (17)
including endpoints by continuity. Since $\phi''$ is bounded below
by a positive constant, this controls $(P(q)-q)^2$. The dual
measure in the $q$ coordinate has density
$w(q)=W''(\phi'(q))\phi''(q)$ and strictly positive endpoint atoms.
These quantities are uniformly bounded below in a sufficiently small
neighborhood, by the strict tests and compactness.

For clarity we prove (15) using the **fixed** dual at the center.
By (12) and smoothness, $c\tau_{C_*}-T=O(\delta)$.
The affine term in that comparison contributes the nonnegative
$(c-1)D(m\Vert m_*)$ by (10) in the README. Thus both integrated
regrets in (16), now at the center, are $O(\delta)$. When the
mean is changed the gain formula (17) need not use the same
$\phi$. We only need the drop in the prior log cost upon refitting
the suffix, which is at least $2(P(q)-q)^2$ by Pinsker. Therefore
$$
 \int_a^b
   \left|\int_{r>t} r\,d(\mu-\mu_*)(r)\right|\,dt
        = O(\sqrt\delta).
$$
This uses the smooth change of variables $q=P_{m_*}(t)$ whose
derivative is bounded away from zero on the interval.

The gap is at least a positive constant times the squared distance
to $\{l,R\}\cup[a,b]$. At the atoms this follows from strict local
curvature. Just outside the interval the gap grows linearly by
the positive endpoint weights. Elsewhere use compactness and strict
inequality. Thus projection to this set changes the row by
$O(\sqrt\delta)$ in mean. It also changes the last tail estimate
by at most that order, since for $a<t<b$ projection does not
change which side of $t$ the row lies on. The projected mass at
$R$ differs from $w_r$ by $O(\sqrt\delta)$. Indeed refitting the
prior of the active high-atom dictionary gives this estimate for
its actual high-label probability by Pinsker. Its assignments are
strictly the high label on a neighborhood of $R$ and strictly the
low label on neighborhoods of the other support points. Off these
neighborhoods the mass is $O(\delta)$ by the gap.

Now take any 1-Lipschitz test function and subtract the line
through its values at $l,a$. This costs $O(\sqrt\delta)$ in the
comparison of expectations by the mean bound. The resulting function
vanishes at $l,a$. On $[a,b]$ divide it by $r$ and extend the result
constantly above $b$. Its Lipschitz constant is uniformly bounded.
Integrate its derivative against the weighted tails and use the
projected mass estimate to correct the value at $R$. This proves
the test-function estimate uniformly, hence (15).

## 2. An interval quantization bound

In this section the parameters may vary close to the center.
For $\delta$ small, (16) and (17) force a row strictly above $b$
and a row strictly below $a$. To see this choose at $b$ to exclude
any tie and at $a$ to include any tie. The two suffix masses
must be close to $A>0$ and $B<m$, respectively. Thus on the
interior of the price interval $P$ has at most $k=n-2$ jumps.
Use the endpoint tie choices consistent with the one-sided
limits. Its successive levels, clipped to $[A,B]$, are
$q_0\le\cdots\le q_k$ with repetitions allowed. Clipping only
decreases the divergence (17).

Define
$$
   F(t)=\int_A^t (w(q)\phi''(q))^{1/3}\,dq,\qquad S_0=F(B).
$$
All first derivatives used below and finitely many higher ones
are uniformly bounded on these compact intervals. In particular
$F'$ is bounded above and away from zero. For $A\le s<t\le B$
and $z=F(t)-F(s)$ we have
$$
 \int_s^t w(q)\min\{D_\phi(s,q),D_\phi(t,q)\}\,dq
      = z^3/24+O(z^5),                                         \tag{18}
$$
and this integral is bounded below by a fixed positive multiple
of $z^3$. For the latter use the lower bounds on $w,\phi''$.
For (18), the actual switch is given by
$\phi'(q)=(\phi(t)-\phi(s))/(t-s)$, within $O((t-s)^2)$ of
the midpoint. Moving the switch to the midpoint costs
$O((t-s)^5)$ since the difference of divergences has derivative
bounded by $O(t-s)$. Expand at the midpoint on the two halves.
The total degree-three terms of the weighted divergence integrate
to zero by reflection. The quadratic term
$w\phi''\min((q-s)^2,(q-t)^2)/2$, with coefficient taken at the
midpoint, contributes $w\phi''(t-s)^3/24$. This proves (18) by
the midpoint expansion for $F(t)-F(s)$.

For $q$ in a gap between consecutive levels no other level beats
the nearer of the two in divergence. Use (18) with $a_0=S_0/k$.
Each gap contributes at least
$$
       (3a_0^2 z-2a_0^3)/24-O(a_0^5).
$$
For $z\le2a_0$ use the cubic tangent and the error in (18).
For $2a_0<z$ sufficiently small the excess
$(z-a_0)^2(z+2a_0)$ absorbs the fifth-order error. For the
remaining gaps use the positive cubic lower bound and take $k$
large. Let $D_0=q_0-A+B-q_k$. Summing the tangent bounds gives
$S_0^3/(24 k^2)-O(D_0/k^2)-O(k^{-4})$. The two positive endpoint
masses contribute at least a fixed positive multiple of $D_0^2$.
Completing the square yields, uniformly,
$$
     \tau\delta\ \ge \ \beta\eta^2+S_0^3/(24k^2)-O(k^{-4}).    \tag{19}
$$
By smoothness, $S_0^3$ differs from its central value by $O(\eta)$.
Use also $T\le h(m)/2$ by comparing the constant and the $Y$ code.
In particular $\tau\le h(m)/(2u)=\tau_*+O(\eta+\delta)$.
For the lower bound on $\delta$ it suffices to consider
$\delta=O(k^{-2})$, since larger losses already suffice.
Completing the square in $\eta$ proves
$\delta\ge \mathcal A/k^2-O(k^{-4})$.

## 3. A matching finite construction

Fix $m=m_*$, $C=C_*$. Split the original $[A,B]$ into $k$
intervals of equal $F$-increment. Allow the endpoints to vary by
varying $l,R,w_l,w_r$ and affinely transport this fixed grid
to the resulting interval. For a transported interval $[s,t]$
put one row at $r$ with mass $(t-s)/r$, where
$$
                 e(r)=\frac{\phi(t)-\phi(s)}{t-s}.            \tag{20}
$$
Keep both outside atoms and solve the same six equations (3)
with the discrete total mass replacing the integral in the
mass equation. Solutions exist within $O(k^{-2})$ of the center.
Indeed $e^{-1}$ is smooth here, so the discrete sum is a midpoint
approximation to the integral of $1/e^{-1}(\phi'(q))$ in $q$,
with error $O(k^{-2})$ also in its first parameter derivatives.
This follows on each fixed reference interval by writing the
secant as an average of $\phi'$ under affine transport and using
Taylor's theorem uniformly. In comparing the mass equations we
can eliminate $a,b$ first by the last two price equations, since
$e'\ne0$. The reduced Jacobian is invertible by the nonsingular
six-variable test in Section 5 of the README. The original inverse
Jacobian thus gives a contraction on a ball of radius a sufficiently
large constant times $k^{-2}$, proving the assertion.

The new law has exactly the prescribed mean. Formula (20) telescopes
to (4) on every suffix. The pure-threshold test still holds, since
each increment has slope $(1-r)/r$ in the same strict gradient
test as before. Hence the threshold argument gives $T=h(m_*)/2$.
All the interior rows lie strictly inside the original interval for
large $k$. The first and last are at distances of order $1/k$ from
the transported endpoints, whereas those endpoints moved by only
$O(k^{-2})$.

Evaluate the original dual at this finite law. The row gap costs
$O(k^{-4})$ since only the outside atoms moved off the contact
set, at quadratic tangencies. The constant and coordinate trials
are still fitted. The high-atom trial still selects exactly the top
atom, and refitting its strictly positive parameters costs
$O(k^{-4})$ by smoothness of KL near equality. These assignments
are all optimal after refitting.

For a suffix trial, refitting is also optimal by (4). Thus its
regret is **exactly** (17). By (20) the selected level minimizes
that divergence among the transported grid points. The endpoint
atoms of the dual cost $O(k^{-4})$. Extending or trimming the
continuous integral at the two shifted endpoints costs
$O(k^{-6})$, by smooth extension and quadratic vanishing there.
Each transported $F$-increment is $S_0/k+O(k^{-3})$ by smoothness
and the affine transport. Summing (18) now gives
$$
   c\tau_{C_*}(\mu_n)-T(\mu_n)
       =S_0^3/(24k^2)+O(k^{-4}).
$$
Using $\tau(\mu_n)\le\tau_{C_*}(\mu_n)$ proves the matching
inequality for the ratio, completing (14).

## 4. Evaluating the coefficient

Run

~~~sh
python3 -B Solution/Structural/binary_rows/asymptotic.py
~~~

Use $z=e(r)$, $q=P_m(r)$, so the integrand giving $S_0$ after
reversing endpoints becomes $(-e'(r))(W''(z)/\phi''(q))^{1/3}$.
The expression for $W''$ is the identity in Section 3 of the
README. The checker uses the verified enclosures of the stationary
point and $c$ and order-12 Taylor remainders on 48 equal panels.
The coefficient is close to the difference between the sharp
constant and the three-row example. The expansion concerns
$n\to\infty$ and gives no assertion of exact optimality of that
particular three-row source.
