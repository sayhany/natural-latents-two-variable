# A variational formula using all the earlier clocks

Here is a one-sided correction to the Poisson race, suitable for
summing over contact pairs. It keeps the usual diagonal saving.
The proof compares the point process of earlier arrivals under the
true winner and under the predictor. In particular it gives an
explicit positive correction for every pair whose conditional
Hellinger distance is sufficiently small. This new calculation
complements the [rank bound](Rank.md), which uses the first arrival.
The results here are paper proofs.

## 1. The correction

In the notation of [Rank](Rank.md), $Y$ is a finite input, the
channel $r(Y)$ has positive prior $u=\mathbb E r$, $R_i=r_i/u_i$
and $P_i=P(Y|A=i)$ is the conditional input law. Let $E$ be
independent Poisson processes with respective rates $u_i$, with
first arrivals $T_i$. The winner $A$ minimizes $T_i/R_i$. Use
the power predictor
$$
 Q_i=\sum_{p:\,\mathrm{mark}(p)=i} t_p^{-a}\Big/\sum_p t_p^{-a}
$$
where $a>1$ and $t_p$ are the point times. Put
$j(a)=a\ln\Gamma(1-1/a)-\gamma_{\rm Euler}$, $d(r)=1-\sum_i r_i^2$.
The exponential race, Poisson predictor and diagonal correction
used as the starting point are described with references in
[the weighted argument](weighted/README.md).

A profile $c_{ij}(t,z)\ge0$ for each ordered pair of **distinct**
letters can change the prediction when $T_i=t$ and a point of
mark $j$ is at time $tz$, $0<z<1$. Replace $Q_i$ by
$Q_i e^{-F_i}/\sum_k Q_k e^{-F_k}$ where
$$
 F_i=\sum_{p:\,t_p<T_i} c_{i,\mathrm{mark}(p)}(T_i,t_p/T_i).
$$
The winner itself is unchanged. Introduce functions
$$
 \begin{aligned}
 C(v)&=\int_0^\infty (1-e^{-v/s^a})ds=\Gamma(1-1/a)v^{1/a},\\
 B(v)&=\int_0^1 e^{-v/s^a}ds,\qquad
 D(v)=\int_1^\infty s^{-a}e^{-v/s^a}ds,\\
 U_i(t,v)&=(1+u_i tD(v))\exp[-v-t(C(v)+u_i B(v))],\\
 L_{ij}(t,z)&=\mathbb E_Y[e^{-t/R_i}\mathbf1_{\{R_j<zR_i\}}].
 \end{aligned}                                                 \tag{1}
$$
Take the integrand zero for $R_i=0$. In what follows the $v,t$
integrals are from zero to infinity, the $z$ integral from zero
to one. Write
$$
 X_i(t,v)=t\sum_{j\ne i}u_j\int e^{-v/z^a}(1-e^{-c_{ij}(t,z)})dz.
$$

**Theorem.** The following exact variational expression is a lower
bound on the extra saving beyond the diagonal correction:
$$
 \begin{aligned}
 aI(Y;A)+j(a)\mathbb E d(r)-H(A|E)
 &\ge \mathbb E D_{\rm KL}(P(A|E)\Vert Q)\\
 &\ge\sup_{c\ge0}\left[
 \sum_i u_i\iint U_i(t,v)(1-e^{-X_i(t,v)})\,dv\,dt\right.\\
 &\hspace{65pt}\left.-\sum_{i\ne j}u_i u_j
             \iint t L_{ij}(t,z)c_{ij}(t,z)\,dt\,dz\right].
 \end{aligned}                                                  \tag{2}
$$
Here “exact” refers to the evaluation of a particular dual objective,
not an assertion of equality of either inequality. The supremum
may be taken over bounded measurable profiles.

**Proof.** The first line follows by subtracting the true conditional
entropy from the expected log loss. Use the KL variational inequality
with the nonpositive test $-F_i$, relaxing $\ln x\le x-1$, to get
$$
       \mathbb E D_{\rm KL}(P(A|E)\Vert Q)
        \ \ge\ \mathbb E\sum_i Q_i(1-e^{-F_i})-\mathbb E F_A.
$$
Given $Y$, the measure for $A=i,T_i\in dt$ is
$u_i e^{-t/R_i}dt$. The other processes have no arrivals before
$tR_j/R_i$, and thereafter have their original intensities. Integrate
the costs up to time $t$ to obtain the last line of (2).

Under the original seed, condition on $T_i=t$ with density
$u_i e^{-u_i t}$. Rescale the time axis by $t$. The point at
one has power one. Before one the total intensity is $t(1-u_i)$,
and after one it is $t$. Use $\int_0^\infty e^{-vS}dv=1/S$
for the total rescaled power $S$ in $Q_i$. The forced point supplies
$e^{-v}$. The Poisson Laplace functional supplies the additional
factor $\exp(-t[C(v)-u_i(1-B(v))])$. Combined with the density
this gives $u_i\exp[-v-t(C(v)+u_i B(v))]$. The numerator at
mark $i$ contributes $1+u_i t D(v)$, by integrating the power
of each later point against the tilted intensity
$u_i t e^{-v/s^a}ds$. All earlier points involve other marks.
Their tilted intensities are $u_j t e^{-v/z^a}dz$, so the
extra test $e^{-F_i}$ contributes the factor $e^{-X_i(t,v)}$.
This proves (2) by nonnegative integration. The same calculation
with $1$ instead of $1-e^{-F_i}$ gives $\iint U_i=1$ since
$\mathbb E Q_i=u_i$ by marking. Unbounded nonnegative profiles
with finite expected true cost are allowed by truncation.

## 2. A separable bound and a Hellinger test

Put
$$
 W_{a,u}(t,z)=\int (1+utD(v))\exp[-v(1+z^{-a})
                   -t(C(v)+(1+u)B(v)/2)]\,dv .
$$
For $w,l\ge0$ set $G(w,l)=w-l+l\ln(l/w)$ if $0\le l<w$
(using the continuous value at zero), and zero otherwise. Then
$$
 \mathbb E D_{\rm KL}(P(A|E)\Vert Q)
 \ \ge\sum_{i\ne j}u_i u_j
         \iint t\, G(W_{a,u_i}(t,z),L_{ij}(t,z))\,dt\,dz.      \tag{3}
$$
Indeed $X_i\le t(1-u_i)B(v)$, and integrating $e^{-s X}$ over
$s\in[0,1]$ gives $1-e^{-X}\ge X e^{-X/2}$ by Jensen.
Substitute this in (2) and optimize
$w(1-e^{-c})-lc$ separately at each $(t,z)$ and each pair.
Truncated maximizers give the integral of the supremum by monotone
convergence of the nonnegative optimized values.

For an elementary bound uniform in $u$, note that
$C(v)+B(v)\le1+v/(a-1)$ by $1-e^{-x}\le x$. Hence
$$
 W_{a,u}(t,z)\ge W_*(t,z)=\frac{e^{-t}}{1+z^{-a}+t/(a-1)}.
$$
Define $\psi(z)=z^{-1/2}-1$ and
$$
 \begin{aligned}
 J_a(\lambda)&=\iint t W_*(t,z)
                    (1-e^{-\lambda\psi(z)/t})\,dt\,dz,\\
 K_a(h)&=\sup_{\lambda\ge0}[J_a(\lambda)-\lambda(1-h)].
 \end{aligned}
$$
Writing $h_{ij}=\sum_y\sqrt{P_i(y)P_j(y)}$, we obtain
$$
 H(A|E)\le aI(Y;A)+j(a)\mathbb E d(r)
                  -\sum_{i\ne j}u_i u_j K_a(h_{ij}).            \tag{4}
$$
Indeed use the same profile $\lambda\psi(z)/t$ in both orientations
of one pair. Integrating $L_{ij}$ in $t$ gives
$\mathbb E_Y R_i\mathbf1_{\{R_j<zR_i\}}$. Integrating against
$\psi$ gives $\mathbb E(\sqrt{R_i}-\sqrt{R_j})_+^2$. Its average
over the two orientations is exactly $1-h_{ij}$.
In particular $K_a(h)>0$ if and only if
$$
 1-h<J_a'(0+)=\iint W_*(t,z)\psi(z)\,dt\,dz
 \ \ge\int_0^1\frac{\psi(z)}{1+z^{-a}+1/(a-1)}dz .
$$
The derivative follows by dominated convergence and the last
inequality by Jensen in $t$ with density $e^{-t}$. Strict concavity
and boundedness of $J_a$ give a unique positive optimizer in this
range for $h<1$. At $h=1$ take the limit $\lambda\to\infty$.


For comparison, when $a=3$ this last integral is at least
$\frac25\int_0^1 \psi(z)z^3 dz=1/70$. The affinity-only form of
[the earlier rank test](Rank.md) gives zero whenever
$1-h\ge8/729$, since
$w_v(s)(1-e^{-s/2})^2\le x^4(1-x)^2/2\le8/729$ for
$x=e^{-s/2}$. Thus there is a strict extension of the range where
affinity alone certifies a correction. Neither calculation requires
a lower bound on the priors.

## 3. The exact threshold for the separable Hellinger test

The threshold in (4) can be strengthened considerably while
retaining additivity over pairs. For $0\le u\le1$ let $U_u$ denote
the function $U_i$ in (1) at $u_i=u$, and set
$$
 \begin{aligned}
 X_\lambda(t,v)&=t\int e^{-v/z^a}(1-e^{-\lambda\psi(z)/t})\,dz,\\
 J_{a,u}(\lambda)&=\iint U_u(t,v)\,
       \frac{1-\exp[-(1-u)X_\lambda(t,v)]}{1-u}\,dv\,dt.
 \end{aligned}
$$
Use $X_\lambda$ for the quotient at $u=1$. One may replace
$K_a(h_{ij})$ in (4) by
$$
 \sup_{\lambda\ge0}
   \left[\frac{J_{a,u_i}(\lambda)+J_{a,u_j}(\lambda)}2
                     -\lambda(1-h_{ij})\right].                \tag{5}
$$
Indeed $1-e^{-x}$ is concave. In (2) average over $j\ne i$
with weights $u_j/(1-u_i)$, using values $(1-u_i)X_{\lambda_{ij}}$
and symmetric choices of $\lambda_{ij}$. This proves (5) and
also shows it dominates (4), by the same exponential and integral
estimates as for (3). This new bound is positive exactly when
$1-h_{ij}<(b_{a,u_i}+b_{a,u_j})/2$ with
$$
 \begin{aligned}
 b_{a,u}&=J_{a,u}'(0+)=\int\psi(z)l_{a,u}(z)\,dz,\\
 l_{a,u}(z)&=\int e^{-v/z^a}p_u(v)\,dv,\qquad
 p_u(v)=e^{-v}\left(\frac1{C+u B}+\frac{uD}{(C+u B)^2}\right).
 \end{aligned}                                                 \tag{6}
$$
This follows by concavity and differentiating at zero from the
right, which is justified by monotone convergence. The function
$p_u$ is a probability density by the calculation of $\iint U_u$
and integration in $t$. This includes $u=0$ by direct gamma
integration and $u=1$ by the same Poisson calculation.

**Monotonicity.** The function $l_{a,u}(z)$ is nonincreasing in
$u$. Indeed for $u>0$ the derivative of $p_u$ has sign equal to
that of
$$
                   1-B/D-2uB/(C+uB).
$$
It changes from negative to positive at most once as $v$ increases,
since $C$ increases and $B/D$ decreases by the separated integration
ranges in (1). The derivative has total integral zero by normalization.
Differentiation under the integral is justified locally in $u>0$
by a bound on the reciprocal of $C+uB$ and $D\le1/(a-1)$.
Integrating against the decreasing function $e^{-v/z^a}$ proves
the assertion, extended to zero by convergence of the probability
densities in $L^1$. In particular the threshold in (5) is at least
$b_{a,1}$, and also at least $(b_{a,1}+b_{a,1/2})/2$ since
$u_i+u_j\le1$.

There is a simple sharp endpoint of (6) as both priors go to zero:
$$
 l_{a,0}(z)=(1+z^{-a})^{1/a-1},\qquad
 b_{a,0}=1-\frac{\Gamma(1-1/(2a))^2}{\Gamma(1-1/a)}.            \tag{7}
$$
The first formula is a gamma integral. For the second take iid
$R,R'$ with law $D_0^{-1/a}/\Gamma(1-1/a)$ where $D_0$ is
a unit exponential. Then $\mathbb E R=1$ and direct integration
gives $\mathbb E[R\mathbf1_{\{R'<zR\}}]=l_{a,0}(z)$.
Integrating against $\psi$ gives
$\mathbb E(\sqrt R-\sqrt{R'})_+^2=1-(\mathbb E\sqrt R)^2$,
which proves (7). This is the same distribution of scores as in
[the sharp one-sided simulation theorem](Functional.md).

