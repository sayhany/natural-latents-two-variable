# A bound below 5.923 by tilting the shared race

**Computer-assisted theorem.** In the frozen problem,
$$
                   C^* < 5.9221045396 .
$$
The proof uses mathematical estimates and a finite interval verification.
It is separate from the [Lean result](../../README.md). It uses all
finite distributions in the challenge, including zero error.
Nothing here assumes a candidate value for the optimal constant.

## Proof map

1. Use weighted optimizers of $M+tB$ at 32 weights $t\ge1$,
   with $M=I(X;Y|V)$ and $B=I(V;X|Y)+I(V;Y|X)$.
   As in [Geometry](../weighted/Geometry.md), work in nats on each
   connected component, keeping distinct contacts and positive priors.
2. [Rounding](Rounding.md) proves that the original deterministic
   optimum $T$ satisfies $T\le A M+D B$ once its pair inequality
   (8) holds. A different posterior selects the winner while the
   predictors are kept fixed. The improvement comes from a sharp
   log-moment inequality and the part of the information bill
   contributed by pairs of equal labels. Each cell uses the explicit
   probabilities (2) of that note, with the same exponential clocks
   across cells. This bounds the best deterministic code attainable
   over all the listed weights and race outcomes.
3. [Mixed](Mixed.md) bounds the required mutual informations by
   applying the correlation estimate to a linear combination of two
   fields. A degree-six inequality controls the difference between
   their cross moments. The note also supplies the spectral correction
   in (8) of [Rounding](Rounding.md).
4. [verify.cpp](verify.cpp) checks the pair inequality in full. The
   proof of its scalar reductions is in the two notes and the
   description below. [check.py](check.py) checks the remaining
   conditions of the rounding argument and combines the weights as
   in Section 3 of [the earlier calculation](../weighted/README.md).
   At the first weight, $M+B$ is the original stochastic optimum.
5. The component and arbitrary-latent reductions are the same as for
   [the earlier bound](../weighted/README.md). No division by the
   error is used.

The argument builds on Lorell's contact formalism, Benson's shared
race, Gillen's powered predictors and entropy accounting, Olson's
Poisson normalization, replica and entropy path methods, and the
harmonic comparison and singular value test already on this branch.
See [the provenance and references](../../README.md).

## Arithmetic certificate

[certificate.txt](certificate.txt) consists of rows with seven
integer fields, followed in each case by a list of planes. The fields
are $t,\alpha,\lambda,\xi,a$ in millionths, the race cap $g$ in
billionths, and the number of planes. Each plane gives
$\mu,a_0,a_1,a_2,a_3,b_0,\dots,b_5$ in millionths for (10) of
[Rounding](Rounding.md). Search used a floating-point linear program
on sampled secant pairs, then lowered the intercepts. The samples
and the linear program are unnecessary for verification.

### Planes

The routine named `proof` bisects closed rectangles in
$[0,1]\times[-1,1]$, discarding rectangles disjoint from $z\ge|v|$.
The left side of (10) is bounded below as follows.

* Bound $M_0$ below by interval arithmetic. The absolute log ratio
  $L$ equals $2\ln((1+z)(1+v)/((1-z)(1-v)))$ on this triangle.
  A lower bound uses the two lower endpoints, or zero if the
  expression would be negative or undefined. The reciprocal ratio
  is bounded above and doubled at most 20 times while at most $1/2$.
  For each doubling add $0.69314718$ to the lower bound on the
  negative logarithm. This lower bound for $\ln 2$ is checked
  at startup. For the final logarithm use the positive series
  $-\ln(1-y)\ge 2\sum_{k=0}^{14}(y/(2-y))^{2k+1}/(2k+1)$.
* Evaluate (7) of the rounding note at a lower endpoint of
  $\eta L$. This is valid by monotonicity of the **infimum** (6)
  even if a particular lower bound has not been shown monotone.
  The bounds
  $(1-x/2^{14})_+^{2^{14}}\le e^{-x}\le(1+x/2^{14})^{-2^{14}}$
  for $x\ge0$ use repeated squaring. A lower bound on $e^{-x}$
  bounds $\phi(x)$ below and $\sqrt{1-e^{-x}}$ above.
* Bound the right side by interval arithmetic. On small boxes the
  program also tries the value at the center plus the first
  derivatives, enclosed over the entire box, times the coordinate
  displacements. This is the mean value theorem for the **right
  side alone**. The second derivative routine call exchanges the
  two coordinates by symmetry. The polynomial derivative and the
  derivative $(1-\theta z^2)/(1+\theta z^2)^2$ of
  $z/(1+\theta z^2)$ are explicit.

Success requires the lower bound on the left to reach one of the
upper bounds on the right, or to reach zero if that already
suffices. Any unresolved box at a resource limit fails the check.

### Pair parameters

For each weight exhaust the box
$[0,2]\times[1/16,5/4]\times[1,2\rho]$ for $(s,j,r)$.
The intersections in `shrink` and the separation estimate for $S$
are unchanged from [the earlier verification](../weighted/README.md).
Use $y=s(2+r-e)/4=1-h$. A box with $y\ge1$ is impossible. In
the remaining boxes proceed as follows.

* The separate information bound (7) of [Mixed](Mixed.md) determines
  which planes are available. The best nonnegative reduction of
  $h$ follows by integrating (10) of [Rounding](Rounding.md).
  If the upper bound on the resulting exponential sum is nonpositive
  the box is impossible. Otherwise use the logarithm lower bound
  above. Take the better of this price and the joint spectral
  price in (8) of [Mixed](Mixed.md), using the latter only if the
  entire interval for $h$ is positive. The program allows truncating
  the spectral correction $\delta_{\rm spec}$ down to $9/10$
  before taking the logarithm.
* If this price times $\lambda$ plus $\xi S$ suffices, finish the box.
  Otherwise calculate a lower endpoint $q_0$ by (5) of the mixed note.
  For $Z_0$ use $\theta j/2$ as an upper bound, also intersecting
  with the defining ratio when the lower endpoint of $s$ is positive.
  If the upper endpoint of $j$ is itself ruled out there is no
  feasible $q\le j$. The selected $b$ for (6) is a dyadic in $[0,2]$.
* Apply [Field](../weighted/Field.md), equations (8)–(10), with the
  substitutions in Section 4 of [Mixed](Mixed.md). Take ten equal
  panels with their exact weighted means and four possible choices
  of shift $C$ per panel. The dyadic test selector is unchanged from
  the earlier verifier. It enforces both the slope condition for
  positive projections and the coefficient sign for the entropy
  inequality. The same selector enforces the sign condition in
  (7) of the mixed note.
* A feasible box finishes only when the summed lower endpoints reach
  the upper endpoint for $\alpha$. Otherwise the verifier splits a
  parameter range and checks both children. Failure to finish is
  reported as failure.

The outward dyadic arithmetic uses denominator $2^{40}$, signed
128-bit products and checked bounds before narrowing. See
[the earlier verification](../weighted/README.md) for the rounding
conventions. A square root starts from a numerical guess, which
is corrected and then certified by **two exact integer comparisons**.
The remaining floating-point operations only print diagnostics and
times. The driver parses and reserializes all inputs, verifies
the Gamma cap, checks each receipt against the input row and checks
the full set of weights. The rational part reuses
[combine.py](../weighted/combine.py), including the third-power
polynomial check.

## Reproduction

In this directory use Python 3 and a C++20 compiler supporting signed
128-bit integers.

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra -ftrapv -fsanitize=undefined \
    -fno-sanitize-recover=all verify.cpp -o /tmp/check-tilt
python3 -B check.py /tmp/check-tilt
~~~

Omitting the executable checks only the rational combination,
conditional on the inequalities in the certificate. The complete
check requires all 192 planes and 32 pair inequalities.
[receipt.txt](receipt.txt) contains the seven input fields per
weight, pass status, numbers of plane nodes and pair nodes, number
of arithmetic leaves for the pairs and maximum pair depth.
The counts total 1,083,020 plane nodes, 1,318,872 pair nodes
and 641,396 pair arithmetic leaves. The resulting rational bound,
rounded upward at ten decimal places, is $5.9221045396$.


Two runs with GCC 14.2.0 produced identical receipts. The first
included the native architecture flag and overflow traps. The
second used the reproduction command above, with undefined-behavior
sanitization. SHA-256 digests for the second run were

* verify.cpp — `5e6ebb24f81ba0cde2e6089cfe8da1a989e374457e34a823770584d23c541ae1`
* certificate.txt — `a0f3056a3cfbbbbda04f193b6c98718c632bd5cf56c2744796e85650cf711778`
* check.py — `4c5dbcfb9d60e258c7afcc713244497e228630b3756ce886bfa5db57554366b2`
* receipt.txt — `29da3ee6ccbf409766d2ee12ab3d4ddcb5382be33b7e1f4f37e3e005450f0efe`


## Continuing the numerical search

[search.py](search.py) makes the plane search reproducible independently
of the old working directory. Its default starting values are the 32
headers of the certificate. With NumPy 2.3.5 and SciPy 1.17.0 the linear
programs regenerated all 192 planes byte for byte.

~~~sh
python3 -B search.py >/tmp/planes.txt
cmp certificate.txt /tmp/planes.txt
awk 'NF==7 {print $1,$2,$3,$4,$5}' certificate.txt >/tmp/schedule.txt
python3 -B search.py /tmp/schedule.txt --grid 42 --reserve 0.004 >/tmp/trial.txt
~~~

For further experiments change the schedule, the six target moment
vectors or the LP constraints. The optional schedule uses millionths
for all five entries. For a trial, run the compiled verifier on
standard input with argument 10 and inspect every result. For example,

~~~sh
/tmp/check-tilt 10 </tmp/trial.txt >/tmp/trial-receipt.txt
~~~

The search program uses floating point. Different solvers can give
different valid or invalid candidates. For a new bound update and
run the full rational combination, the complete interval verification,
the expected receipt and the documentation together. Preserve the
previous verified data until the replacement is checked.
