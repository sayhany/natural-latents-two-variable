# Toward $C \le 5$

Astra's handoff proposed redistributing the mean component information over
posterior pairs. Its `experiment.py` reproduces 5.259790 on the binary grid
at redistribution weight 0.50 and 5.322420 at weight 0.20 with translated
Gaussian tests included. At weight 0.50 the Gaussian-tested prediction rises
to 5.531053. These values are sampled schedule predictions. The schedule in
[Descent.lean](Descent.lean) uses [Verified](Verified/) for the largest
eight weights and [Widths](Widths/) for the last four. The last four
use the redistribution identity in [RowPayment.lean](RowPayment.lean).
[SecondArrival.md](SecondArrival.md) describes the certified version.
The figures below record earlier experiments.

## Marginal information

For contact $P_i$, let $F_i(x,y)$ be the mean of the two coordinate
conditional KL divergences from Astra's handoff. [MarginalInformation.lean](MarginalInformation.lean)
expresses each conditional divergence by pushing forward the nonnegative
cell-level relative-entropy integrand and dividing by the marginal mass.
The $P_i$-mean is $I_i$, including in the presence of null fibers.

For any mixing weight $\delta_i$ depending only on the component, use
$I_i+\delta_i(F_i-I_i)$ on its side of each pair. Summing over both posterior
draws and the observation gives the original mediation budget. The diagonal
pays at least $(1-\delta_i)I_i$ per unit of pair mass for
$0\le\delta_i\le1$. A cutoff on $I_i$ keeps the original score for that
component at or above the cutoff. In particular, the earlier individual
information test gives this fallback on $w\le0.069$ at the threshold it
certified. At weight one that threshold was about
0.01785 nats. The 99% cutoff tested below is about 0.12950 nats.

The nearly coincident Gaussian test has an explicit limiting obstruction to
constant-weight redistribution. At zero translation and contact correlation
$\rho$, the Gaussian law minimizing the unredistributed joint price has
coordinate variance $\sqrt{1-\rho^2}$. Its correlation is
$(1-\sqrt{1-\rho^2})/\rho$ for $\rho>0$. Thus its mean conditional KL
score falls below the contact's information by
$(\rho^2/2)(1-\sqrt{1-\rho^2})$. This is a test of the relaxation over
arbitrary pair laws. In an actual two-label mixture with identical
contacts, the posterior is constant and the pair law equals the contact.

In the handoff schedule model, gating each component at 95% of the
coincident binary contact's mutual information, with weight 0.50 below the
cutoff, gave 5.297283 on the binary and Gaussian grids. At 99% the value
was 5.265412. This gate disables redistribution on the tested Gaussian
family. Adding a common balanced binary noise factor to both contacts
raised the 99%-cutoff prediction from 5.265412 to 5.265474. Its mutual
information can move a pair across the gate even though its joint
likelihood ratio cancels. A linear taper over 5% of the coincidence
information gave 5.268547 on the same product grid.

A separate weight-one probe used 1,623 binary pairs satisfying the
fitted kernel identity and local maximal-correlation test. On the bin where
the largest coordinate marginal difference was between 0.35 and 0.55, the
minimum sampled spectral charge went from 0.133094 without redistribution
to 0.145501 with the 95% gate and weight 0.50. Local correlation tests do
not establish global kernel feasibility.

A bounded centered score provides another fallback. For a score of range
$R$, redistribution weight $\delta\ge0$, and $\eta>0$, Pinsker's
inequality lets $\eta D(t\Vert P)$ absorb any loss of mean between $P$
and $t$ up to an additive $\delta^2 R^2/(8\eta)$. Averaging two such
bounds uses the two divergences already in the joint price. To exploit
this, the interval proof would need enough slack to spend part of the
divergence and still retain the spectral correction.

## The entropy of the winning label

[EntropyGap.lean](EntropyGap.lean) retains an additional divergence in the
seed entropy estimate. Under one component marginal, the actual density
ratio $q$ has mean $b$. Write $F=(\mathbb E f^{3/4})^{4/3}$ for the
reference mass of the powered predictor. The log-sum inequality applied to
$q$ and $F^{1/4}f^{3/4}$ shows that the original harmonic saving can be
increased by $3D(b,F)/2$, with
$D(b,F)=b\log(b/F)+F-b$.
[Balance.lean](Balance.lean) records this term for the fixed-seed ledger.
For coincident component rows the harmonic term vanishes, while the
remaining term still measures the difference between the actual seed winner
and the powered predictor. Averaging a lower bound over seeds that retains
this effect is open. In the 99%-cutoff schedule experiment, an assumed
10% reduction of the mismatch price gave 5.040132. An assumed 12%
reduction gave 4.993497. The entropy estimate above supplies no
uniform price reduction of that size.

## A deterministic partition comparison

The following calculation is independent of contact certificates. For a
deterministic partition $A$, its objective is
$I(X;Y)+2H(A\mid X)+2H(A\mid Y)-H(A)$.
Merging a pair of classes of total mass $m$, relative prior $\pi$, and
conditional laws $P,R$ changes the objective by
$$
m\,[2\operatorname{JS}_\pi(P_X,R_X)+2\operatorname{JS}_\pi(P_Y,R_Y)-3h(\pi)].
$$
Here $h$ is binary entropy and the Jensen–Shannon divergences use the
prior $\pi$. Therefore every pair in a minimizing deterministic partition
must have a sum of coordinate Jensen–Shannon divergences of at least
$3h(\pi)/2$. Using this separation to prove a uniform rounding bound
would require relating the deterministic partition's classes to the
stochastic contacts. This comparison was motivated by the coarsening
direction in the user-supplied Fable 5.2 note.

See the [proof guide](README.md) for attribution to David Lorell, Satya
Benson, Jeremy Gillen, and Alexis Olson, and for the unchanged six-symbol
lower-bound witness.
