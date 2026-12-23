-- The connected assembly is adapted from Alexis Olson's General/Pricing.lean
-- at f67a1a5f (Apache-2.0, see Solution/Olson/NOTICE). The pair charge, power,
-- price and final constant are changed here.
import Challenge.A1
import Solution.Descent
import Solution.Structural.Circle.Final
import Solution.Frozen

/-!
# Bounds for the natural-latent constant

The upper and lower bounds use the same two optima. For a joint law
`p`, write `T p` for the deterministic optimum and `tau p` for the
stochastic one. Both directions use `Structural.challenge_iff` and avoid dividing by `tau p`.

## Upper bound

`Schedule.connected` in `Solution/Descent.lean` starts at weight 5/2.
For each of twelve weights it minimizes mediation plus weighted
redundancy and rounds the optimizer using a shared exponential race.
Comparison of successive optima carries the estimate to weight one.
The reduction below assembles the connected components, changes nats
to bits, and compares the optimum with an arbitrary latent.

Two contacts of a supporting kernel give a pair of likelihood ratios.
The polynomial inequalities for the eight larger weights are checked
by `Band.certify`. At the four smaller weights the proof also uses
later arrivals of the tested label. A finite set of intervals covers
the middle range of widths. Each interval uses one interpolation
argument with certificates at both ends. Separate estimates handle
nearly coincident contacts and the tails.

## Lower bound

`Structural.Circle.obstruction` in `Solution/Structural/Circle/Final.lean`
uses one law on 38 symbols. A uniform mixture of rotations of one
component gives an upper bound on `tau`. Every deterministic code
partitions the cells into blocks. The lower bound on `T` follows by
summing a price inequality over those blocks. If a block of least
mass violated the inequality, deleting any positive cell would leave
a smaller block satisfying it. The search tree only needs to exclude
such minimal counterexamples. Both lower claims use this one proof.

The upper argument builds on Jeremy Gillen's DLorell/stoch_to_det PR #6,
including Satya Benson's shared exponential race from PR #5. The modules in
`Solution/Olson` adapt the race price, coordinate ledger, contact analysis
and replica budget from AlexisOlson/natural-latents to the pinned theorem.
-/

namespace Solution

open NaturalLatents.General stoch_to_det

theorem bound : A1Challenge.BoundStatement := by
  apply (Structural.challenge_iff (c := A1Challenge.C) (by norm_num [A1Challenge.C])).mpr
  intro p
  refine reduce_to_connected _ ?_ p.law p.pmf
  intro q hq hc
  have h := bits_of_nats (Schedule.connected hq hc)
  norm_num [A1Challenge.C] at h ⊢
  exact h

theorem lowerBound : A1Challenge.LowerStatement := Structural.Circle.lower

theorem Frozen.above_two : A1Structure.AboveTwo := Structural.Circle.above_two

end Solution
