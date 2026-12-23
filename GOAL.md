# Goal

Lorell's stochastic-to-deterministic natural latent theorem says: whenever some latent `V` is an
approximate natural latent for `(X, Y)` with total error ε, there is a deterministic function `Γ`
of `(X, Y)` that is an approximate natural latent with total error at most `C · ε`.

The statement is `A1Challenge.StatementAt c` in `Challenge/A1.lean.in`. Read it there; it is the
only definition that counts. Let `C*` be the smallest constant at which it holds.

**Determine `C*`.** It is open.

## Progress that counts

Only what `answer.json` claims and the checker verifies. In order of value:

1. **A larger `cLow`**: a constant at which the statement fails. Milestone: `cLow ≥ 2`.
2. **A smaller `C`**: a constant at which the statement holds. Milestone: `C ≤ 5`.
3. **A frozen statement newly proved.** `Challenge/Structure.lean` holds named statements about
   the structure of the problem. List the key under `"frozen"` and prove
   `Solution.Frozen.<key>`.

Nothing else counts. Notes, numerical evidence, computer-assisted proofs outside Lean, special
cases, and restated or weakened statements can guide the work. They are not results, and must
not be reported as results.

| As of 19 December 2026 | Value | Status |
|---|---|---|
| Best `C` | 5.486599815 | Lean, branch `solution/affinity-bound` |
| Best `cLow` | 1.95455 | Lean, same branch |
| Statement fails at 2.0129943 | 34-symbol cyclic law | Computer-assisted, outside Lean |
| Frozen statements proved | 6 of 7 (`above_two` is open) | Lean, branch `structural/v2` |

## Submission format

`answer.json`:

```json
{"C": "5", "cLow": "2", "frozen": ["regularization", "above_two"]}
```

`C` and `cLow` are exact nonnegative rationals: `"5"`, `"4.25"` or `"17/4"`. `cLow` and `frozen`
are optional. The theorems, each with exactly the stated type:

```lean
theorem Solution.bound : A1Challenge.BoundStatement
theorem Solution.lowerBound : A1Challenge.LowerStatement      -- only if answer.json has cLow
theorem Solution.Frozen.<key> : A1Structure.<Statement>       -- one per key under "frozen"
```

## Boundaries

- Change only `answer.json`, `Solution.lean` and files under `Solution/`.
- The only axioms allowed are `propext`, `Classical.choice` and `Quot.sound`.
- If a frozen statement looks wrong, or a new statement deserves freezing, write it as a `Prop`
  in `Solution/` and tell the owner. Nothing counts until the owner adds it to
  `Challenge/Structure.lean`.

## Verify

- `scripts/check.sh --quick` while working. It prints `QUICK PASS` and the claims it verified.
- A result exists when the `check` workflow is green on a pull request that carries it. The
  workflow runs the full `scripts/check.sh`, which also replays every declaration in a fresh
  kernel.

If one target is blocked, finish what you can and state exactly what is proved, what is not, and
why.
