# AGENTS.md

Read `GOAL.md`. It is the whole task.

- You may edit `answer.json`, `Solution.lean` and `Solution/`. Every other file is trusted and
  hash-locked, and a pull request that touches one is rejected.
- Iterate with `scripts/check.sh --quick` (seconds once built). Leave the full
  `scripts/check.sh` to the `check` workflow: its fresh-kernel replay is single-threaded and
  takes hours on a large tree. Push to the pull request when a claim in `answer.json` changes,
  not on every commit.
- Never compile Mathlib from source: the checker fetches the prebuilt cache. Keep `Solution/`
  in small modules that import only what they use, so that a change rebuilds little.
- Results live in Lean. A note under `Solution/` is a lead or a proof sketch: say in its first
  lines whether it is a paper proof, computer-assisted or floating point, and link it from the
  `README.md` of its folder. Prefer extending a note to adding one.
- When the owner pushes back, judge it on the merits: defend your reasoning if it holds,
  investigate if unsure, name the exact mistake if wrong.
- When an approach stalls, change approach inside the goal and keep going. Send a short update
  when a claim passes or the direction changes; skip it if nothing changed.
