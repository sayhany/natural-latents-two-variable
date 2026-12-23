# Structural Laws and Machine-Checked Bounds for the Two-Variable Natural-Latent Constant (Lean 4)

A machine-checked Lean 4 development establishing **seven structural theorems** and sharpened **two-sided bounds** on the universal stochastic-to-deterministic natural-latent constant $C^*$ for two finite observables $(X, Y)$.

Every definition of substance is imported unmodified from David Lorell's [`DLorell/stoch_to_det`](https://github.com/DLorell/stoch_to_det) (pinned at commit `299c752`).

## Main Results (Kernel-Verified in Lean 4)

For any finite joint law $p$ on $(X, Y)$, let
$$\tau(p) = \inf_V \bigl[I(X;Y \mid V) + I(V;X \mid Y) + I(V;Y \mid X)\bigr], \qquad T(p) = \min_{\Gamma} \bigl[I(X;Y \mid \Gamma) + H(\Gamma \mid X) + H(\Gamma \mid Y)\bigr],$$
and let $C^*$ be the smallest universal constant such that $T(p) \le C^*\,\tau(p)$ for all finite laws $p$.

### 1. Improved Two-Sided Bounds (Computer-Assisted, Kernel-Verified)
$$2.01582001 < C^* \le 5.447985627.$$

- **Upper bound (`Solution.bound`):** Lowers the previously known Lean upper bounds of David Lorell (`1771`), Satya Benson (`96`), Jeremy Gillen (`9.4`), and Alexis Olson (`6.9995` published / `6.9458` unpublished) to **`5.447985627`** via a 12-weight descent (`Solution/Descent.lean`) and later-arrival exponential-race accounting (`Solution/SelfArrival.lean`).
- **Lower bound (`Solution.lowerBound`, `Solution.Frozen.above_two`):** Provides a **Lean 4 kernel-verified proof that $C^* > 2.01582001 > 2$** using a single 38-symbol circulant law and a minimal-violating-block search tree (50,102 leaves). This independently strengthens and brings inside the Lean 4 kernel Alexis Olson's earlier non-Lean (Python/interval-arithmetic) lower bound $C^* > 2.0012323023$ (`AlexisOlson/natural-latents` PR #1, Oct 2026).

### 2. Seven Frozen Structural Theorems (`Challenge/Structure.lean`, `Solution/Frozen.lean`)

| Frozen Statement | Theorem (`Solution.Frozen.*`) | Statement |
|---|---|---|
| `TauAdditive` | `tau_additive` | $\tau(p^{\otimes n}) = n\,\tau(p)$ for all $n \ge 1$ |
| `Regularization` | `regularization` | $\lim_{n \to \infty} T(p^{\otimes n}) / n = \tau(p)$ |
| `DeterministicForm` | `deterministic_form` | $T \le c\tau$ holds universally $\iff$ $n\,T(p) \le c\,T(p^{\otimes n})$ for all $p, n$ |
| `AdditiveLog` | `additive_log` | In nats, $T(p) \le \tau(p) + 3\bigl(1 + \ln(1 + \tau(p)/2)\bigr)$ when $\tau(p) > 0$ |
| `NoLoss` | `no_loss` | $T(p) = \tau(p) \iff$ every positive support component is $(3/2, 3/2)$-hypercontractive |
| `ZeroTogether` | `zero_together` | $\tau(p) = 0 \iff T(p) = 0$ |
| `AboveTwo` | `above_two` | $\neg\,\mathrm{StatementAt}(2)$ ($C^* > 2$) |

## Reading the Proof & Artifact Notes

- **[`Solution/Structural/NEXT_AGENT.md`](Solution/Structural/NEXT_AGENT.md):** Overview of the verified 38-symbol lower certificate, the 12-weight upper descent, reproduction scripts, and build/memory measurements.
- **[`Solution/Structural/README.md`](Solution/Structural/README.md):** Mathematical overview of the structural theory (note: that document explicitly distinguishes kernel-audited statements from unaudited Lean lemmas and exploratory paper/numeric notes).
- **[`Challenge/A1.lean.in`](Challenge/A1.lean.in)** and **[`Challenge/Structure.lean`](Challenge/Structure.lean):** Frozen challenge statements.
- **[`Check/Verify.lean`](Check/Verify.lean):** Trusted syntactic type-match and axiom auditor.
- **Certificate size note:** While the six structural laws are concise conceptual proofs, the numerical bounds $2.01582001 < C^* \le 5.447985627$ are computer-assisted proofs backed by ~76 MiB of generated Lean certificate tables (198 imported modules; full fresh-kernel replay takes ~1.5–2 hours on a 2-core GitHub Actions runner).

## Companion Repositories

- **Multivariate single deletion ($m = 1$):** `natural-latents-one-deletion` proves $3n/10 < C(n, 1) \le 21.5n - 0.8$ and an arbitrary absolute gap.
- **Multivariate half deletion ($m = \lfloor n/2 \rfloor$):** `natural-latents-half-deletion` proves $2.76 < C(n, \lfloor n/2 \rfloor) \le 67.605$ and $C(n, m) \le 1 + 29.6019\,(n/m)$.

## Verification

All claims are checked by Lean's kernel against the frozen statements with no `sorry`, no `native_decide`, no custom axioms, and only `[propext, Classical.choice, Quot.sound]`:

```bash
scripts/check.sh --quick   # scan, build, statement match & axiom audit
scripts/check.sh           # full fresh-kernel replay of every declaration (CI mode)
```

`TRUSTED.sha256` pins all verification scripts, challenge definitions, `lakefile.toml`, `lake-manifest.json`, and `.github/workflows/check.yml`.

## AI Assistance & Provenance

This development was produced using **AI-assisted theorem proving and computer-assisted certificate generation in Lean 4** (human problem design, frozen challenge harness, statement auditing, and direction; LLM-assisted proof search, Lean 4 formalization, certificate generation, and exposition drafting). Because every claimed theorem is mechanically verified by the Lean 4 kernel and audited by `scripts/check.sh` against unmodified upstream definitions, the mathematical validity of the results relies solely on the Lean 4 kernel and standard axioms rather than trust in any language model.

## License and Attribution

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)). Portions under `Solution/Olson/` adapt [`AlexisOlson/natural-latents`](https://github.com/AlexisOlson/natural-latents) (`f67a1a5f`, Apache-2.0), which in turn builds on David Lorell's `DLorell/stoch_to_det`, Satya Benson's PR #5, and Jeremy Gillen's PR #6. See [`NOTICE`](NOTICE) and [`Solution/Olson/NOTICE`](Solution/Olson/NOTICE) for complete attribution.
