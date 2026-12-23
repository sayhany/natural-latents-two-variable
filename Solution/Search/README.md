# Reproducing the width certificates

The proof in [Widths](../Widths/) contains 88 groups of integer tables in 20 batch files. This directory records how to search for those tables again. The inputs are the parameters for each weight, the interval endpoints and the numerical settings in [cases.json](cases.json). No trained model, stored solution vectors or cached solver state are needed.

The numerical search is optional. The challenge checker builds the Lean files already in the repository and replays the proofs. It never runs this code or loads the numerical library.

## Quick start

Run the following in the repository root on Linux. These commands put the environment and builds in a temporary directory outside the checkout. The tested system uses Python 3.12, GCC 14 and an AMD EPYC 9V74.

```bash
scratch=$(mktemp -d)
cp -r Solution/Search "$scratch/search"
python3.12 -m venv "$scratch/env"
"$scratch/env/bin/python" -m pip install --no-cache-dir numpy==2.3.5 scipy==1.17.0 mpmath==1.3.0 python-flint==0.9.0
g++ -std=c++17 -O3 -march=native -funroll-loops -fPIC -shared \
    "$scratch/search/cells.cpp" -o "$scratch/search/cells.so"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"$scratch/env/bin/python" "$scratch/search/reproduce.py" \
    --widths "$PWD/Solution/Widths" W100Part21
```

The last command compares a small group at weight one to the checked-in tables. For a complete run, in the same shell, use

```bash
"$scratch/env/bin/python" "$scratch/search/reproduce.py" \
    --widths "$PWD/Solution/Widths" --all --save "$scratch/candidates"
```

The optional `--save` argument must point to a new directory. Each file written there combines the newly computed tables with the original Lean imports and proof text. In particular, the interval statements, validity proofs and imports are preserved. Only the declarations from `K` through the last bridge are reconstructed. The separate proofs for the interval next to zero, the common menu of clock tests, the individual information bounds and the eight earlier weights are outside the scope of this program.

## Reading a run

The program prints one line per group and exits successfully when every requested group matches. The numerical margin is the first optimization variable, in the normalization used in [model.py](model.py). The stopping condition describes the numerical iteration. For example, `boundary` means that further elimination became ill-conditioned near a boundary of the positive definite cone. The current iterate may still give a valid integer witness.

Floating-point results can depend on the compiler flags, processor and BLAS library. Even a small change can alter the integer output. Inspect a different result with `--save`. After a local build, Lean can check a single saved candidate.

```bash
lake env lean "$scratch/candidates/W100Part21.lean"
```

A positive numerical margin can still leave a rounded inequality false at an endpoint. Check changes with `scripts/check.sh --quick`. The pull request workflow adds a fresh-kernel replay.

## A short test for changes to the inequality

These four groups had the smallest numerical margin at their respective weights in a full reproduction run.

| Weight | Group | Width interval | Observed margin |
| ---: | --- | ---: | ---: |
| 1 | `W100Part09` | 0.007–0.0115 | 0.0001088493 |
| 7/6 | `W117Part01` | 0.000021–0.000047 | 1.306579e-05 |
| 4/3 | `W133Part08` | 0.004–0.007 | 0.000145663 |
| 3/2 | `W150Part13` | 0.036–0.047 | 0.0002248491 |

```bash
"$scratch/env/bin/python" "$scratch/search/reproduce.py" \
    --widths "$PWD/Solution/Widths" W100Part09 W117Part01 W133Part08 W150Part13
```

The margins depend on the choice of control points and the stopping condition. They do not measure how much the final constant can be reduced. A changed inequality can also move the smallest margin to a different interval. Always check the near-zero estimate and the full set of intervals before drawing conclusions.

## Testing the interval next to zero early

The near-zero estimate depends on the rates for its own weight and the shared lemmas. To check weight $3/2$ independently of the interval tables, run

```bash
lake build Solution.Widths.W150Near
```

The estimate in [NearBid](../NearBid.lean) requires the radius times the limit to be at most $27/800$. At weight $3/2$ the radius $r=33/5000$ and limit $5$ give $0.033$. At the other end, $\rho r^2=0.000026136$ must reach the first group at $0.000021$. The theorem `first_interval` in [W150Near](../Widths/W150Near.lean) checks this overlap.

## How the search works

The [proof guide](../Structural/NEXT_AGENT.md) links the estimates used at the four lower weights. For a group such as `W117Part08`, the prefix selects the weight and the suffix gives the zero-based index in `widths`, unless a case supplies its own `endpoints`. The near-zero estimate now covers index zero. All the endpoints of a group are optimized together. Neighboring groups can have different control points, even at a shared endpoint.

* [spline.py](spline.py) and [curve.py](curve.py) build rational control points for the powers on one axis, including the unbounded interval. They use exact integer polynomials to bound the errors in the curve interpolation.
* [charges.py](charges.py) and [discount.py](discount.py) compute the available clock tests and interpolate the factors of the comparison used to charge a test when the proposed label wins.
* [model.py](model.py) collects the coefficients of the cell inequality and the linear conditions on the endpoint slopes. The five entries of each `price` are $\lambda,c,\delta,\gamma_{\rm mix},a$. Up to the subsequent rational rounding, `Campaign.base` is $\lambda+c-\delta$, `Campaign.extra` is $\delta$ and the race exponent is $a$. The fourth entry is the portion of the comparison assigned to the mixture of marginals. The other portion contributes to the tilt rates.
* [solver.py](solver.py) takes steps along the central path for a logarithmic barrier. [cells.cpp](cells.cpp) eliminates seven variables per cell using a Schur complement. This leaves a system in the shared variables. The two matrices in the cell calculation correspond to the Gram estimates in [CellGram](../CellGram.lean).
* [exporter.py](exporter.py) rounds the variables, encodes the two signs and packs the coefficients into integers for [PackedMatrix](../PackedMatrix.lean). The packing scales are powers of ten. The `scale` and `bound` fields give the exponent of the precision and the exponent of the ratio between the two fields of `Precision`.

To investigate a failed group, first reproduce its current settings. The fields `n`, `height`, `stretch` and `taper` change the control points. The `signed` field selects the additional covariance tests, with `null` denoting the untruncated contrast. The `discount` field selects a menu of tests. Changing a weight or a payment coefficient also requires revisiting the common data and the descent in Lean.
