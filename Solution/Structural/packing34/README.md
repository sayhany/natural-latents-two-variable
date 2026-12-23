# The 34-symbol cyclic example

**Computer-assisted theorem.** All 845 families passed the integer
verification. The [receipt](receipt.txt) records 116,973,917 nodes,
maximum depth 180 and minimum extra margin 101,667 grid units.
The first full run used GCC 14.2.0 with signed overflow traps and
the source hashes below. It took about 26 CPU hours.

The certified bounds are
$$
 T\ge 0.8695459066887825,\quad \tau\le0.4319663947321008,\quad
                    C^*>2.0129943377379210 .
$$
The inequalities use natural logarithms and the ratio is enclosed
directly before rounding either entropy bound. This is a computer
calculation outside Lean.

## Reproducing the check

Run `python3 -B check.py` here to verify the rational entropy
bounds, family coverage and both sets of 1,024 subtree records.
This quick check relies on the saved integer run. For a new run
use GCC with C++20 and signed 128-bit integers, with assertions
enabled. To reproduce the last family from the historical
[844-family checkpoint](progress.txt) run

~~~sh
set -eu
python3 -B check.py --scalar-only
python3 -B source.py >/tmp/base34.cpp
g++ -O3 -march=native -std=c++20 -Wall -Wextra -ftrapv /tmp/base34.cpp -o /tmp/base34
ulimit -s 131072
/tmp/base34 811 812 <grid.txt >/tmp/811.log
cat progress.txt /tmp/811.log | sort -n -k1 | cut -d' ' -f1-12 >/tmp/reassembled34.txt
python3 -B check.py /tmp/reassembled34.txt
~~~

For a fresh full computation run

~~~sh
set -eu
mkdir -p /tmp/verify34
D=/tmp/verify34
ulimit -s 131072
for tool in source single split
do
  python3 -B "$tool.py" >"$D/$tool.cpp"
  g++ -O3 -march=native -std=c++20 -Wall -Wextra -ftrapv "$D/$tool.cpp" -o "$D/$tool"
done
"$D/source" 0 812 <grid.txt >"$D/a.log"
"$D/source" 814 845 <grid.txt >"$D/b.log"
"$D/single" <grid.txt >"$D/c.log"
"$D/split" <grid.txt >"$D/d.log"
python3 -B merge.py "$D/a.log" "$D/b.log" --single "$D/c.log" --split "$D/d.log" >"$D/all.log"
python3 -B check.py "$D/all.log"
~~~

All three executables take optional half-open index ranges.
For parallel work pass multiple logs in each section of the merge
command. The long jobs are concentrated on families in the 780s
through 815, and in the first few subtrees of the split program.
Budget roughly 26 CPU hours for a full replay on the original host.
A receipt checks the coverage accounting. Replaying the integer
arithmetic itself requires running the executables.

## Data and proof

The proof is [the two-price split](../packing/README.md) with
the same entropy bounds and the same integer verifier, specialized
by [source.py](source.py). The cyclic example follows Alexis
Olson's family and Satya Benson's block prices. The data, split
fees and search are specific to this example. Use $N=34$, $r=13$
and $S=2^{52}$ in [grid.txt](grid.txt). Read the header as $N,r,A,B$,
then 13 mass numerators, 13 price numerators and 18 latent-profile
integers. At cyclic distance $d<13$ the unnormalized mass is
$P_d/S$ and the price is $G_d/S$. At other distances both are zero.
There are 850 positive cells with total mass $Z=1-16/S$.
Normalize by $Z$. The channel on labels $i$ uses weights
$(\rho_{d(x,i)}\rho_{d(y,i)})^2$. No assumption of its optimality is
needed. The exact entropy enclosure is in
[the shared rational verifier](../packing/rational.py).

For every block of mass $m$, row masses $r_i$, column masses $c_i$
and price $\gamma$, all before normalization, the required check is
$$
 2\sum_i[h(r_i)+h(c_i)]-h(m)-\gamma
 \ge\max\{b(3m-1),\min(3bm,a(1-4m))\},
 \quad a=A/S,\quad b=B/S,\quad h(v)=-v\ln v .
$$
The sum of the fees over every partition is at least $3b(Z-1)$
by counting the blocks with $a(1-4m)\le3bm$. See also
[the Lean split rule](../Packing.lean). Each node is verified by
two tangents and sorted fractional prefixes as in Sections 3–5 of
[the previous proof](../packing/README.md). The 34-symbol error
reserve is 30,000 units. It exceeds $136\cdot101+100+1157$.
Even counting all 1,156 cells, the absolute sum bound in the
signed accumulator is below
$(144.5+136+462.4+40+607+2)S$ up to a few thousand units, within
the signed 64-bit range of approximately $\pm2048S$.
Cross-products are signed 128-bit. Floating-point computations
only propose bids, tangents and branching choices.

There are $13(2\cdot34-3)=845$ families. On the closest occupied
diagonal, transpose and rotate to put a longest run first. The
possible positive run lengths are 1 through 34. At length one put
a longest gap directly after the first one. Its length can be
1 through 31 or 33, since a gap of 32 would force adjacent ones.
The empty block needs no computation.

Two families use optional symmetry reductions before branching.

* In 812 the sole selected diagonal cell is at zero. Compare
  the binary string on offset one to its images under transposition,
  simultaneous reflection through zero and their composition.
  These operations preserve the family. Some image has the
  lexicographically largest string.
* In 813 the longest run on the diagonal has length two.
  Among all rotations and reversals choose a lexicographically
  largest diagonal. It starts with a longest run, so satisfies
  the family root. Comparing only with images starting at forced
  ones is sufficient for safe pruning.

Each comparison prunes only if the largest possible current string
is smaller than the smallest possible string of an image. Both
strings fit in an unsigned 64-bit integer. The two programs start
by fixing ten designated free bits in every possible way.
[merge.py](merge.py) checks all 1,024 indices for each,
adding the 1,023 internal binary decisions and ten levels of depth.
The files [single.txt](single.txt) and [split.txt](split.txt)
record the respective subtrees without timing columns.

The SHA-256 values of the generated C++ sources are

| Program | SHA-256 |
|---|---|
| source | `c90ad40120d9b5f23a8eb1958f721b87b4a700ee4fc28651d7151a2c22862cda` |
| single | `8733dd2ee6f27070a76b609216fe26375db26476762cf29cc6921997be724f64` |
| split | `cb7515523602969c9f39ea00127d83500f05d7592398f07b4c9cf2a1e2ca9838` |
