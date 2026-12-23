# Numerical lab

Floating-point experiments for [CutMerge](../CutMerge.md),
[Screens](../Screens.md) and [compose](../compose/README.md).
Nothing here is a proof and no certified bound depends on these
files.

First session, NumPy and SciPy only:

* [lab.py](lab.py) has the fitted alternating iteration for
  $\mathcal E(V)+sH(V|Z)$ at any $0\le s\le3$, exact scores of channels
  and codes, and a restart search for hard codes.
* [study34.py](study34.py) reproduces the numbers of CutMerge,
  Sections 2 and 3, about the 34-symbol example. The option
  `--contraction` adds the SciPy local searches and takes a few
  minutes.
* [graphs.py](graphs.py) is the first screen of distance kernels. Its
  hard search is too weak and several of its quotients were artifacts.
  Use screen.py instead.

~~~sh
python3 -B study34.py
python3 -B study34.py --contraction
~~~

Second session. Each script has a PEP 723 header, so
[uv](https://docs.astral.sh/uv/) installs NumPy, SciPy, Numba and,
for ascend.py, JAX on first use:

* [fast.py](fast.py) is the shared core: graphs, the fitted
  iteration, the dual norm test for the soft optimum, and compiled
  annealing, hard iteration and descent over partitions.
* [screen.py](screen.py) screens distance kernels on graphs and
  circular families, and compares the hard search with the certified
  floors.
* [ascend.py](ascend.py) ascends the quotient over all laws of a
  given size and grows a law by splitting rows and columns. The laws
  it found are in [data](data).
* [paths.py](paths.py) estimates the entropy path and runs the
  exponential race from path latents.
* [means.py](means.py) checks the mean inequality behind the bound
  of the Jensen–Shannon divergence by the Hellinger deficit in
  [CutMerge, Section 7](../CutMerge.md).

* [circle.py](circle.py) solves the stationarity equations of
  [Circle](../Circle.md), [circle_second.py](circle_second.py) computes
  the second variation there,
  [circle_finite.py](circle_finite.py) finds the best symmetric law on
  $n$ symbols, and
  [circle_ripple.py](circle_ripple.py) tests non-symmetric ripples
  against unrestricted codes.

~~~sh
uv run screen.py certified
uv run screen.py graph Petersen 40 0 2
uv run paths.py path binary six C14 C34
uv run paths.py race binary six C14 C34
uv run ascend.py run 6 6 5 400 six 0.02
uv run means.py
uv run circle.py
uv run circle_check.py
uv run circle_second.py
uv run circle_finite.py 60
uv run circle_ripple.py 60 7
~~~

The commands for every table are listed in Screens, Section 5, and
CutMerge, Section 6. First session tested with Python 3.13.18,
NumPy 2.5.3 and SciPy 1.18.1 on four cores. Second session run on
macOS with the versions uv resolved in December 2026.
