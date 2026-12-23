"""Reconstruct the integer tables for the proof of one or more width groups."""

import argparse
import json
import sys
import time
from pathlib import Path

from exporter import witnesses
from model import solve


def reproduce(name, config):
    case = config["cases"][name]
    program = solve(
        config["campaigns"][name[:4]],
        case.get("endpoints", config["widths"][int(name[-2:])]),
        case,
        config["controls"][case["control"]],
        config["cones"][case["cone"]],
    )
    data = witnesses(
        program.sl,
        program.y,
        config["cones"][case["cone"]]["k"],
        10 ** case["scale"],
        10 ** case["bound"],
        tolerance=case.get("tolerance", 0.0),
    )
    return data, program


def reference(directory, name):
    """Extract one group, with its imports, from a batch of adjacent groups."""
    index = int(name[-2:])
    last = next(n for n in (4, 10, 13, 17, 22) if index <= n)
    path = directory / f"{name[:-2]}{last:02d}.lean"
    ref = path.read_text(encoding="utf-8")
    ns = f"Solution.Symmetric.Ranges.{name[:4]}.{name[4:]}"
    start = ref.rindex("/-! Widths", 0, ref.index("namespace " + ns))
    end = ref.index("end " + ns, start) + len("end " + ns)
    return ref[:ref.index("/-! Widths")] + ref[start:end] + "\nend\n"


def main():
    here = Path(__file__).resolve().parent
    config = json.loads((here / "cases.json").read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", help="Certificate stem, e.g. W100Part21")
    parser.add_argument("--all", action="store_true", help="reproduce all 88 groups")
    parser.add_argument(
        "--widths", type=Path, default=here.parent / "Widths", help="reference Lean directory"
    )
    parser.add_argument("--save", type=Path, help="save candidates in this new directory")
    args = parser.parse_args()
    if args.all == bool(args.groups):
        parser.error("Specify group names or --all")
    names = list(config["cases"]) if args.all else args.groups
    if len(set(names)) != len(names):
        parser.error("duplicate group")
    for name in names:
        if name not in config["cases"]:
            parser.error(f"unknown group {name}")
    if not __debug__:
        parser.error("The numerical checks require Python assertions")
    if args.save:
        args.save.mkdir(parents=True, exist_ok=False)
    ok = 0
    for name in names:
        start = time.monotonic()
        ref = reference(args.widths, name)
        a = ref.index("noncomputable def K :")
        b = ref.index("theorem basis", a)
        try:
            data, program = reproduce(name, config)
        except (AssertionError, RuntimeError, ValueError, ArithmeticError) as exc:
            print(
                f"{name} failed during search. {type(exc).__name__} {exc}",
                file=sys.stderr,
                flush=True,
            )
            continue
        fixed = ref[a:b].rstrip()
        if args.save:
            with (args.save / (name + ".lean")).open("x", encoding="utf-8") as output:
                output.write(ref[:a] + data + ref[a + len(fixed) :])
        matches = data == fixed
        ok += matches
        print(
            f"{name}  {'match' if matches else 'different'}  margin {program.y[0]:.7g}  {program.iterations} steps  {program.stop}  {time.monotonic() - start:.1f} s",
            flush=True,
        )
    print(f"{ok}/{len(names)} table groups match the Lean source.")
    return int(ok != len(names))


if __name__ == "__main__":
    sys.exit(main())
