#!/usr/bin/env python3
"""TRUSTED. Validate answer.json, render Challenge/A1.lean, and report the claims.

answer.json:
  {"C": "<rational>", "cLow": "<rational>", "frozen": ["<key>", ...]}
`cLow` and `frozen` are optional. <rational> is a nonnegative exact number: "12", "4.25" or
"17/4". <key> names a statement of Challenge/Structure.lean (see FROZEN below). Nothing else.

Usage: answer.py [--claims-file PATH] [--report [--verified]]
`--report --verified` is for scripts/check.sh alone, after every check has passed.
"""
import json, pathlib, re, sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
RAT = re.compile(r"^(\d{1,40})(?:\.(\d{1,40}))?(?:/(\d{1,40}))?$")

# key in answer.json -> statement constant in namespace A1Structure
FROZEN = {
    "tau_additive": "TauAdditive",
    "regularization": "Regularization",
    "deterministic_form": "DeterministicForm",
    "additive_log": "AdditiveLog",
    "no_loss": "NoLoss",
    "zero_together": "ZeroTogether",
    "above_two": "AboveTwo",
}

LOW_TMPL = """/-- The claimed lower bound, exactly as written in answer.json. -/
noncomputable def cLow : ℝ := {lean}

/-- No constant `c ≤ cLow` works: the statement fails at `cLow`. -/
def LowerStatement : Prop := ¬ StatementAt cLow
"""


def parse(s):
    if not isinstance(s, str):
        raise ValueError("numbers must be written as strings")
    m = RAT.match(s.strip())
    if not m:
        raise ValueError(f"not an exact nonnegative rational: {s!r}")
    whole, frac, den = m.groups()
    if frac and den:
        raise ValueError("use either a decimal point or a fraction, not both")
    if den:
        if int(den) == 0:
            raise ValueError("zero denominator")
        q = Fraction(int(whole), int(den))
    elif frac:
        q = Fraction(int(whole + frac), 10 ** len(frac))
    else:
        q = Fraction(int(whole))
    return q, f"(({q.numerator} : ℝ) / ({q.denominator} : ℝ))"


def fmt(q):
    return str(q.numerator) if q.denominator == 1 else f"{float(q):.10g}"


def load():
    ans = json.loads((ROOT / "answer.json").read_text(encoding="utf-8"))
    if not isinstance(ans, dict) or set(ans) - {"C", "cLow", "frozen"} or "C" not in ans:
        raise ValueError("answer.json must be an object with key C and optional keys cLow and frozen")
    c = parse(ans["C"])
    low = parse(ans["cLow"]) if "cLow" in ans else None
    frozen = ans.get("frozen", [])
    if not isinstance(frozen, list) or not all(isinstance(k, str) for k in frozen):
        raise ValueError("frozen must be a list of keys")
    for k in frozen:
        if k not in FROZEN:
            raise ValueError(f"unknown frozen key {k!r}; the keys are {', '.join(FROZEN)}")
    if len(set(frozen)) != len(frozen):
        raise ValueError("a frozen key is listed twice")
    if low and low[0] >= c[0]:
        raise ValueError("cLow is not below C, so the two claims contradict each other")
    if "above_two" in frozen and c[0] <= 2:
        raise ValueError("above_two contradicts C <= 2")
    return c, low, [k for k in FROZEN if k in frozen]


def render(c, low):
    tmpl = (ROOT / "Challenge" / "A1.lean.in").read_text(encoding="utf-8")
    out = tmpl.replace("@C@", c[1]).replace("@LOW_BLOCK@", LOW_TMPL.format(lean=low[1]) if low else "")
    target = ROOT / "Challenge" / "A1.lean"
    if not target.exists() or target.read_text(encoding="utf-8") != out:
        target.write_text(out, encoding="utf-8")


def claims(low, frozen):
    out = [("Solution.bound", "A1Challenge.BoundStatement")]
    if low:
        out.append(("Solution.lowerBound", "A1Challenge.LowerStatement"))
    out += [(f"Solution.Frozen.{k}", f"A1Structure.{FROZEN[k]}") for k in frozen]
    return out


def report(c, low, frozen, verified):
    if verified:
        print("proved (every line below was checked by the Lean kernel)")
    else:
        print("CLAIMED in answer.json, NOT VERIFIED. Only scripts/check.sh and the `check` workflow verify.")
    print(f"  upper   the statement holds at C = {fmt(c[0])}")
    if low:
        print(f"  lower   the statement fails at cLow = {fmt(low[0])}      gap {fmt(c[0] - low[0])}")
    else:
        print("  lower   none claimed")
    if frozen:
        print(f"  frozen  {', '.join(frozen)}   ({len(frozen)} of {len(FROZEN)})")
    missing = [k for k in FROZEN if k not in frozen]
    if missing:
        print(f"  open    {', '.join(missing)}")
    two = (low and low[0] >= 2) or "above_two" in frozen
    print(f"  milestones   lower bound at or above 2: {'yes' if two else 'no'}      C at most 5: {'yes' if c[0] <= 5 else 'no'}")
    print("status: " + ("the exact constant is OPEN" if verified else "UNVERIFIED"))


def main():
    args = sys.argv[1:]
    c, low, frozen = load()
    render(c, low)
    cl = claims(low, frozen)
    if "--claims-file" in args:
        pathlib.Path(args[args.index("--claims-file") + 1]).write_text(
            "".join(f"{t} {s}\n" for t, s in cl), encoding="utf-8")
    if "--report" in args:
        report(c, low, frozen, "--verified" in args)
    else:
        print(f"answer.json ok: C = {fmt(c[0])}" + (f", cLow = {fmt(low[0])}" if low else "")
              + (f", frozen: {', '.join(frozen)}" if frozen else ""))


if __name__ == "__main__":
    try:
        main()
    except ValueError as e:
        raise SystemExit(f"answer.json rejected: {e}")
