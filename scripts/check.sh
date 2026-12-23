#!/usr/bin/env bash
# TRUSTED. The one command that decides whether the current claims are proved.
# Deterministic; fails closed.
#
#   scripts/check.sh --quick   scan, build, statement match, axiom audit. Seconds once built.
#                              Use this while working.
#   scripts/check.sh           the above, then replays every declaration, dependencies included,
#                              in a fresh kernel. Single-threaded: hours on a large tree. This is
#                              what the `check` workflow runs, and its verdict is the one that
#                              counts.
set -euo pipefail
cd "$(dirname "$0")/.."

main() {
  local quick=0
  case "${1:-}" in
    --quick) quick=1 ;;
    "") ;;
    *) echo "usage: scripts/check.sh [--quick]"; exit 2 ;;
  esac
  local start=$SECONDS
  step() { printf '== %s  [+%ss]\n' "$1" "$((SECONDS - start))"; }

  step "1. trusted files unchanged"
  sha256sum --quiet -c TRUSTED.sha256

  step "2. no stray Lean files outside Solution/, Challenge/, Check/"
  local stray extra
  stray=$(find . -name '*.lean' -not -path './.lake/*' -not -path './Solution/*' \
    -not -path './Challenge/*' -not -path './Check/*' -not -path './Solution.lean' || true)
  [ -z "$stray" ] || { echo "stray Lean files:"; echo "$stray"; exit 1; }
  extra=$(find Challenge Check -type f -not -name 'A1.lean.in' -not -name 'A1.lean' \
    -not -name 'Structure.lean' -not -name 'Verify.lean' || true)
  [ -z "$extra" ] || { echo "unexpected files in Challenge/ or Check/:"; echo "$extra"; exit 1; }

  step "3. answer.json and the challenge statement"
  local claims
  claims=$(mktemp)
  # shellcheck disable=SC2064
  trap "rm -f '$claims'" EXIT
  python3 -I scripts/answer.py --claims-file "$claims"

  step "4. static scan of the solution"
  python3 -I scripts/scan_solution.py

  step "5. dependencies: prebuilt Mathlib present, pinned commits unmodified"
  [ -d .lake/packages/mathlib/.lake/build/lib ] || lake exe cache get
  python3 -I - <<'PY'
import json, subprocess, sys
def git(d, *a):
    return subprocess.run(["git", "-C", d, *a], capture_output=True, text=True, check=True).stdout.strip()
for pkg in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + pkg["name"]
    head = git(d, "rev-parse", "HEAD")
    if head != pkg["rev"]:
        sys.exit(f"{d} is at {head}, the manifest pins {pkg['rev']}")
    # Build outputs under a package's own .lake/ are not part of its source.
    dirty = git(d, "status", "--porcelain", "--untracked-files=all", "--", ".", ":(exclude).lake")
    if dirty:
        sys.exit(f"{d} has local changes:\n{dirty}")
PY

  step "6. build (the Lean kernel checks every proof)"
  # Certificate modules can need several GB each, and a machine that runs out of memory kills
  # the build. Unless LEAN_NUM_THREADS is already set, compile at most one module per
  # A1_GB_PER_JOB (default 5) GB of available memory.
  if [ -z "${LEAN_NUM_THREADS:-}" ] && [ -r /proc/meminfo ]; then
    local mem cores jobs
    mem=$(awk '/^MemAvailable:/ {print int($2 / 1048576)}' /proc/meminfo)
    cores=$(nproc 2>/dev/null || echo 1)
    jobs=$(( mem / ${A1_GB_PER_JOB:-5} ))
    [ "$jobs" -ge 1 ] || jobs=1
    [ "$jobs" -le "$cores" ] || jobs=$cores
    echo "compiling at most $jobs module(s) at a time (${mem} GB of memory available)"
    LEAN_NUM_THREADS=$jobs lake build --log-level=error Challenge Solution
  else
    lake build --log-level=error Challenge Solution
  fi

  step "7. statement match and axiom audit"
  local out thm stmt
  out=$(lake env lean Check/Verify.lean 2>&1) || { echo "$out"; exit 1; }
  echo "$out" | grep -E 'CHECK (PASS|FAIL|DONE)' || true
  echo "$out" | grep -qF "CHECK DONE" || { echo "the verifier did not finish"; exit 1; }
  while read -r thm stmt; do
    echo "$out" | grep -qF "CHECK PASS: $thm proves $stmt" \
      || { echo "not verified: $thm : $stmt"; exit 1; }
  done < "$claims"

  if [ "$quick" = 1 ]; then
    echo
    python3 -I scripts/answer.py --report --verified
    echo "QUICK PASS  [$((SECONDS - start))s]  (no kernel replay; the \`check\` workflow on a pull request gives the verdict)"
    exit 0
  fi

  step "8. replay every declaration in a fresh kernel"
  lake env leanchecker --fresh Solution

  step "9. trusted files still unchanged"
  sha256sum --quiet -c TRUSTED.sha256

  echo
  python3 -I scripts/answer.py --report --verified
  echo "PASS  [$((SECONDS - start))s]"
}

main "$@"
exit $?
