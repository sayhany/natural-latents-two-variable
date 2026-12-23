#!/usr/bin/env bash
# TRUSTED. A submission may change only Solution.lean, Solution/ and answer.json.
set -euo pipefail
base="${1:?usage: changed_paths.sh <base-ref> [<head-ref>]}"
head="${2:-HEAD}"
# The diff runs on its own line so that a failure (for example no common ancestor) stops the script.
changed=$(git diff --name-only "$base"..."$head")
bad=$(printf '%s\n' "$changed" | grep -v -E '^(Solution\.lean|Solution/.*|answer\.json)$' | grep -v '^$' || true)
if [ -n "$bad" ]; then
  echo "Submission changes trusted paths:"; echo "$bad"; exit 1
fi
echo "changed paths ok"
