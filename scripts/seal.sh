#!/usr/bin/env bash
# TRUSTED. Prints the seal: one hash that changes if any trusted file, or the list itself, changes.
# Compare it with the seal recorded outside the repository before trusting a result.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --quiet -c TRUSTED.sha256
echo "seal $(sha256sum TRUSTED.sha256 | cut -c1-64)"
