#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Each proof file must belong to the import graph of the audited root.
diff -u <(printf '%s\n' Schinzel/*.lean | sed 's|/|.|g; s/\.lean$//' | LC_ALL=C sort) \
        <(awk '/^public import Schinzel\./ {print $NF}' Schinzel.lean | LC_ALL=C sort)

if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*(private )?(axiom|axioms)\b' Schinzel.lean Schinzel/*.lean scripts/witt-link/{LinkedWitt,CheckStatement}.lean; then
  echo 'Check for proof placeholders or additional trust assumptions.' >&2
  exit 1
fi

if (( $# > 1 )) || [[ $# == 1 && $1 != --library-only ]]; then
  echo 'Usage: bash scripts/verify.sh [--library-only]' >&2
  exit 2
fi

mapfile -t modules < <(awk '/^(public )?import Mathlib\./ {print $NF}' Schinzel/*.lean | LC_ALL=C sort -u)
lake exe cache get "${modules[@]}"
lake build Schinzel
lake env lean Audit.lean

# The main declaration is in LinkedWitt. Include it in CI and the
# default verification. The shorter mode skips the external export.
if (( $# == 0 )); then
  bash scripts/witt-link/verify.sh
fi
