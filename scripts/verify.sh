#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Each proof file must belong to the import graph of the audited root.
diff -u <(printf '%s\n' Schinzel/*.lean | sed 's|/|.|g; s/\.lean$//' | LC_ALL=C sort) \
        <(awk '/^public import Schinzel\./ {print $NF}' Schinzel.lean | LC_ALL=C sort)

if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*(private )?(axiom|axioms)\b' Schinzel.lean Schinzel/*.lean; then
  echo 'Check for proof placeholders or additional trust assumptions.' >&2
  exit 1
fi

mapfile -t modules < <(awk '/^(public )?import Mathlib\./ {print $NF}' Schinzel/*.lean | LC_ALL=C sort -u)
lake exe cache get "${modules[@]}"
lake build Schinzel
lake env lean Audit.lean
