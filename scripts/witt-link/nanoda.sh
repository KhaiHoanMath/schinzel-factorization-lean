#!/usr/bin/env bash
# Independent check of the entire ordinary library and the linked proofs.
# Run after verify.sh with the same checkout and pinned Lean toolchain.
set -euo pipefail
ulimit -s 65536
src="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$src/../.." && pwd)"
dir="$root/.lake/witt-link"
cd "$root"
[[ -s "$dir/LinkedWitt.olean" ]] || { echo "Run verify.sh first" >&2; exit 1; }
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT

# Keep the export compressed and run the two memory-intensive steps in sequence.
lean -c "$scratch/Export.c" scripts/Export.lean
leanc -O2 -o "$scratch/export" "$scratch/Export.c" -lLeanExport
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  "$2" --linked
' bash "$dir" "$scratch/export" | zstd -T1 -1 >"$scratch/proofs.ndjson.zst"

cat >"$scratch/nanoda.json" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 2,
  "nat_extension": true,
  "string_extension": true
}
JSON
zstd -dc "$scratch/proofs.ndjson.zst" | "$(lean --print-prefix)/bin/nanoda_bin" "$scratch/nanoda.json"
echo "Nanoda accepted the project and the linked estimates and factorization theorems."
