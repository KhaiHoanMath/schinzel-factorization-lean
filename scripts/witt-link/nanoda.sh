#!/usr/bin/env bash
# Optional independent check after verify.sh. Export the conclusions,
# their local and ABC proofs, and all their dependencies back to the axioms.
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
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  leanexport LinkedWitt -- Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound \
    Schinzel.Witt.LineAtlas.affineVanishing \
    Schinzel.Witt.LineAtlas.asymmetric_height_unconditional \
    Schinzel.Witt.LineAtlas.critical_loss_unconditional \
    Schinzel.Witt.LineAtlas.critical_values_isLittleO \
    Schinzel.Witt.LineAtlas.surviving_contacts_isLittleO \
    Schinzel.Critical.Chart.critical_values_on_chart \
    Schinzel.rational_ramification \
    Schinzel.root_discriminant_lower_bound \
    Schinzel.theoremA_two \
    Schinzel.theoremA_of_surface_contacts \
    Schinzel.Witt.ArithmeticPlaces.grouped_contact_le
' bash "$dir" | zstd -T1 -1 >"$scratch/proofs.ndjson.zst"

cat >"$scratch/nanoda.json" <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 1,
  "nat_extension": true,
  "string_extension": true
}
JSON
zstd -dc "$scratch/proofs.ndjson.zst" | "$(lean --print-prefix)/bin/nanoda_bin" "$scratch/nanoda.json"
echo "Nanoda accepted the linked estimates and factorization theorems."
