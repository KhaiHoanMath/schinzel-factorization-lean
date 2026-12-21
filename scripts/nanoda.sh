#!/usr/bin/env bash
# Run after scripts/verify.sh using the Lean toolchain pinned in this repository.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
toolchain="$(lean --print-prefix)"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT

# Compile the exporter to avoid interpreting the traversal of all dependencies.
lean -c "$scratch/Export.c" scripts/Export.lean
leanc -O2 -o "$scratch/export" "$scratch/Export.c" -lLeanExport
lake env "$scratch/export" >"$scratch/proofs.ndjson"
python3 - "$scratch" <<'PY'
import json
import pathlib
import sys

directory = pathlib.Path(sys.argv[1]).resolve()
config = {
    "use_stdin": False,
    "export_file_path": str(directory / "proofs.ndjson"),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 2,
    "nat_extension": True,
    "string_extension": True,
}
(directory / "nanoda.json").write_text(json.dumps(config), encoding="utf-8")
PY
"$toolchain/bin/nanoda_bin" "$scratch/nanoda.json"
echo "Nanoda accepted the project export."
