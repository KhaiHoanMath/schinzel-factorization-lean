#!/usr/bin/env bash
# Run from a checkout of this repository. Optional argument: a local copy
# of the compressed MIT export. Both routes check the uncompressed digest.
set -euo pipefail
ulimit -s 65536
src="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$src/../.." && pwd)"
dir="$root/.lake/witt-link"
url='https://math.mit.edu/~drew/abc-lean/exports/abc-solution.ndjson.zst'
digest=fb00ea29eb203478d20426f1186a111804c7858e67c73b8dc361f705be690d91
if (( $# > 1 )); then echo "Usage: $0 [abc-solution.ndjson.zst]" >&2; exit 1; fi
if (( $# == 1 )); then archive="$(realpath "$1")"; else archive="$dir/abc-solution.ndjson.zst"; fi
cd "$root"
lake build Schinzel
mkdir -p "$dir"
if [[ ! -f "$archive" && $# == 0 ]]; then
  curl --fail --location --show-error --retry 3 -o "$archive.download" "$url"
  mv -- "$archive.download" "$archive"
fi
echo "Verifying the ABC solution export"
zstd -dc -- "$archive" | sha256sum | grep -Fx "$digest  -"

# Compile the two utilities with the pinned toolchain and a C++17 compiler.
lean -c "$dir/WittLink.c" "$src/WittLink.lean"
leanc -O2 -o "$dir/WittLink" "$dir/WittLink.c" -lLeanExport
c++ -std=c++17 -O3 -Wall -Wextra -o "$dir/select" "$src/Select.cpp"
lake env "$dir/WittLink" list >"$dir/existing.txt"
rm -f -- "$dir/UpstreamWitt.olean" "$dir/LinkedWitt.olean"
(
  cd "$dir"
  zstd -dc -- "$archive" | ./select existing.txt >selected.txt
)
(
  cd "$dir"
  zstd -dc -- "$archive" | ./select --extract
) | lake env "$dir/WittLink" replay "$dir/UpstreamWitt.olean"

# Move the generated module ahead of other imports for this invocation only.
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -R "$2" -o "$1/LinkedWitt.olean" "$2/LinkedWitt.lean"
  "$1/WittLink" audit
  lean "$2/CheckStatement.lean"
' bash "$dir" "$src"
rm -f -- "$dir/keep.bin"
echo "The linked estimates and factorization theorems passed."
