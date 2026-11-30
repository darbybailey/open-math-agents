#!/usr/bin/env bash
set -euo pipefail
: "${LEAN:=lean}"
here="$(cd "$(dirname "$0")" && pwd)"
previous="${1:?Supply the directory containing FiveTail.lean from the preceding product-tail release}"
witness="${2:?Supply f5-parity/witness.json from the original certificate}"
python3 "$here/generate_rows.py" "$witness" | cmp - "$here/OriginalRows.lean"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here"/*.lean "$previous"/*.lean "$build"/
cp -R "$previous"/OMAStatements "$build"/
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
for module in OMAStatements/S_erdos_169 TailArithmetic GreedyFive ProductTail FiveTail OriginalRows BlockGeometry MixedFiber OuterSplits MiddleSplits Coverage Joining RowTransfer; do
  "$LEAN" -o "$module.olean" "$module.lean"
done
