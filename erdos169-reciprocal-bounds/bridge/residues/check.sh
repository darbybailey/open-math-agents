#!/usr/bin/env bash
set -euo pipefail
: "${LEAN:=lean}"
here="$(cd "$(dirname "$0")" && pwd)"
original="${1:?Supply the directory containing the original witness.json and alphabets.json}"
python3 "$here/project.py" "$original" | cmp - "$here/Rules.lean"
python3 "$here/project.py" "$original" masks | cmp - "$here/Masks.lean"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here"/*.lean "$build"/
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
for module in Rules Masks CheckCoefficients QuadraticResidues BlockMasks VectorRule; do
  "$LEAN" -o "$module.olean" "$module.lean"
done
