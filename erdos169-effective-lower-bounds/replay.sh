#!/usr/bin/env bash
# Run in a Linux or macOS shell with the pinned Lean and Mathlib on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/OMAStatements"
input="${1:-$here/OMAStatements/S_erdos_169.lean}"
if [[ $# -gt 1 ]]; then echo 'usage: replay.sh [upstream-statement.lean]' >&2; exit 2; fi
cp "$input" "$out/OMAStatements/S_erdos_169.lean"
cp "$here/Erdos169Progress.lean" "$out/"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
cd "$out"
lean --version
lean -j2 -o OMAStatements/S_erdos_169.olean OMAStatements/S_erdos_169.lean
lean -j2 -o Erdos169Progress.olean Erdos169Progress.lean | tee axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
targets = {"unit_liminf", "quartic_ratio_threshold", "fourth_root_ratio",
           "ratio_at_least_ninety_percent", "cubic_ratio_threshold", "cube_root_ratio"}
allow = {"propext", "Classical.choice", "Quot.sound"}
lines = Path("axioms.txt").read_text()
seen = set()
for name, axioms in re.findall(r"'Erdos169\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", lines):
    if name in targets:
        if not set(axioms.split(", ")) <= allow:
            raise SystemExit("Unexpected dependency in " + name + ": " + axioms)
        seen.add(name)
if seen != targets:
    raise SystemExit("Missing declaration(s): " + str(targets - seen))
print("PASS. All six claims verified.")
PY
