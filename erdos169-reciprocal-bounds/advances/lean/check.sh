#!/usr/bin/env bash
set -eu
: "${LEAN:=lean}"
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here"/*.lean "$build"
cp -R "$here"/OMAStatements "$build"/
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
"$LEAN" -o OMAStatements/S_erdos_169.olean OMAStatements/S_erdos_169.lean
"$LEAN" -o TailArithmetic.olean TailArithmetic.lean
"$LEAN" -o GreedyFive.olean GreedyFive.lean
"$LEAN" -o ProductTail.olean ProductTail.lean
"$LEAN" FiveTail.lean
