#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in SquareGridShortNormals SquareGridUpper SquareGridPell SquareGridRealBase SquareGridRealFull SquareGridRealDirichlet; do
  cp "$src/$name.lean" "$tmp/"
done
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
cd "$tmp"
for name in SquareGridShortNormals SquareGridUpper SquareGridPell SquareGridRealBase SquareGridRealFull; do
  lean -j1 -M 3900 -o "$name.olean" "$name.lean"
done
lean -j1 -M 3000 SquareGridRealDirichlet.lean
