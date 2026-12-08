#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
grids=$(cd "$src/../../square-grid-dense-forests/lean" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in SquareGridShortNormals SquareGridUpper SquareGridPell SquareGridRealBase SquareGridRealFull SquareGridRealDirichlet; do
  cp "$grids/$name.lean" "$tmp/"
done
cp "$src/ExplicitKGridFull.lean" "$tmp/"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
cd "$tmp"
for name in SquareGridShortNormals SquareGridUpper SquareGridPell SquareGridRealBase SquareGridRealFull SquareGridRealDirichlet; do
  lean -j1 -M 3900 -o "$name.olean" "$name.lean"
done
lean -j1 -M 3000 ExplicitKGridFull.lean
