#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mathlib=${1:?Usage: bash verify.sh /path/to/mathlib}
overlay=${LEAN_OVERLAY:-}
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$mathlib"
lake env bash -euc '
  export LEAN_PATH="$2:${3:+$3:}${LEAN_PATH:-}"
  cd "$1"
  for m in GreenBlocker GreenDyadic GreenLevels GreenArc GreenPlanar GreenTransfer GreenCells GreenGraphChart GreenAlgebraCover GreenLinear; do
    lean -j1 -o "$2/$m.olean" "$m.lean"
  done
' _ "$src" "$out" "$overlay"
