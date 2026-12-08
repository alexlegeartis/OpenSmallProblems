#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?Usage: bash verify.sh /path/to/mathlib}" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp -- "$src"/*.lean "$out/"
for m in DecagonOrders0 DecagonOrders1; do gzip -dc -- "$src/$m.lean.gz" > "$out/$m.lean"; done
cd "$mathlib"
lake env bash -euc '
  export LEAN_PATH="$1:${2:+$2:}${LEAN_PATH:-}"
  cd "$1"
  for m in DecagonCyclicCaps DecagonMEC DecagonQuadWitness DecagonNormalize \
    DecagonPremises DecagonGeometryCase0 DecagonGeometryCase1 DecagonRegular; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
  lean -j1 -o DecagonOrders0.olean DecagonOrders0.lean &
  p0=$!
  lean -j1 -o DecagonOrders1.olean DecagonOrders1.lean &
  p1=$!
  wait "$p0"
  wait "$p1"
  for m in DecagonBridge0 DecagonBridge1 DecagonMain Hendecagon; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out" "${LEAN_OVERLAY:-}"
