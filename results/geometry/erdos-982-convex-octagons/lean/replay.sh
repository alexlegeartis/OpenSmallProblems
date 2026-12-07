#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env bash -c '
  export LEAN_PATH="$LEAN_PATH:$PWD"
  for mod in OctagonMEC OctagonCyclicCaps OctagonQuadWitness OctagonOrders OctagonGeometryInterface OctagonMain RegularOctagon; do
    lean -j1 -M 4400 -o "$mod.olean" "$mod.lean"
  done
'
