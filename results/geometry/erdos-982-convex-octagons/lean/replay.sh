#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env bash -c '
  export LEAN_PATH="$LEAN_PATH:$PWD"
  for mod in OctagonMEC OctagonCyclicCaps OctagonQuadWitness OctagonBitRanks OctagonRanks OctagonGeometryInterface OctagonMain RegularOctagon; do
    lean -o "$mod.olean" "$mod.lean"
  done
'
