#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mathlib=${1:?Usage: bash verify.sh /path/to/mathlib}
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$mathlib"
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$2:${LEAN_PATH:-}"
  for module in ThomasseBase ThomasseModules ThomassePrimeLarge ThomassePrimeSmall ThomasseStructure ThomasseMain; do
    lean -j1 -o "$2/$module.olean" "$module.lean"
  done
' _ "$src" "$out"
