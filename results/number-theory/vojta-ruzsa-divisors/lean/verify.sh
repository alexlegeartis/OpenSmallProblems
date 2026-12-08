#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?usage: bash verify.sh /path/to/pinned/mathlib}" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$src"/Ruzsa*.lean "$scratch"
cd "$mathlib"
lake env bash -euc '
  cd "$1"; export LEAN_PATH="$1${EXTRA_LEAN_PATH:+:$EXTRA_LEAN_PATH}:$LEAN_PATH"
  for m in RuzsaArithmetic RuzsaDivisorGrid RuzsaPolynomial RuzsaMain RuzsaCorollaries; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
' _ "$scratch" | tee "$scratch/receipt.txt"
grep -Fx "'OSP.Ruzsa.vojta_implies_ruzsa_all_centers' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/receipt.txt"
grep -Fx "'OSP.Ruzsa.vojta_implies_ruzsa_near_square' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/receipt.txt"
! grep -Eq 'sorryAx|uses .sorry.' "$scratch/receipt.txt"
