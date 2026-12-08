#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
deps=$(cd "$src/../../css-discrete-surface-area/lean" && pwd)
mathlib=$(cd "${1:?usage: bash verify.sh /path/to/pinned/mathlib}" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
for m in CSSCyclic CSSCyclicPair CSSCyclicWeighted CSSCover CSSRadius CSSIntegerRays CSSRaySpan CSSCounterFract CSSCounterGeometry; do
  cp "$deps/$m.lean" "$scratch"
done
cp "$src"/CSS53*.lean "$scratch"
cd "$mathlib"
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in CSSCyclic CSSCyclicPair CSSCyclicWeighted CSSCover CSSRadius CSSIntegerRays CSSRaySpan CSSCounterFract CSSCounterGeometry CSS53Triangle CSS53Quotient CSS53Coordinates CSS53Main CSS53CoordinateExact CSS53ExactCounterexample CSS53Antipodal CSS53PlaneAlgebra CSS53Classify CSS53TriangleCover CSS53TriangleCases CSS53Universal CSS53QuotientUpper CSS53Full; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
' _ "$scratch" | tee "$scratch/receipt.txt"
for theorem in css53_affine_line_counterexample exact_rational_quotient_max css53_second_minimum css53_full; do
  grep -Fx "'OSP.CSS53.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/receipt.txt"
done
! grep -Eq 'sorryAx|uses .sorry.' "$scratch/receipt.txt"
