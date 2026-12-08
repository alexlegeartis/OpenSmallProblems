#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
MATHLIB_DIR=$(cd "${1:?usage: ./verify.sh /path/to/pinned/mathlib}" && pwd)
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$src"/*.lean "$scratch"
cd "$MATHLIB_DIR"
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in CSSCyclic CSSCyclicPair CSSCyclicWeighted CSSCover CSSRadius CSSIntegerRays CSSRaySpan CSSChord CSSAssembled CSSConjectureC CSSCounterFract CSSCounterGeometry CSSCounterTerminal CSSCounterExtreme CSSCounterSplit CSSCounterBuilt CSSCounterRefute CSSCounterTranslation CSSCounterMain; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
' _ "$scratch" | tee "$scratch/receipt.txt"
grep -Fx "'OSP.CSS.conjectureC_chord_form' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/receipt.txt"
grep -Fx "'OSP.CSS.css_A_equality_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/receipt.txt"
if grep -q 'sorryAx' "$scratch/receipt.txt"; then exit 1; fi
