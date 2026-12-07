#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mathlib="$(cd "${1:?usage: bash replay.sh PATH_TO_MATHLIB4}" && pwd)"
test "$(git -C "$mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here"/Bellman*.lean "$tmp/"
cd "$mathlib"
lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$LEAN_PATH:$PWD"
  lean -o BellmanRhombus.olean BellmanRhombus.lean
  lean -o BellmanGenericArc.olean BellmanGenericArc.lean
  lean BellmanRhombusReal.lean
' _ "$tmp" | tee "$tmp/replay.log"
grep -Fx "'OSP.BellmanRhombus.bellman_real_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/replay.log"
