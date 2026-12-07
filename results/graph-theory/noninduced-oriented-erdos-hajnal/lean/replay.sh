#!/usr/bin/env bash
# Run from pinned Mathlib: lake env bash /path/to/lean/replay.sh
set -euo pipefail
src="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
cp -- "$src"/{HajebiAcyclic,HajebiFamilyBridge,HajebiDichotomy}.lean "$out/"
cd -- "$out"
for name in HajebiAcyclic HajebiFamilyBridge HajebiDichotomy; do
  lean -j1 -M 4000 -o "$name.olean" "$name.lean"
done
