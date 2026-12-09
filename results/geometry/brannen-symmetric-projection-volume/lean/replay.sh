#!/usr/bin/env bash
# Run in a Mathlib environment: lake env bash /path/to/lean/replay.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
old="$PWD"
path=""
IFS=: read -r -a arr <<< "${LEAN_PATH:-}"
for p in "${arr[@]}"; do
  if [[ -z "$p" ]]; then continue; fi
  if [[ "$p" != /* ]]; then p="$old/$p"; fi
  path="${path:+$path:}$p"
done
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${path:+:$path}"
cd "$src"
for mod in Core Center Balance Chart Attain Arithmetic Slice Facets Zonotope Support Volume Projection Cauchy Final Simplex; do
  lean -j1 -o "$tmp/Brannen$mod.olean" "Brannen$mod.lean"
done
