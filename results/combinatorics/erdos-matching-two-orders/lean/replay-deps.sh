#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for m in EMCBase EMCFamily EMCLink EMCShift EMCMaximal EMCOne EMCInitial EMCThreshold EMCGap EMCBinomial EMCParameter EMCReduction; do
  printf '\n== %s ==\n' "$m"
  lean -j1 -M5000 -o "$m.olean" "$m.lean"
done
