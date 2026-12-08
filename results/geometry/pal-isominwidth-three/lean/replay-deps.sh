#!/usr/bin/env bash
# Run from the pinned Mathlib checkout: lake env bash /absolute/path/replay-deps.sh.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
export LEAN_PATH="$src${LEAN_PATH:+:$LEAN_PATH}"
order=$(python3 - <<'PY'
from pathlib import Path
import re
sources = {p.stem: p for p in Path('.').glob('PalCircumcontact*.lean')}
seen = set()
def visit(module):
    if module in seen:
        return
    seen.add(module)
    for dep in re.findall(r'^import (PalCircumcontact\w+)', sources[module].read_text(), re.M):
        visit(dep)
    print(module)
for module in sorted(sources):
    visit(module)
PY
)
mapfile -t modules <<< "$order"
for module in "${modules[@]}"; do
  lean -j1 -M5800 -o "$module.olean" "$module.lean"
done
